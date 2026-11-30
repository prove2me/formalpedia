-- Prove2me | solution 1 for ESAxioms.Characterization.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:26:18.311714+00:00
-- url     : https://prove2.me/submissions/a4c44c42-ff63-4ae3-90b5-3590ad4b3254

import Mathlib
import Definitions.hex_a1.hex_03.Def_ESAxioms_Characterization_Setting

open MeasureTheory ProbabilityTheory Filter Topology

open ESAxioms
open ESAxioms.Characterization

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hP : TailRiskSharing.VaRConv.IsAtomless P) (q : ENNReal) (hq : q < 1)
    (ρ : (Ω → ℝ) → ℝ) :
    (AxiomM (Lq P q) ρ ∧ AxiomLI P (Lq P q) ρ ∧ AxiomP (Lq P q) ρ ∧ AxiomNRC P (Lq P q) ρ) ↔
      ∀ X ∈ Lq P q, ρ X = 0 := by
        classical
        have hadd : ∀ X ∈ Lq P q, ∀ Y ∈ Lq P q, X + Y ∈ Lq P q := fun X hX Y hY =>
          ⟨hX.1.add hY.1, hX.2.add hY.2⟩
        have hconst : ∀ c : ℝ, (fun _ : Ω => c) ∈ Lq P q := fun c =>
          ⟨measurable_const, memLp_const c⟩
        constructor
        · rintro ⟨hM, hLI, hFat, A, hAm, hA0, hA1, hAadd⟩
          have hTail : ∀ X : Ω → ℝ, (∀ ω ω', ω ∈ A → ω' ∉ A → X ω' ≤ X ω) → IsTailEvent P X A :=
            fun X h => ⟨hAm, hA0, hA1, Eventually.of_forall fun z h1 h2 => h z.1 z.2 h1 h2⟩
          have hρ0 : ρ (fun _ => (0 : ℝ)) = 0 := by
            have h := hAadd _ (hconst 0) _ (hconst 0) (hTail _ fun _ _ _ _ => le_rfl)
              (hTail _ fun _ _ _ _ => le_rfl)
            have he : ((fun _ : Ω => (0 : ℝ)) + fun _ => (0 : ℝ)) = fun _ => (0 : ℝ) := by
              funext ω; simp
            rw [he] at h
            linarith
          -- Heavy-tail step: on `L^q`, `q < 1`, constants carry no risk.
          have hexact : ∀ E : Set Ω, MeasurableSet E → ∀ t : ℝ, 0 ≤ t → t ≤ P.real E →
              ∃ F ⊆ E, MeasurableSet F ∧ P.real F = t := by
            have hhalf : ∀ s : Set Ω, MeasurableSet s → 0 < P.real s →
                ∃ u ⊆ s, MeasurableSet u ∧ 0 < P.real u ∧ P.real u ≤ P.real s / 2 := by
              intro s hs hs0
              have hs0' : 0 < P s := by
                rw [measureReal_def] at hs0; exact ENNReal.toReal_pos_iff.1 hs0 |>.1
              obtain ⟨t, hts, htm, ht0, htlt⟩ := hP s hs hs0'
              have ht0' : 0 < P.real t := ENNReal.toReal_pos ht0.ne' (measure_ne_top _ _)
              have htlt' : P.real t < P.real s :=
                (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2 htlt
              by_cases h : P.real t ≤ P.real s / 2
              · exact ⟨t, hts, htm, ht0', h⟩
              · refine ⟨s \ t, Set.sdiff_subset, hs.diff htm, ?_, ?_⟩
                · rw [measureReal_sdiff hts htm]; linarith
                · rw [measureReal_sdiff hts htm]; linarith
            have hsmall : ∀ s : Set Ω, MeasurableSet s → 0 < P.real s → ∀ ε : ℝ, 0 < ε →
                ∃ u ⊆ s, MeasurableSet u ∧ 0 < P.real u ∧ P.real u ≤ ε := by
              intro s hs hs0 ε hε
              have hn : ∀ n : ℕ, ∃ u ⊆ s, MeasurableSet u ∧ 0 < P.real u ∧
                  P.real u ≤ P.real s / 2 ^ n := by
                intro n
                induction n with
                | zero => exact ⟨s, le_rfl, hs, hs0, by simp⟩
                | succ n ih =>
                  obtain ⟨u, hus, hum, hu0, hule⟩ := ih
                  obtain ⟨v, hvu, hvm, hv0, hvle⟩ := hhalf u hum hu0
                  refine ⟨v, hvu.trans hus, hvm, hv0, hvle.trans ?_⟩
                  rw [pow_succ, ← div_div]
                  linarith
              obtain ⟨n, hn'⟩ := exists_pow_lt_of_lt_one (show 0 < ε / P.real s by positivity)
                (show (1/2 : ℝ) < 1 by norm_num)
              obtain ⟨u, hus, hum, hu0, hule⟩ := hn n
              refine ⟨u, hus, hum, hu0, hule.trans ?_⟩
              rw [one_div_pow, lt_div_iff₀ hs0] at hn'
              rw [div_le_iff₀ (by positivity)]
              have : P.real s / 2 ^ n < ε := by
                rw [div_lt_iff₀ (by positivity)]
                have := hn'; field_simp at this ⊢; linarith
              rw [div_lt_iff₀ (by positivity)] at this
              linarith
            intro E hE t ht0 htE
            have hstep : ∀ F : Set Ω, ∃ G : Set Ω, P.real F ≤ t → (G ⊆ E \ F ∧ MeasurableSet G ∧
                P.real G ≤ t - P.real F ∧ ∀ H ⊆ E \ F, MeasurableSet H → P.real H ≤ t - P.real F →
                  P.real H ≤ 2 * P.real G) := by
              intro F
              by_cases hF : P.real F ≤ t
              · let T : Set ℝ := {x | ∃ H ⊆ E \ F, MeasurableSet H ∧ P.real H ≤ t - P.real F ∧
                  P.real H = x}
                have hTne : (0 : ℝ) ∈ T := ⟨∅, Set.empty_subset _, MeasurableSet.empty, by simp; linarith,
                  by simp⟩
                have hTbdd : BddAbove T := ⟨1, by
                  rintro x ⟨H, -, -, -, rfl⟩; exact measureReal_le_one⟩
                have hT0 : 0 ≤ sSup T := le_csSup hTbdd hTne
                rcases hT0.eq_or_lt with h0 | h0
                · refine ⟨∅, fun _ => ⟨Set.empty_subset _, MeasurableSet.empty, by simp; linarith, ?_⟩⟩
                  intro H hH hHm hHle
                  have := le_csSup hTbdd ⟨H, hH, hHm, hHle, rfl⟩
                  simp; linarith
                · obtain ⟨x, ⟨G, hG, hGm, hGle, rfl⟩, hx⟩ := exists_lt_of_lt_csSup ⟨0, hTne⟩
                    (show sSup T / 2 < sSup T by linarith)
                  refine ⟨G, fun _ => ⟨hG, hGm, hGle, ?_⟩⟩
                  intro H hH hHm hHle
                  have := le_csSup hTbdd ⟨H, hH, hHm, hHle, rfl⟩
                  linarith
              · exact ⟨∅, fun h => absurd h hF⟩
            choose g hg using hstep
            let F : ℕ → Set Ω := fun n => Nat.rec ∅ (fun _ F => F ∪ g F) n
            have hF0 : F 0 = ∅ := rfl
            have hFs : ∀ n, F (n + 1) = F n ∪ g (F n) := fun n => rfl
            have hinv : ∀ n, MeasurableSet (F n) ∧ F n ⊆ E ∧ P.real (F n) ≤ t := by
              intro n
              induction n with
              | zero => simp [hF0, ht0]
              | succ n ih =>
                obtain ⟨hm, hsub, hle⟩ := ih
                obtain ⟨hgs, hgm, hgle, -⟩ := hg (F n) hle
                rw [hFs]
                refine ⟨hm.union hgm, Set.union_subset hsub (hgs.trans Set.sdiff_subset), ?_⟩
                rw [measureReal_union (Set.disjoint_left.2 fun x hx1 hx2 => (hgs hx2).2 hx1) hgm]
                linarith
            have hmeas : ∀ n, P.real (F (n + 1)) = P.real (F n) + P.real (g (F n)) := by
              intro n
              obtain ⟨hgs, hgm, -, -⟩ := hg (F n) (hinv n).2.2
              rw [hFs, measureReal_union _ hgm]
              exact Set.disjoint_left.2 fun x hx1 hx2 => (hgs hx2).2 hx1
            have hmono : Monotone F := monotone_nat_of_le_succ fun n => by
              rw [hFs]; exact Set.subset_union_left
            let Fi := ⋃ n, F n
            have hFim : MeasurableSet Fi := MeasurableSet.iUnion fun n => (hinv n).1
            have hFiE : Fi ⊆ E := Set.iUnion_subset fun n => (hinv n).2.1
            have hFn : ∀ n, P.real (F n) ≤ P.real Fi := fun n =>
              measureReal_mono (Set.subset_iUnion F n)
            have hFit : P.real Fi ≤ t := by
              have h1 : P Fi = ⨆ n, P (F n) := hmono.measure_iUnion
              have h2 : P Fi ≤ ENNReal.ofReal t := by
                rw [h1]; refine iSup_le fun n => ?_
                rw [← ENNReal.ofReal_toReal (measure_ne_top P (F n))]
                exact ENNReal.ofReal_le_ofReal (hinv n).2.2
              rw [measureReal_def]
              exact ENNReal.toReal_le_of_le_ofReal ht0 h2
            refine ⟨Fi, hFiE, hFim, le_antisymm hFit ?_⟩
            by_contra hlt
            push Not at hlt
            set δ := t - P.real Fi with hδ
            have hδ0 : 0 < δ := by linarith
            have hEF : 0 < P.real (E \ Fi) := by
              rw [measureReal_sdiff hFiE hFim]; linarith
            obtain ⟨H, hHs, hHm, hH0, hHle⟩ := hsmall _ (hE.diff hFim) hEF δ hδ0
            have hgrow : ∀ n, P.real H ≤ 2 * P.real (g (F n)) := by
              intro n
              exact (hg (F n) (hinv n).2.2).2.2.2 H (fun x hx => ⟨(hHs hx).1, fun h =>
                (hHs hx).2 (Set.mem_iUnion.2 ⟨n, h⟩)⟩) hHm (by linarith [hFn n])
            have hlin : ∀ n : ℕ, (n : ℝ) * (P.real H / 2) ≤ P.real (F n) := by
              intro n
              induction n with
              | zero => simp [hF0]
              | succ n ih => rw [hmeas, Nat.cast_succ]; linarith [hgrow n]
            obtain ⟨n, hn⟩ := exists_nat_gt (t / (P.real H / 2))
            have := hlin n
            rw [div_lt_iff₀ (by positivity)] at hn
            linarith [(hinv n).2.2]
          have hlevel : ∀ E : Set Ω, MeasurableSet E → ∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n) →
              (∀ n, p (n + 1) ≤ p n) → p 0 ≤ P.real E → (∀ ε > 0, ∃ n, p n < ε) →
              ∃ K : Ω → ℕ, Measurable K ∧ (∀ n, MeasurableSet {ω | n + 1 ≤ K ω}) ∧
                (∀ n, P.real {ω | n + 1 ≤ K ω} = p n) ∧ (∀ ω, ω ∉ E → K ω = 0) := by
            intro E hE p hp0 hpa hpE hpε
            have hex' : ∀ (S : Set Ω) (t : ℝ), ∃ F : Set Ω, MeasurableSet S → 0 ≤ t →
                t ≤ P.real S → F ⊆ S ∧ MeasurableSet F ∧ P.real F = t := by
              intro S t
              by_cases h : MeasurableSet S ∧ 0 ≤ t ∧ t ≤ P.real S
              · obtain ⟨F, h1, h2, h3⟩ := hexact S h.1 t h.2.1 h.2.2
                exact ⟨F, fun _ _ _ => ⟨h1, h2, h3⟩⟩
              · exact ⟨∅, fun a b c => absurd ⟨a, b, c⟩ h⟩
            choose ex hex using hex'
            let R : ℕ → Set Ω := fun n => Nat.rec (ex E (p 0)) (fun n S => ex S (p (n + 1))) n
            have hRs : ∀ n, R (n + 1) = ex (R n) (p (n + 1)) := fun n => rfl
            have hRinv : ∀ n, MeasurableSet (R n) ∧ P.real (R n) = p n := by
              intro n
              induction n with
              | zero =>
                obtain ⟨-, h2, h3⟩ := hex E (p 0) hE (hp0 0) hpE; exact ⟨h2, h3⟩
              | succ n ih =>
                obtain ⟨-, h2, h3⟩ := hex (R n) (p (n + 1)) ih.1 (hp0 _) (ih.2 ▸ hpa n)
                rw [hRs]; exact ⟨h2, h3⟩
            have hRsub : ∀ n, R (n + 1) ⊆ R n := fun n => by
              rw [hRs]; exact (hex (R n) (p (n + 1)) (hRinv n).1 (hp0 _) ((hRinv n).2 ▸ hpa n)).1
            have hR0E : R 0 ⊆ E := (hex E (p 0) hE (hp0 0) hpE).1
            have hRanti : Antitone R := antitone_nat_of_succ_le hRsub
            let I := ⋂ n, R n
            have hIm : MeasurableSet I := MeasurableSet.iInter fun n => (hRinv n).1
            have hI0 : P.real I = 0 := by
              by_contra h
              have hpos : 0 < P.real I := lt_of_le_of_ne measureReal_nonneg (Ne.symm h)
              obtain ⟨n, hn⟩ := hpε _ hpos
              have := measureReal_mono (μ := P) (Set.iInter_subset R n)
              rw [(hRinv n).2] at this; linarith
            let R' : ℕ → Set Ω := fun n => R n \ I
            have hR'm : ∀ n, MeasurableSet (R' n) := fun n => (hRinv n).1.diff hIm
            have hR'anti : ∀ m n, m ≤ n → R' n ⊆ R' m := fun m n h =>
              Set.diff_subset_diff_left (hRanti h)
            have hex2 : ∀ ω, ∃ m, ω ∉ R' m := by
              intro ω
              by_cases hω : ω ∈ I
              · exact ⟨0, fun h => h.2 hω⟩
              · simp only [I, Set.mem_iInter, not_forall] at hω
                obtain ⟨m, hm⟩ := hω
                exact ⟨m, fun h => hm h.1⟩
            let K : Ω → ℕ := fun ω => @Nat.find _ (fun _ => Classical.propDecidable _) (hex2 ω)
            have hK : ∀ n ω, n + 1 ≤ K ω ↔ ω ∈ R' n := by
              intro n ω
              simp only [K, Nat.le_find_iff, not_not]
              constructor
              · intro h; exact h n (Nat.lt_succ_self n)
              · intro h m hm; exact hR'anti m n (Nat.lt_succ_iff.1 hm) h
            have hKset : ∀ n, {ω | n + 1 ≤ K ω} = R' n := fun n => Set.ext fun ω => hK n ω
            refine ⟨K, ?_, fun n => by rw [hKset]; exact hR'm n, fun n => ?_, fun ω hω => ?_⟩
            · refine measurable_to_countable' fun x => ?_
              rcases x with _ | m
              · have : K ⁻¹' {0} = (R' 0)ᶜ := by
                  ext ω
                  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, ← hK 0 ω]
                  omega
                rw [this]; exact (hR'm 0).compl
              · have : K ⁻¹' {m + 1} = R' m \ R' (m + 1) := by
                  ext ω
                  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_diff, ← hK]
                  omega
                rw [this]; exact (hR'm m).diff (hR'm (m + 1))
            · rw [hKset, measureReal_sdiff (Set.iInter_subset R n) hIm, hI0, (hRinv n).2]; ring
            · have : ω ∉ R' 0 := fun h => hω (hR0E h.1)
              rw [← hK 0 ω] at this; omega
          have hmemb : ∀ f : Ω → ℝ, Measurable f → ∀ C : ℝ, (∀ ω, |f ω| ≤ C) → f ∈ Lq P q :=
            fun f hf C hC => ⟨hf, MemLp.of_bound hf.aestronglyMeasurable C
              (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC ω)⟩
          have hindL : ∀ B : Set Ω, MeasurableSet B → ∀ c : ℝ, B.indicator (fun _ => c) ∈ Lq P q :=
            fun B hB c => hmemb _ (measurable_const.indicator hB) |c| (fun ω => by
              by_cases h : ω ∈ B <;> simp [h])
          have hLIind : ∀ B C : Set Ω, MeasurableSet B → MeasurableSet C → P.real B = P.real C →
              ∀ c : ℝ, ρ (B.indicator fun _ => c) = ρ (C.indicator fun _ => c) := by
            intro B C hB hC hBC c
            apply hLI _ (hindL B hB c) _ (hindL C hC c)
            intro x
            simp only [TailRiskSharing.VaRConv.distFn]
            have key : ∀ D : Set Ω, MeasurableSet D → P.real {ω | D.indicator (fun _ => c) ω ≤ x} =
                (if c ≤ x then P.real D else 0) + (if 0 ≤ x then 1 - P.real D else 0) := by
              intro D hD
              have hcompl : P.real Dᶜ = 1 - P.real D := by
                rw [measureReal_compl hD]; simp
              by_cases h1 : c ≤ x <;> by_cases h2 : 0 ≤ x
              · have : {ω | D.indicator (fun _ => c) ω ≤ x} = Set.univ := by
                  ext ω; by_cases h : ω ∈ D <;> simp [h, h1, h2]
                rw [this]; simp [h1, h2]
              · have : {ω | D.indicator (fun _ => c) ω ≤ x} = D := by
                  ext ω; by_cases h : ω ∈ D <;> simp [h, h1, h2]
                rw [this]; simp [h1, h2]
              · have : {ω | D.indicator (fun _ => c) ω ≤ x} = Dᶜ := by
                  ext ω; by_cases h : ω ∈ D <;> simp [h, h1, h2]
                rw [this, hcompl]; simp [h1, h2]
              · have : {ω | D.indicator (fun _ => c) ω ≤ x} = ∅ := by
                  ext ω; by_cases h : ω ∈ D <;> simp [h, h1, h2]
                rw [this]; simp [h1, h2]
            rw [key B hB, key C hC, hBC]
          have hdyad : ∀ (c : ℝ) (R : ℕ → Set Ω), (∀ n, MeasurableSet (R n)) →
              (∀ n, R (n + 1) ⊆ R n) → (∀ n, P.real (R n) = 2 * P.real (R (n + 1))) →
              (∀ B : Set Ω, MeasurableSet B → B ⊆ R 0 → ∀ d : ℝ, 0 ≤ d →
                IsTailEvent P (B.indicator fun _ => c * d) A) →
              ∀ n : ℕ, ρ ((R n).indicator fun _ => c * 2 ^ n) = ρ ((R 0).indicator fun _ => c) := by
            intro c R hRm hRs hRp hT n
            have hR0 : ∀ n, R n ⊆ R 0 := fun n =>
              (antitone_nat_of_succ_le hRs) (Nat.zero_le n)
            induction n with
            | zero => simp
            | succ n ih =>
              rw [← ih]
              set u : ℝ := c * 2 ^ n with hu
              have hcu : c * 2 ^ (n + 1) = c * (2 ^ n * 2) := by ring
              have hd : (0 : ℝ) ≤ 2 ^ n := by positivity
              have hd2 : (0 : ℝ) ≤ 2 ^ n * 2 := by positivity
              have e1 : ((R n).indicator fun _ => c * (2 ^ n * 2)) =
                  ((R n).indicator fun _ => u) + ((R n).indicator fun _ => u) := by
                funext ω; by_cases h : ω ∈ R n <;> simp [h, hu] <;> ring
              have h1 := hAadd _ (hindL _ (hRm n) u) _ (hindL _ (hRm n) u)
                (hT _ (hRm n) (hR0 n) _ hd) (hT _ (hRm n) (hR0 n) _ hd)
              rw [← e1] at h1
              have e2 : ((R n).indicator fun _ => c * (2 ^ n * 2)) =
                  ((R (n + 1)).indicator fun _ => c * (2 ^ n * 2)) +
                  ((R n \ R (n + 1)).indicator fun _ => c * (2 ^ n * 2)) := by
                funext ω
                by_cases h : ω ∈ R (n + 1)
                · simp [h, hRs n h]
                · by_cases h' : ω ∈ R n <;> simp [h, h']
              have h2 := hAadd _ (hindL _ (hRm (n + 1)) (c * (2 ^ n * 2)))
                _ (hindL _ ((hRm n).diff (hRm (n + 1))) (c * (2 ^ n * 2)))
                (hT _ (hRm _) (hR0 _) _ hd2)
                (hT _ ((hRm n).diff (hRm (n + 1))) (Set.diff_subset.trans (hR0 n)) _ hd2)
              rw [← e2] at h2
              have h3 := hLIind _ _ ((hRm n).diff (hRm (n + 1))) (hRm (n + 1))
                (by rw [measureReal_sdiff (hRs n) (hRm _), hRp n]; ring) (c * (2 ^ n * 2))
              rw [hcu]
              linarith
          have hTailA : ∀ X : Ω → ℝ, (∀ ω, 0 ≤ X ω) → (∀ ω, ω ∉ A → X ω = 0) → IsTailEvent P X A :=
            fun X h0 hA => hTail X fun ω ω' _ h2 => by rw [hA ω' h2]; exact h0 ω
          have hTailAc : ∀ X : Ω → ℝ, (∀ ω, X ω ≤ 0) → (∀ ω, ω ∈ A → X ω = 0) →
              IsTailEvent P X A :=
            fun X h0 hA => hTail X fun ω ω' h1 _ => by rw [hA ω h1]; exact h0 ω'
          have hgeo : ∀ b : ℝ, 0 < b → ∀ ε > 0, ∃ n : ℕ, b * (1 / 2) ^ n < ε := by
            intro b hb ε hε
            obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hb) (show (1 / 2 : ℝ) < 1 by norm_num)
            refine ⟨n, ?_⟩
            rw [lt_div_iff₀ hb] at hn; linarith
          have hgeoA : ∀ b : ℝ, 0 ≤ b → ∀ n : ℕ, b * (1 / 2) ^ (n + 1) ≤ b * (1 / 2) ^ n := by
            intro b hb n
            have : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
            rw [pow_succ]; nlinarith
          set a := P.real A with ha
          -- positive side: `ρ (1_A) = 0` by a heavy tail in `L^q`
          have hα : ρ (A.indicator fun _ => (1 : ℝ)) = 0 := by
            obtain ⟨K, hKm, hKs, hKp, hKz⟩ := hlevel A hAm (fun n => a * (1 / 2) ^ n)
              (fun n => by positivity) (hgeoA a hA0.le) (by simp [ha]) (hgeo a hA0)
            let R : ℕ → Set Ω := fun n => {ω | n + 1 ≤ K ω}
            have hR0A : ∀ n, R n ⊆ A := fun n ω hω => by
              by_contra h; have := hKz ω h; simp only [R, Set.mem_setOf_eq] at hω; omega
            have hd := hdyad 1 R hKs (fun n ω hω => by simp only [R, Set.mem_setOf_eq] at hω ⊢; omega)
              (fun n => by simp only [R, hKp]; ring)
              (fun B hB hBR d hd => hTailA _ (fun ω => Set.indicator_nonneg
                  (fun _ _ => mul_nonneg zero_le_one hd) ω)
                (fun ω hω => Set.indicator_of_notMem (fun h => hω (hR0A 0 (hBR h))) _))
            set α := ρ ((R 0).indicator fun _ => (1 : ℝ)) with hαdef
            have hαA : ρ (A.indicator fun _ => (1 : ℝ)) = α :=
              hLIind _ _ hAm (hKs 0) (by simp only [R, hKp]; simp [ha]) 1
            rw [hαA]
            let Sm : ℕ → Ω → ℝ := fun N ω => ∑ k ∈ Finset.range N,
              (R k).indicator (fun _ => (1 : ℝ) * 2 ^ k) ω
            have hSm0 : Sm 0 = fun _ => 0 := by funext ω; simp [Sm]
            have hSms : ∀ N, Sm (N + 1) = Sm N + (R N).indicator (fun _ => (1 : ℝ) * 2 ^ N) := by
              intro N; funext ω; simp only [Sm, Finset.sum_range_succ, Pi.add_apply]
            have hSm : ∀ N : ℕ, Sm N ∈ Lq P q ∧ ρ (Sm N) = N * α ∧ (∀ ω, 0 ≤ Sm N ω) ∧
                (∀ ω, ω ∉ A → Sm N ω = 0) ∧ (∀ ω, Sm N ω ≤ 2 ^ (min N (K ω)) - 1) := by
              intro N
              induction N with
              | zero => rw [hSm0]; refine ⟨hconst 0, by simpa using hρ0, fun _ => le_rfl,
                  fun _ _ => rfl, fun ω => by simp⟩
              | succ N ih =>
                obtain ⟨h1, h2, h3, h4, h5⟩ := ih
                have hiN : ∀ ω, 0 ≤ (R N).indicator (fun _ => (1 : ℝ) * 2 ^ N) ω := fun ω => by
                  by_cases h : ω ∈ R N <;> simp [h]
                have hiA : ∀ ω, ω ∉ A → (R N).indicator (fun _ => (1 : ℝ) * 2 ^ N) ω = 0 :=
                  fun ω hω => Set.indicator_of_notMem (fun h => hω (hR0A N h)) _
                rw [hSms]
                refine ⟨hadd _ h1 _ (hindL _ (hKs N) _), ?_, fun ω => ?_, fun ω hω => ?_, fun ω => ?_⟩
                · rw [hAadd _ h1 _ (hindL _ (hKs N) _) (hTailA _ h3 h4) (hTailA _ hiN hiA), h2,
                    hd N]
                  push_cast; ring
                · simp only [Pi.add_apply]; linarith [h3 ω, hiN ω]
                · simp only [Pi.add_apply]; rw [h4 ω hω, hiA ω hω]; simp
                · simp only [Pi.add_apply]
                  have := h5 ω
                  by_cases h : N + 1 ≤ K ω
                  · have hm1 : min (N + 1) (K ω) = N + 1 := min_eq_left h
                    have hm2 : min N (K ω) = N := min_eq_left (by omega)
                    rw [hm1]; rw [hm2] at this
                    have : (R N).indicator (fun _ => (1 : ℝ) * 2 ^ N) ω = 2 ^ N := by
                      rw [Set.indicator_of_mem (show ω ∈ R N from h)]; ring
                    rw [this, pow_succ]; linarith
                  · have hm1 : min (N + 1) (K ω) = min N (K ω) := by omega
                    have : (R N).indicator (fun _ => (1 : ℝ) * 2 ^ N) ω = 0 :=
                      Set.indicator_of_notMem (show ω ∉ R N from h) _
                    rw [hm1, this]; linarith
            let Y : Ω → ℝ := fun ω => (2 : ℝ) ^ (K ω)
            have hYm : Measurable Y := (measurable_from_nat (f := fun n : ℕ => (2 : ℝ) ^ n)).comp hKm
            have hYL : Y ∈ Lq P q := by
              refine ⟨hYm, ?_⟩
              rcases eq_or_ne q 0 with hq0 | hq0
              · subst hq0; exact memLp_zero_iff_aestronglyMeasurable.2 hYm.aestronglyMeasurable
              have hqtop : q ≠ ⊤ := ne_top_of_lt hq
              refine ⟨hYm.aestronglyMeasurable, ?_⟩
              rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hq0 hqtop]
              set r := q.toReal with hr
              have hr1 : r < 1 := by
                have := (ENNReal.toReal_lt_toReal hqtop ENNReal.one_ne_top).2 hq; simpa using this
              let g : ℕ → ENNReal := fun n => ((2 : ENNReal) ^ r * 2⁻¹) ^ n
              have hlt1 : (2 : ENNReal) ^ r * 2⁻¹ < 1 := by
                have h2 : (2 : ENNReal) ^ r < 2 := by
                  have := ENNReal.rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) (by simp) hr1
                  simpa using this
                calc (2 : ENNReal) ^ r * 2⁻¹ < 2 * 2⁻¹ :=
                      ENNReal.mul_lt_mul_left (by norm_num : (2⁻¹ : ENNReal) ≠ 0) (by simp : (2⁻¹ : ENNReal) ≠ ⊤) h2
                  _ = 1 := ENNReal.mul_inv_cancel (by simp) (by simp)
              have hterm : ∀ ω, ‖Y ω‖ₑ ^ r = ((2 : ENNReal) ^ r) ^ (K ω) := by
                intro ω
                simp only [Y]
                rw [enorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm,
                  ENNReal.rpow_mul, ENNReal.rpow_natCast]
                congr 2
                rw [Real.enorm_of_nonneg (by norm_num)]
                simp
              have hPK : ∀ n : ℕ, P (K ⁻¹' {n}) ≤ 2 * 2⁻¹ ^ n := by
                intro n
                rcases n with _ | m
                · calc P (K ⁻¹' {0}) ≤ 1 := prob_le_one
                    _ ≤ 2 * 2⁻¹ ^ 0 := by simp
                · have hsub : K ⁻¹' {m + 1} ⊆ {ω | m + 1 ≤ K ω} := fun ω hω => by
                    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
                    simp only [Set.mem_setOf_eq]; omega
                  calc P (K ⁻¹' {m + 1}) ≤ P {ω | m + 1 ≤ K ω} := measure_mono hsub
                    _ = ENNReal.ofReal (a * (1 / 2) ^ m) := by
                      rw [← hKp m, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
                    _ ≤ ENNReal.ofReal ((1 / 2) ^ m) := by
                      apply ENNReal.ofReal_le_ofReal
                      have : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
                      nlinarith [hA1]
                    _ = 2 * 2⁻¹ ^ (m + 1) := by
                      rw [ENNReal.ofReal_pow (by norm_num), pow_succ, mul_comm, mul_assoc,
                        ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
                      congr 1
                      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
              calc ∫⁻ ω, ‖Y ω‖ₑ ^ r ∂P = ∫⁻ ω, (fun n : ℕ => ((2 : ENNReal) ^ r) ^ n) (K ω) ∂P :=
                    lintegral_congr fun ω => hterm ω
                _ = ∫⁻ n, ((2 : ENNReal) ^ r) ^ n ∂(P.map K) :=
                    (lintegral_map measurable_from_nat hKm).symm
                _ = ∑' n, ((2 : ENNReal) ^ r) ^ n * (P.map K) {n} := lintegral_countable' _
                _ ≤ ∑' n, 2 * g n := ENNReal.tsum_le_tsum fun n => by
                    rw [Measure.map_apply hKm (measurableSet_singleton n)]
                    calc ((2 : ENNReal) ^ r) ^ n * P (K ⁻¹' {n}) ≤ ((2 : ENNReal) ^ r) ^ n * (2 * 2⁻¹ ^ n) :=
                          mul_le_mul' le_rfl (hPK n)
                      _ = 2 * g n := by simp only [g]; rw [mul_pow]; ring
                _ = 2 * (1 - (2 : ENNReal) ^ r * 2⁻¹)⁻¹ := by
                    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
                _ < ⊤ := ENNReal.mul_lt_top (by simp)
                    (ENNReal.inv_lt_top.2 (tsub_pos_of_lt hlt1))
            have hα0 : 0 ≤ α := by
              have := hM _ (hconst 0) _ (hindL _ (hKs 0) 1) (fun ω =>
                Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
              rw [hρ0] at this; exact this
            have hαN : ∀ N : ℕ, N * α ≤ ρ Y := by
              intro N
              rw [← (hSm N).2.1]
              refine hM _ (hSm N).1 _ hYL fun ω => ((hSm N).2.2.2.2 ω).trans ?_
              have : (2 : ℝ) ^ (min N (K ω)) ≤ 2 ^ (K ω) :=
                pow_le_pow_right₀ (by norm_num) (min_le_right _ _)
              simp only [Y]; linarith
            by_contra hne
            have hαpos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hne)
            obtain ⟨N, hN⟩ := exists_nat_gt (ρ Y / α)
            have := hαN N
            rw [div_lt_iff₀ hαpos] at hN
            linarith
          -- negative side: `ρ (-1_{Aᶜ}) ≥ 0` by mass escaping to `-∞` (Axiom P)
          have hβ : 0 ≤ ρ (Aᶜ.indicator fun _ => (-1 : ℝ)) := by
            have hb : 0 < P.real Aᶜ := by
              rw [measureReal_compl hAm]; simp; linarith
            obtain ⟨K, hKm, hKs, hKp, hKz⟩ := hlevel Aᶜ hAm.compl (fun n => P.real Aᶜ * (1 / 2) ^ n)
              (fun n => by positivity) (hgeoA _ hb.le) (by simp) (hgeo _ hb)
            let R : ℕ → Set Ω := fun n => {ω | n + 1 ≤ K ω}
            have hR0A : ∀ n, R n ⊆ Aᶜ := fun n ω hω => by
              by_contra h; have := hKz ω h; simp only [R, Set.mem_setOf_eq] at hω; omega
            have hd := hdyad (-1) R hKs (fun n ω hω => by simp only [R, Set.mem_setOf_eq] at hω ⊢; omega)
              (fun n => by simp only [R, hKp]; ring)
              (fun B hB hBR d hd => hTailAc _ (fun ω => Set.indicator_nonpos
                  (fun _ _ => by linarith) ω)
                (fun ω hω => Set.indicator_of_notMem (fun h => hR0A 0 (hBR h) hω) _))
            have hβA : ρ (Aᶜ.indicator fun _ => (-1 : ℝ)) = ρ ((R 0).indicator fun _ => (-1 : ℝ)) :=
              hLIind _ _ hAm.compl (hKs 0) (by simp only [R, hKp]; simp) (-1)
            rw [hβA]
            have hconv : ∀ ω, Tendsto (fun n => (R n).indicator (fun _ => (-1 : ℝ) * 2 ^ n) ω) atTop
                (𝓝 ((fun _ => (0 : ℝ)) ω)) := by
              intro ω
              apply tendsto_atTop_of_eventually_const (i₀ := K ω)
              intro n hn
              have : ω ∉ R n := by simp only [R, Set.mem_setOf_eq]; omega
              simp [this]
            have hL : Tendsto (fun n => ρ ((R n).indicator (fun _ => (-1 : ℝ) * 2 ^ n))) atTop
                (𝓝 (ρ ((R 0).indicator fun _ => (-1 : ℝ)))) := by
              simp only [hd]; exact tendsto_const_nhds
            have h := hFat _ _ (fun n => hindL _ (hKs n) _) (hconst 0) hconv _ hL
            rwa [hρ0] at h
          have hκ1 : ρ (fun _ => (1 : ℝ)) = 0 := by
            have e : (A.indicator fun _ => (1 : ℝ)) =
                (fun _ => (1 : ℝ)) + (Aᶜ.indicator fun _ => (-1 : ℝ)) := by
              funext ω; by_cases h : ω ∈ A <;> simp [h]
            have h1 := hAadd _ (hconst 1) _ (hindL _ hAm.compl (-1)) (hTail _ fun _ _ _ _ => le_rfl)
              (hTailAc _ (fun ω => by by_cases h : ω ∈ Aᶜ <;> simp [h])
                (fun ω hω => by simp [hω]))
            rw [← e, hα] at h1
            have h2 := hM _ (hconst 0) _ (hconst 1) (fun _ => zero_le_one)
            rw [hρ0] at h2
            linarith
          have hcadd : ∀ c d : ℝ, ρ (fun _ => c + d) = ρ (fun _ => c) + ρ (fun _ => d) := by
            intro c d
            have h := hAadd _ (hconst c) _ (hconst d) (hTail _ fun _ _ _ _ => le_rfl)
              (hTail _ fun _ _ _ _ => le_rfl)
            have he : ((fun _ : Ω => c) + fun _ => d) = fun _ => c + d := by funext ω; simp
            rwa [he] at h
          have hnat : ∀ n : ℕ, ρ (fun _ => (n : ℝ)) = 0 := by
            intro n
            induction n with
            | zero => simpa using hρ0
            | succ n ih => rw [Nat.cast_succ, hcadd, ih, hκ1]; simp
          have hnegnat : ∀ n : ℕ, ρ (fun _ => -(n : ℝ)) = 0 := by
            intro n
            have h := hcadd (n : ℝ) (-(n : ℝ))
            rw [add_neg_cancel, hρ0, hnat] at h
            linarith
          have hκ : ∀ c : ℝ, ρ (fun _ => c) = 0 := by
            intro c
            obtain ⟨n, hn⟩ := exists_nat_ge |c|
            have h1 := hM _ (hconst c) _ (hconst (n : ℝ)) (fun _ => (le_abs_self c).trans hn)
            have h2 := hM _ (hconst (-(n : ℝ))) _ (hconst c)
              (fun _ => by linarith [neg_abs_le c])
            rw [hnat] at h1
            rw [hnegnat] at h2
            linarith
          have hbdd : ∀ X ∈ Lq P q, ∀ C : ℝ, (∀ ω, |X ω| ≤ C) → ρ X = 0 := by
            intro X hX C hC
            have h1 := hM X hX _ (hconst C) (fun ω => (abs_le.1 (hC ω)).2)
            have h2 := hM _ (hconst (-C)) X hX (fun ω => (abs_le.1 (hC ω)).1)
            rw [hκ] at h1 h2
            linarith
          have hupper : ∀ X ∈ Lq P q, ρ X ≤ 0 := by
            intro X hX
            let ξ : ℕ → Ω → ℝ := fun k ω => max (min (X ω) k) (-(k : ℝ))
            have hξb : ∀ k ω, |ξ k ω| ≤ |X ω| := by
              intro k ω
              simp only [ξ, abs_le]
              constructor
              · rw [le_max_iff]
                by_cases h : (k : ℝ) ≤ |X ω|
                · right; linarith
                · left
                  rw [le_min_iff]
                  exact ⟨neg_abs_le _, by linarith [abs_nonneg (X ω)]⟩
              · rw [max_le_iff]; constructor
                · exact (min_le_left _ _).trans (le_abs_self _)
                · linarith [abs_nonneg (X ω), (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
            have hξL : ∀ k, ξ k ∈ Lq P q := by
              intro k
              have hm : Measurable (ξ k) := (hX.1.min measurable_const).max measurable_const
              refine ⟨hm, hX.2.mono hm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)⟩
              simpa [Real.norm_eq_abs] using hξb k ω
            have hξ0 : ∀ k, ρ (ξ k) = 0 := fun k =>
              hbdd _ (hξL k) k (fun ω => by
                simp only [ξ, abs_le]; constructor
                · exact le_max_right _ _
                · rw [max_le_iff]; exact ⟨min_le_right _ _, by
                    linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]⟩)
            have hconv : ∀ ω, Tendsto (fun k => ξ k ω) atTop (𝓝 (X ω)) := by
              intro ω
              obtain ⟨N, hN⟩ := exists_nat_ge |X ω|
              apply tendsto_atTop_of_eventually_const (i₀ := N)
              intro k hk
              have hk' : |X ω| ≤ k := hN.trans (by exact_mod_cast hk)
              rw [abs_le] at hk'
              simp only [ξ]
              rw [min_eq_left hk'.2, max_eq_left (by linarith)]
            have hL : Tendsto (fun k => ρ (ξ k)) atTop (𝓝 0) := by
              simp only [hξ0]; exact tendsto_const_nhds
            exact hFat ξ X hξL hX hconv 0 hL
          have hnonpos : ∀ V ∈ Lq P q, (∀ ω, V ω ≤ 0) →
              (∀ ω ω', ω ∈ A → ω' ∉ A → V ω' ≤ V ω) → 0 ≤ ρ V := by
            intro V hV hV0 hVt
            let β : ℕ → Ω → ℝ := fun k ω => max (V ω) (-(k : ℝ))
            let η : ℕ → Ω → ℝ := fun k ω => min (V ω + k) 0
            have hmemb : ∀ W : Ω → ℝ, Measurable W → (∀ ω, |W ω| ≤ |V ω|) → W ∈ Lq P q :=
              fun W hW hb => ⟨hW, hV.2.mono hW.aestronglyMeasurable
                (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hb ω)⟩
            have hβL : ∀ k, β k ∈ Lq P q := fun k =>
              hmemb _ (hV.1.max measurable_const) (fun ω => by
                have := hV0 ω
                simp only [β]
                rw [abs_of_nonpos (max_le this (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])),
                  abs_of_nonpos this]
                linarith [le_max_left (V ω) (-(k : ℝ))])
            have hηL : ∀ k, η k ∈ Lq P q := fun k =>
              hmemb _ ((hV.1.add measurable_const).min measurable_const) (fun ω => by
                have := hV0 ω
                simp only [η]
                rw [abs_of_nonpos (min_le_right _ _), abs_of_nonpos this]
                have : V ω ≤ min (V ω + k) 0 :=
                  le_min (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) this
                linarith)
            have hsum : ∀ k, β k + η k = V := by
              intro k; funext ω
              simp only [Pi.add_apply, β, η]
              rcases le_total (V ω) (-(k : ℝ)) with h | h
              · rw [max_eq_right h, min_eq_left (by linarith)]; ring
              · rw [max_eq_left h, min_eq_right (by linarith)]; ring
            have hβ0 : ∀ k, ρ (β k) = 0 := fun k =>
              hbdd _ (hβL k) k (fun ω => by
                simp only [β]
                rw [abs_le]; constructor
                · exact le_max_right _ _
                · exact max_le ((hV0 ω).trans (Nat.cast_nonneg k)) (by
                    linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]))
            have hηeq : ∀ k, ρ (η k) = ρ V := by
              intro k
              have h := hAadd _ (hβL k) _ (hηL k)
                (hTail _ fun ω ω' h1 h2 => max_le_max (hVt ω ω' h1 h2) le_rfl)
                (hTail _ fun ω ω' h1 h2 => min_le_min (by linarith [hVt ω ω' h1 h2]) le_rfl)
              rw [hsum, hβ0] at h
              linarith
            have hconv : ∀ ω, Tendsto (fun k => η k ω) atTop (𝓝 ((fun _ => (0 : ℝ)) ω)) := by
              intro ω
              obtain ⟨N, hN⟩ := exists_nat_ge (-V ω)
              apply tendsto_atTop_of_eventually_const (i₀ := N)
              intro k hk
              have hk' : -V ω ≤ k := hN.trans (by exact_mod_cast hk)
              simp only [η]
              exact min_eq_right (by linarith)
            have hL : Tendsto (fun k => ρ (η k)) atTop (𝓝 (ρ V)) := by
              simp only [hηeq]; exact tendsto_const_nhds
            have h := hFat η _ hηL (hconst 0) hconv (ρ V) hL
            rwa [hρ0] at h
          have hlower : ∀ X ∈ Lq P q, 0 ≤ ρ X := by
            intro X hX
            let N : Ω → ℕ := fun ω => ⌈|X ω|⌉₊
            have hNm : Measurable N := hX.1.abs.nat_ceil
            have hNs : ∀ n : ℕ, MeasurableSet {ω | n + 1 ≤ N ω} := fun n =>
              hNm (measurableSet_Ici (a := n + 1))
            let p : ℕ → ℝ := fun n => P.real {ω | n + 1 ≤ N ω}
            have hpε : ∀ ε > 0, ∃ n, p n < ε := by
              intro ε hε
              have hanti : Antitone fun n : ℕ => {ω | n + 1 ≤ N ω} := fun m n h ω hω => by
                simp only [Set.mem_setOf_eq] at hω ⊢; omega
              have hT := tendsto_measure_iInter_atTop (μ := P)
                (fun n => (hNs n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
              have hempty : (⋂ n : ℕ, {ω | n + 1 ≤ N ω}) = ∅ := by
                ext ω; simp only [Set.mem_iInter, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
                  not_forall]
                exact ⟨N ω, by omega⟩
              rw [hempty, measure_empty] at hT
              have hT' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT
              simp only [ENNReal.toReal_zero] at hT'
              obtain ⟨n, hn⟩ := (hT'.eventually (gt_mem_nhds hε)).exists
              exact ⟨n, by simpa [p, measureReal_def] using hn⟩
            have hAc : 0 < P.real Aᶜ := by rw [measureReal_compl hAm]; simp; linarith
            obtain ⟨n0, hn0⟩ := hpε _ hAc
            obtain ⟨K, hKm, hKs, hKp, hKz⟩ := hlevel Aᶜ hAm.compl (fun n => p (n + n0))
              (fun n => measureReal_nonneg) (fun n => measureReal_mono (fun ω hω => by
                simp only [Set.mem_setOf_eq] at hω ⊢; omega)) (by simpa using hn0.le)
              (fun ε hε => by
                obtain ⟨n, hn⟩ := hpε ε hε
                refine ⟨n, lt_of_le_of_lt (measureReal_mono (fun ω hω => ?_)) hn⟩
                simp only [Set.mem_setOf_eq] at hω ⊢; omega)
            let W : Ω → ℝ := fun ω => -((max (N ω) n0 : ℕ) : ℝ)
            let V : Ω → ℝ := fun ω => -((n0 + K ω : ℕ) : ℝ)
            have hWm : Measurable W :=
              ((measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp (hNm.max measurable_const)).neg
            have hVm : Measurable V :=
              ((measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp
                (measurable_const.add hKm)).neg
            have hlaw : ∀ m : ℕ, P.real {ω | m ≤ max (N ω) n0} = P.real {ω | m ≤ n0 + K ω} := by
              intro m
              by_cases hm : m ≤ n0
              · have e1 : {ω | m ≤ max (N ω) n0} = Set.univ := by
                  ext ω; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]; omega
                have e2 : {ω | m ≤ n0 + K ω} = Set.univ := by
                  ext ω; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]; omega
                rw [e1, e2]
              · obtain ⟨j, rfl⟩ : ∃ j, m = j + n0 + 1 := ⟨m - n0 - 1, by omega⟩
                have e1 : {ω | j + n0 + 1 ≤ max (N ω) n0} = {ω | (j + n0) + 1 ≤ N ω} := by
                  ext ω; simp only [Set.mem_setOf_eq]; omega
                have e2 : {ω | j + n0 + 1 ≤ n0 + K ω} = {ω | j + 1 ≤ K ω} := by
                  ext ω; simp only [Set.mem_setOf_eq]; omega
                rw [e1, e2, hKp j]
            have hSL : SameLaw P W V := by
              intro x
              simp only [TailRiskSharing.VaRConv.distFn]
              have e : ∀ f : Ω → ℕ, {ω | -((f ω : ℕ) : ℝ) ≤ x} = {ω | ⌈-x⌉₊ ≤ f ω} := by
                intro f; ext ω; simp only [Set.mem_setOf_eq, Nat.ceil_le]
                constructor <;> intro h <;> linarith
              have e1 := e (fun ω => max (N ω) n0)
              have e2 := e (fun ω => n0 + K ω)
              try simp only at e1 e2
              simp only [W, V]
              rw [e1, e2]
              exact hlaw _
            have hWL : W ∈ Lq P q := by
              refine ⟨hWm, ?_⟩
              have hg : MemLp (fun ω => ‖X ω‖ + ((n0 : ℝ) + 1)) q P :=
                hX.2.norm.add (memLp_const _)
              refine hg.mono hWm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
              simp only [W, norm_neg, Real.norm_eq_abs, Nat.abs_cast]
              have h1 : ((max (N ω) n0 : ℕ) : ℝ) ≤ (N ω : ℝ) + n0 := by
                exact_mod_cast (show max (N ω) n0 ≤ N ω + n0 by omega)
              have h2 : (N ω : ℝ) < |X ω| + 1 := Nat.ceil_lt_add_one (abs_nonneg _)
              rw [abs_of_nonneg (by positivity)]
              linarith
            have hid : IdentDistrib V W P P := by
              refine ⟨hVm.aemeasurable, hWm.aemeasurable, ?_⟩
              refine Measure.ext_of_Iic _ _ fun x => ?_
              rw [Measure.map_apply hVm measurableSet_Iic, Measure.map_apply hWm measurableSet_Iic]
              have := hSL x
              simp only [TailRiskSharing.VaRConv.distFn, measureReal_def] at this
              exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
                this).symm
            have hVL : V ∈ Lq P q := ⟨hVm, hid.memLp_iff.2 hWL.2⟩
            have hV0 : ∀ ω, V ω ≤ 0 := fun ω => by simp only [V]; exact neg_nonpos.2 (Nat.cast_nonneg _)
            have hVt : ∀ ω ω', ω ∈ A → ω' ∉ A → V ω' ≤ V ω := by
              intro ω ω' h1 _
              have : K ω = 0 := hKz ω (fun h => h h1)
              simp only [V, this]; push_cast; linarith [(Nat.cast_nonneg (K ω') : (0:ℝ) ≤ K ω')]
            have h1 := hM W hWL X hX (fun ω => by
              simp only [W]
              have h1 : |X ω| ≤ (N ω : ℝ) := Nat.le_ceil _
              have h2 : (N ω : ℝ) ≤ ((max (N ω) n0 : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
              linarith [neg_abs_le (X ω)])
            have h2 := hLI W hWL V hVL hSL
            have h3 := hnonpos V hVL hV0 hVt
            linarith
          intro X hX
          exact le_antisymm (hupper X hX) (hlower X hX)
        · intro h0
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro X hX Y hY _
            rw [h0 X hX, h0 Y hY]
          · intro X hX Y hY _
            rw [h0 X hX, h0 Y hY]
          · intro ξ X hξ hX _ L hL
            have he : (fun k => ρ (ξ k)) = fun _ => (0 : ℝ) := funext fun k => h0 _ (hξ k)
            rw [he] at hL
            rw [h0 X hX]
            exact le_of_eq (tendsto_nhds_unique tendsto_const_nhds hL)
          · obtain ⟨t, -, ht, htpos, htlt⟩ := hP Set.univ MeasurableSet.univ (by simp)
            refine ⟨t, ht, ?_, ?_, ?_⟩
            · exact ENNReal.toReal_pos htpos.ne' (measure_ne_top _ _)
            · have : P.real t < P.real Set.univ :=
                (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2 htlt
              simpa using this
            · intro X hX Y hY _ _
              rw [h0 _ (hadd X hX Y hY), h0 X hX, h0 Y hY]
              simp
