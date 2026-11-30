-- Prove2me | solution 1 for ESAxioms.Characterization.Supplement.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:28:08.091521+00:00
-- url     : https://prove2.me/submissions/a3dba776-0d58-44dc-975d-af2103071c7c

import Mathlib
import Definitions.hex_55.hex_e9.Def_ESAxioms_Characterization_Supplement_Setting

open MeasureTheory ProbabilityTheory

open ESAxioms
open ESAxioms.Characterization
open ESAxioms.Characterization.Supplement

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hP : TailRiskSharing.VaRConv.IsAtomless P) {n : ℕ} (Xs : Fin n → Ω → ℝ)
    (hXs : ∀ i, Measurable (Xs i)) :
    (∀ p ∈ Set.Ioo (0 : ℝ) 1, IsPConcentrated P p Xs) ↔ IsComonotonic P Xs := by
      classical
      have tail_contra : ∀ (X : Ω → ℝ) (A U V : Set Ω),
          (∀ᵐ z ∂(P.prod P), z.1 ∈ A → z.2 ∉ A → X z.2 ≤ X z.1) →
          U ⊆ A → V ⊆ Aᶜ → (∀ u ∈ U, ∀ v ∈ V, X u < X v) → P U = 0 ∨ P V = 0 := by
        intro X A U V hA hU hV hUV
        have h0 : P.prod P (U ×ˢ V) = 0 := by
          apply measure_mono_null _ (ae_iff.mp hA)
          rintro ⟨u, v⟩ ⟨hu, hv⟩
          simp only [Set.mem_setOf_eq]
          intro h
          exact absurd (h (hU hu) (hV hv)) (not_le.mpr (hUV u hu v hv))
        rw [Measure.prod_prod] at h0
        exact mul_eq_zero.mp h0
      constructor
      · intro hconc
        have key : ∀ i j : Fin n, ∀ r s : ℝ, P {ω | Xs i ω < r ∧ s < Xs j ω} = 0 ∨
            P {ω | Xs j ω < s ∧ r < Xs i ω} = 0 := by
          intro i j r s
          by_contra hcon
          push_neg at hcon
          obtain ⟨hE, hF⟩ := hcon
          set E := {ω | Xs i ω < r ∧ s < Xs j ω} with hEdef
          set F := {ω | Xs j ω < s ∧ r < Xs i ω} with hFdef
          set L := {ω | Xs i ω < r} with hLdef
          have hLm : MeasurableSet L := measurableSet_lt (hXs i) measurable_const
          have hEL : E ⊆ L := fun ω h => h.1
          have hFL : F ⊆ Lᶜ := fun ω h => by
            simp only [hLdef, Set.mem_compl_iff, Set.mem_setOf_eq, not_lt]; exact h.2.le
          have hEr : 0 < P.real E := ENNReal.toReal_pos hE (measure_ne_top P E)
          have hFr : 0 < P.real F := ENNReal.toReal_pos hF (measure_ne_top P F)
          set p := P.real L with hpdef
          have hLc : P.real Lᶜ = 1 - p := by
            rw [measureReal_compl hLm, probReal_univ]
          have hp0 : 0 < p := lt_of_lt_of_le hEr (measureReal_mono hEL)
          have hp1 : p < 1 := by
            have := measureReal_mono (μ := P) hFL
            linarith
          obtain ⟨A, hA⟩ := hconc p ⟨hp0, hp1⟩
          obtain ⟨⟨hAm, -, -, hAi⟩, hPA⟩ := hA i
          obtain ⟨⟨-, -, -, hAj⟩, -⟩ := hA j
          have h1 : P (A ∩ L) = 0 ∨ P (Aᶜ ∩ Lᶜ) = 0 :=
            tail_contra (Xs i) A (A ∩ L) (Aᶜ ∩ Lᶜ) hAi Set.inter_subset_left Set.inter_subset_left
              (fun u hu v hv => by
                have h1 := hu.2; have h2 := hv.2
                simp only [hLdef, Set.mem_compl_iff, Set.mem_setOf_eq, not_lt] at h1 h2
                linarith)
          have heq : P.real (A ∩ L) = P.real (Aᶜ ∩ Lᶜ) := by
            have e1 := measureReal_inter_add_sdiff (μ := P) (s := A) hLm
            have e2 := measureReal_inter_add_sdiff (μ := P) (s := Lᶜ) hAm
            have s1 : A \ L = Lᶜ ∩ A := by ext; simp; tauto
            have s2 : Lᶜ \ A = Aᶜ ∩ Lᶜ := by ext; simp; tauto
            rw [s1] at e1; rw [s2] at e2
            linarith
          have hboth : P (A ∩ L) = 0 ∧ P (Aᶜ ∩ Lᶜ) = 0 := by
            rcases h1 with h | h
            · refine ⟨h, ?_⟩
              rw [← measureReal_eq_zero_iff] at h ⊢; linarith
            · refine ⟨?_, h⟩
              rw [← measureReal_eq_zero_iff] at h ⊢; linarith
          have h2 := tail_contra (Xs j) A (F ∩ A) (E ∩ Aᶜ) hAj Set.inter_subset_right
            Set.inter_subset_right (fun u hu v hv => by
              have h1 := hu.1.1; have h2 := hv.1.2
              linarith)
          rcases h2 with h | h
          · apply hF
            apply le_zero_iff.mp
            calc P F ≤ P (F ∩ A) + P (F \ A) := measure_le_inter_add_sdiff P F A
              _ ≤ 0 + P (Aᶜ ∩ Lᶜ) := by
                  rw [h]; gcongr
                  intro ω hω; exact ⟨hω.2, hFL hω.1⟩
              _ = 0 := by rw [hboth.2]; simp
          · apply hE
            apply le_zero_iff.mp
            calc P E ≤ P (E ∩ Aᶜ) + P (E \ Aᶜ) := measure_le_inter_add_sdiff P E Aᶜ
              _ ≤ 0 + P (A ∩ L) := by
                  rw [h]; gcongr
                  intro ω hω
                  exact ⟨by simpa using hω.2, hEL hω.1⟩
              _ = 0 := by rw [hboth.1]; simp
        let G : Set Ω := {ω | ∀ i j : Fin n, ∀ r s : ℚ,
          P {ω | Xs i ω < r ∧ (s:ℝ) < Xs j ω} = 0 → ¬ (Xs i ω < r ∧ (s:ℝ) < Xs j ω)}
        have hG : ∀ᵐ ω ∂P, ω ∈ G := by
          simp only [G, Set.mem_setOf_eq]
          rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro r
          rw [ae_all_iff]; intro s
          by_cases h : P {ω | Xs i ω < r ∧ (s:ℝ) < Xs j ω} = 0
          · have := measure_eq_zero_iff_ae_notMem.mp h
            filter_upwards [this] with ω hω _
            exact hω
          · exact Filter.Eventually.of_forall (fun ω h' => absurd h' h)
        have conc : ∀ ω ∈ G, ∀ ω' ∈ G, ∀ i j, Xs i ω < Xs i ω' → Xs j ω ≤ Xs j ω' := by
          intro ω hω ω' hω' i j hi
          by_contra hj
          push_neg at hj
          obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hi
          obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn hj
          rcases key i j r s with h | h
          · exact hω i j r s h ⟨hr1, hs2⟩
          · exact hω' j i s r h ⟨hs1, hr2⟩
        let S : Ω → ℝ := fun ω => ∑ j, Xs j ω
        have hSm : Measurable S := Finset.measurable_sum _ (fun j _ => hXs j)
        have lip : ∀ ω ∈ G, ∀ ω' ∈ G, ∀ i, Xs i ω - Xs i ω' ≤ max (S ω - S ω') 0 := by
          intro ω hω ω' hω' i
          by_cases h : Xs i ω ≤ Xs i ω'
          · exact le_max_of_le_right (by linarith)
          · push_neg at h
            apply le_max_of_le_left
            have hall : ∀ j, Xs j ω' ≤ Xs j ω := fun j => conc ω' hω' ω hω i j h
            have : S ω - S ω' = ∑ j, (Xs j ω - Xs j ω') := by
              simp only [S, Finset.sum_sub_distrib]
            rw [this]
            exact Finset.single_le_sum (f := fun j => Xs j ω - Xs j ω')
              (fun j _ => by linarith [hall j]) (Finset.mem_univ i)
        obtain ⟨ω₀, hω₀⟩ := hG.exists
        haveI : Nonempty G := ⟨⟨ω₀, hω₀⟩⟩
        let f : Fin n → ℝ → ℝ := fun i z => ⨆ ω : G, (Xs i ω - max (S ω - z) 0)
        have bdd : ∀ i z, BddAbove (Set.range fun ω : G => (Xs i ω - max (S ω - z) 0)) := by
          intro i z
          refine ⟨Xs i ω₀ + max (z - S ω₀) 0, ?_⟩
          rintro _ ⟨⟨ω, hω⟩, rfl⟩
          have h1 := lip ω hω ω₀ hω₀ i
          have h2 : max (S ω - S ω₀) 0 ≤ max (S ω - z) 0 + max (z - S ω₀) 0 :=
            max_le (by linarith [le_max_left (S ω - z) 0, le_max_left (z - S ω₀) 0])
              (by positivity)
          simp only
          linarith
        refine ⟨S, hSm, f, ?_, ?_⟩
        · intro i z z' hzz'
          apply ciSup_mono (bdd i z')
          intro ω
          have : max (S ω - z') 0 ≤ max (S ω - z) 0 := max_le_max (by linarith) le_rfl
          linarith
        · intro i
          filter_upwards [hG] with ω₁ hω₁
          apply le_antisymm
          · exact le_ciSup_of_le (bdd i (S ω₁)) ⟨ω₁, hω₁⟩ (by simp)
          · apply ciSup_le
            rintro ⟨ω, hω⟩
            have := lip ω hω ω₁ hω₁ i
            simp only
            linarith
      · rintro ⟨Z, hZ, f, hf, hXf⟩ p hp
        obtain ⟨hp0, hp1⟩ := hp
        have small : ∀ k : ℕ, ∀ S : Set Ω, MeasurableSet S → 0 < P.real S →
            ∃ D ⊆ S, MeasurableSet D ∧ 0 < P.real D ∧ P.real D ≤ P.real S * (1/2)^k := by
          intro k
          induction k with
          | zero => intro S hS hpos; exact ⟨S, subset_rfl, hS, hpos, by simp⟩
          | succ k ih =>
            intro S hS hpos
            have hPS : 0 < P S := by
              rw [Measure.real] at hpos
              exact (ENNReal.toReal_pos_iff.mp hpos).1
            obtain ⟨T, hTS, hTm, hT0, hTlt⟩ := hP S hS hPS
            have hTr0 : 0 < P.real T := ENNReal.toReal_pos hT0.ne' (measure_ne_top P T)
            have hTr1 : P.real T < P.real S := ENNReal.toReal_strict_mono (measure_ne_top P S) hTlt
            have hdiff : P.real (S \ T) = P.real S - P.real T := measureReal_sdiff hTS hTm
            by_cases hhalf : P.real T ≤ P.real S / 2
            · obtain ⟨D, hDT, hDm, hD0, hDle⟩ := ih T hTm hTr0
              refine ⟨D, hDT.trans hTS, hDm, hD0, ?_⟩
              calc P.real D ≤ P.real T * (1/2)^k := hDle
                _ ≤ P.real S / 2 * (1/2)^k := by gcongr
                _ = _ := by ring
            · obtain ⟨D, hDT, hDm, hD0, hDle⟩ := ih (S \ T) (hS.diff hTm) (by linarith)
              refine ⟨D, hDT.trans Set.diff_subset, hDm, hD0, ?_⟩
              calc P.real D ≤ P.real (S \ T) * (1/2)^k := hDle
                _ ≤ P.real S / 2 * (1/2)^k := by gcongr; linarith
                _ = _ := by ring
        have small' : ∀ S : Set Ω, MeasurableSet S → 0 < P.real S → ∀ ε > 0,
            ∃ D ⊆ S, MeasurableSet D ∧ 0 < P.real D ∧ P.real D < ε := by
          intro S hS hpos ε hε
          obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2:ℝ) < 1)
          obtain ⟨D, hDS, hDm, hD0, hDle⟩ := small k S hS hpos
          refine ⟨D, hDS, hDm, hD0, ?_⟩
          have : P.real S ≤ 1 := measureReal_le_one
          calc P.real D ≤ P.real S * (1/2)^k := hDle
            _ ≤ 1 * (1/2)^k := by gcongr
            _ < ε := by simpa using hk
        have ivl : ∀ S : Set Ω, MeasurableSet S → ∀ t : ℝ, 0 ≤ t → t ≤ P.real S →
            ∃ B ⊆ S, MeasurableSet B ∧ P.real B = t := by
          intro S hS t ht0 htS
          let δ : Set Ω → ℝ := fun B => sSup {x | ∃ C, MeasurableSet C ∧ C ⊆ S \ B ∧
            P.real C ≤ t - P.real B ∧ x = P.real C}
          have hbddδ : ∀ B, BddAbove {x | ∃ C, MeasurableSet C ∧ C ⊆ S \ B ∧
              P.real C ≤ t - P.real B ∧ x = P.real C} := by
            intro B
            refine ⟨1, ?_⟩
            rintro x ⟨C, -, -, -, rfl⟩
            exact measureReal_le_one
          have hstep : ∀ B : Set Ω, ∃ C, MeasurableSet C ∧ C ⊆ S \ B ∧
              P.real C ≤ max 0 (t - P.real B) ∧ δ B / 2 ≤ P.real C := by
            intro B
            by_cases hδ : δ B ≤ 0
            · exact ⟨∅, MeasurableSet.empty, Set.empty_subset _, by simp, by simp; linarith⟩
            · push_neg at hδ
              have hne : {x | ∃ C, MeasurableSet C ∧ C ⊆ S \ B ∧
                  P.real C ≤ t - P.real B ∧ x = P.real C}.Nonempty := by
                by_contra hne
                rw [Set.not_nonempty_iff_eq_empty] at hne
                simp only [δ, hne, Real.sSup_empty] at hδ
                exact lt_irrefl _ hδ
              obtain ⟨x, ⟨C, hCm, hCS, hCt, rfl⟩, hx⟩ :=
                exists_lt_of_lt_csSup hne (by linarith : δ B / 2 < δ B)
              exact ⟨C, hCm, hCS, le_max_of_le_right hCt, hx.le⟩
          choose C hCm hCS hCt hCδ using hstep
          let seq : ℕ → Set Ω := fun k => Nat.rec ∅ (fun _ B => B ∪ C B) k
          have seq_succ : ∀ k, seq (k+1) = seq k ∪ C (seq k) := fun k => rfl
          have seq_zero : seq 0 = ∅ := rfl
          have hinv : ∀ k, MeasurableSet (seq k) ∧ seq k ⊆ S ∧ P.real (seq k) ≤ t := by
            intro k
            induction k with
            | zero => rw [seq_zero]; exact ⟨MeasurableSet.empty, Set.empty_subset _, by simp; exact ht0⟩
            | succ k ih =>
              obtain ⟨h1, h2, h3⟩ := ih
              rw [seq_succ]
              refine ⟨h1.union (hCm _), Set.union_subset h2 ((hCS _).trans Set.diff_subset), ?_⟩
              rw [measureReal_union (Set.disjoint_of_subset_right (hCS _) Set.disjoint_sdiff_right)
                (hCm _)]
              have := hCt (seq k)
              rw [max_eq_right (by linarith)] at this
              linarith
          have hunion : ∀ k, P.real (seq (k+1)) = P.real (seq k) + P.real (C (seq k)) := by
            intro k
            rw [seq_succ, measureReal_union (Set.disjoint_of_subset_right (hCS _)
              Set.disjoint_sdiff_right) (hCm _)]
          have hmono : Monotone seq := monotone_nat_of_le_succ (fun k => by
            rw [seq_succ]; exact Set.subset_union_left)
          set Binf := ⋃ k, seq k with hBinf
          have hBm : MeasurableSet Binf := MeasurableSet.iUnion (fun k => (hinv k).1)
          have hBS : Binf ⊆ S := Set.iUnion_subset (fun k => (hinv k).2.1)
          have hBt : P.real Binf ≤ t := by
            apply ENNReal.toReal_le_of_le_ofReal ht0
            rw [hBinf, hmono.measure_iUnion]
            apply iSup_le
            intro k
            exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) ht0).mpr (hinv k).2.2
          refine ⟨Binf, hBS, hBm, ?_⟩
          by_contra hne
          have hlt : P.real Binf < t := lt_of_le_of_ne hBt hne
          have hSB : 0 < P.real (S \ Binf) := by
            rw [measureReal_sdiff hBS hBm]; linarith
          obtain ⟨D, hDS, hDm, hD0, hDlt⟩ := small' (S \ Binf) (hS.diff hBm) hSB (t - P.real Binf)
            (by linarith)
          have hlow : ∀ k, P.real D / 2 ≤ P.real (C (seq k)) := by
            intro k
            have hsub : seq k ⊆ Binf := Set.subset_iUnion seq k
            have h1 : P.real D ≤ δ (seq k) := by
              apply le_csSup (hbddδ _)
              refine ⟨D, hDm, ?_, ?_, rfl⟩
              · intro ω hω
                exact ⟨(hDS hω).1, fun h => (hDS hω).2 (hsub h)⟩
              · have := measureReal_mono (μ := P) hsub
                linarith
            have := hCδ (seq k)
            linarith
          have hgrow : ∀ k : ℕ, (k:ℝ) * (P.real D / 2) ≤ P.real (seq k) := by
            intro k
            induction k with
            | zero => simp
            | succ k ih =>
              rw [hunion]
              have := hlow k
              push_cast
              linarith
          obtain ⟨k, hk⟩ := exists_nat_gt (t / (P.real D / 2))
          have h1 := hgrow k
          have h2 := (hinv k).2.2
          have hc : 0 < P.real D / 2 := by linarith
          rw [div_lt_iff₀ hc] at hk
          linarith
        have hGm : ∀ x : ℝ, MeasurableSet {ω | x ≤ Z ω} := fun x => measurableSet_le measurable_const hZ
        let T : Set ℝ := {x | 1 - p ≤ P.real {ω | x ≤ Z ω}}
        have hpos1 : ENNReal.ofReal (1 - p) < 1 := by
          rw [ENNReal.ofReal_lt_one]; linarith
        have hpos0 : (0 : ENNReal) < ENNReal.ofReal (1 - p) := by
          rw [ENNReal.ofReal_pos]; linarith
        have hTne : T.Nonempty := by
          have hm : Monotone (fun k : ℕ => {ω | -(k:ℝ) ≤ Z ω}) := by
            intro a b hab ω hω
            simp only [Set.mem_setOf_eq] at hω ⊢
            have : (a:ℝ) ≤ b := by exact_mod_cast hab
            linarith
          have hU : (⋃ k : ℕ, {ω | -(k:ℝ) ≤ Z ω}) = Set.univ := by
            apply Set.eq_univ_of_forall
            intro ω
            obtain ⟨k, hk⟩ := exists_nat_ge (-Z ω)
            exact Set.mem_iUnion.mpr ⟨k, by simp only [Set.mem_setOf_eq]; linarith⟩
          have ht := tendsto_measure_iUnion_atTop (μ := P) hm
          rw [hU, measure_univ] at ht
          obtain ⟨k, hk⟩ := (ht.eventually (lt_mem_nhds hpos1)).exists
          refine ⟨-(k:ℝ), ?_⟩
          show 1 - p ≤ (P {ω | -(k:ℝ) ≤ Z ω}).toReal
          exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hk.le
        have hTbdd : BddAbove T := by
          have ha : Antitone (fun k : ℕ => {ω | (k:ℝ) ≤ Z ω}) := by
            intro a b hab ω hω
            simp only [Set.mem_setOf_eq] at hω ⊢
            have : (a:ℝ) ≤ b := by exact_mod_cast hab
            linarith
          have hI : (⋂ k : ℕ, {ω | (k:ℝ) ≤ Z ω}) = ∅ := by
            apply Set.eq_empty_of_forall_notMem
            intro ω hω
            obtain ⟨k, hk⟩ := exists_nat_gt (Z ω)
            have := Set.mem_iInter.mp hω k
            simp only [Set.mem_setOf_eq] at this
            linarith
          have ht := tendsto_measure_iInter_atTop (μ := P) (fun k => (hGm _).nullMeasurableSet) ha
            ⟨0, measure_ne_top _ _⟩
          rw [hI, measure_empty] at ht
          obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hpos0)).exists
          refine ⟨(k:ℝ), ?_⟩
          intro x hx
          by_contra hxk
          push_neg at hxk
          have h1 : P.real {ω | x ≤ Z ω} ≤ P.real {ω | (k:ℝ) ≤ Z ω} :=
            measureReal_mono (fun ω hω => by simp only [Set.mem_setOf_eq] at hω ⊢; linarith)
          have h2 : P.real {ω | (k:ℝ) ≤ Z ω} < 1 - p := ENNReal.toReal_lt_of_lt_ofReal hk
          have h3 : 1 - p ≤ P.real {ω | x ≤ Z ω} := hx
          linarith
        set q := sSup T with hqdef
        have hq1 : 1 - p ≤ P.real {ω | q ≤ Z ω} := by
          have ha : Antitone (fun k : ℕ => {ω | q - 1 / ((k:ℝ) + 1) ≤ Z ω}) := by
            intro a b hab ω hω
            simp only [Set.mem_setOf_eq] at hω ⊢
            have : 1 / ((b:ℝ) + 1) ≤ 1 / ((a:ℝ) + 1) := by
              apply one_div_le_one_div_of_le (by positivity)
              have : (a:ℝ) ≤ b := by exact_mod_cast hab
              linarith
            linarith
          have hI : (⋂ k : ℕ, {ω | q - 1 / ((k:ℝ) + 1) ≤ Z ω}) = {ω | q ≤ Z ω} := by
            ext ω
            simp only [Set.mem_iInter, Set.mem_setOf_eq]
            constructor
            · intro h
              by_contra hlt
              push_neg at hlt
              obtain ⟨k, hk⟩ := exists_nat_one_div_lt (by linarith : 0 < q - Z ω)
              have := h k
              linarith
            · intro h k
              have : 0 < 1 / ((k:ℝ) + 1) := by positivity
              linarith
          have ht := tendsto_measure_iInter_atTop (μ := P) (fun k => (hGm _).nullMeasurableSet) ha
            ⟨0, measure_ne_top _ _⟩
          rw [hI] at ht
          have hle : ∀ k : ℕ, ENNReal.ofReal (1 - p) ≤ P {ω | q - 1 / ((k:ℝ) + 1) ≤ Z ω} := by
            intro k
            have hlt : q - 1 / ((k:ℝ) + 1) < q := by
              have : 0 < 1 / ((k:ℝ) + 1) := by positivity
              linarith
            obtain ⟨x, hxT, hx⟩ := exists_lt_of_lt_csSup hTne hlt
            rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
            have h1 : P.real {ω | x ≤ Z ω} ≤ P.real {ω | q - 1 / ((k:ℝ) + 1) ≤ Z ω} :=
              measureReal_mono (fun ω hω => by simp only [Set.mem_setOf_eq] at hω ⊢; linarith)
            have h3 : 1 - p ≤ P.real {ω | x ≤ Z ω} := hxT
            exact h3.trans h1
          have := ge_of_tendsto' ht hle
          exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp this
        have hq2 : P.real {ω | q < Z ω} ≤ 1 - p := by
          have hm : Monotone (fun k : ℕ => {ω | q + 1 / ((k:ℝ) + 1) ≤ Z ω}) := by
            intro a b hab ω hω
            simp only [Set.mem_setOf_eq] at hω ⊢
            have : 1 / ((b:ℝ) + 1) ≤ 1 / ((a:ℝ) + 1) := by
              apply one_div_le_one_div_of_le (by positivity)
              have : (a:ℝ) ≤ b := by exact_mod_cast hab
              linarith
            linarith
          have hU : (⋃ k : ℕ, {ω | q + 1 / ((k:ℝ) + 1) ≤ Z ω}) = {ω | q < Z ω} := by
            ext ω
            simp only [Set.mem_iUnion, Set.mem_setOf_eq]
            constructor
            · rintro ⟨k, hk⟩
              have : 0 < 1 / ((k:ℝ) + 1) := by positivity
              linarith
            · intro h
              obtain ⟨k, hk⟩ := exists_nat_one_div_lt (by linarith : 0 < Z ω - q)
              exact ⟨k, by linarith⟩
          have ht := tendsto_measure_iUnion_atTop (μ := P) hm
          rw [hU] at ht
          have hle : ∀ k : ℕ, P {ω | q + 1 / ((k:ℝ) + 1) ≤ Z ω} ≤ ENNReal.ofReal (1 - p) := by
            intro k
            rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by linarith)]
            by_contra hc
            push_neg at hc
            have hmem : q + 1 / ((k:ℝ) + 1) ∈ T := hc.le
            have := le_csSup hTbdd hmem
            have : 0 < 1 / ((k:ℝ) + 1) := by positivity
            linarith
          have := le_of_tendsto' ht hle
          exact ENNReal.toReal_le_of_le_ofReal (by linarith) this
        have hgtm : MeasurableSet {ω | q < Z ω} := measurableSet_lt measurable_const hZ
        have heqm : MeasurableSet {ω | Z ω = q} := measurableSet_eq_fun hZ measurable_const
        have hsplit : P.real {ω | q ≤ Z ω} = P.real {ω | q < Z ω} + P.real {ω | Z ω = q} := by
          have : {ω | q ≤ Z ω} = {ω | q < Z ω} ∪ {ω | Z ω = q} := by
            ext ω; simp only [Set.mem_union, Set.mem_setOf_eq]
            constructor
            · intro h; rcases h.lt_or_eq with h | h
              · exact Or.inl h
              · exact Or.inr h.symm
            · rintro (h | h)
              · exact h.le
              · exact h.symm.le
          rw [this, measureReal_union _ heqm]
          rw [Set.disjoint_left]
          intro ω h1 h2
          simp only [Set.mem_setOf_eq] at h1 h2
          linarith
        obtain ⟨B, hBS, hBm, hPB⟩ := ivl {ω | Z ω = q} heqm (1 - p - P.real {ω | q < Z ω})
          (by linarith) (by linarith)
        set A := {ω | q < Z ω} ∪ B with hAdef
        have hAm : MeasurableSet A := hgtm.union hBm
        have hPA : P.real A = 1 - p := by
          rw [hAdef, measureReal_union _ hBm, hPB]
          · ring
          · rw [Set.disjoint_left]
            intro ω h1 h2
            have := hBS h2
            simp only [Set.mem_setOf_eq] at h1 this
            linarith
        have hA1 : ∀ ω ∈ A, q ≤ Z ω := by
          rintro ω (h | h)
          · exact le_of_lt h
          · exact (hBS h).symm.le
        have hA2 : ∀ ω ∉ A, Z ω ≤ q := by
          intro ω h
          by_contra hc
          push_neg at hc
          exact h (Or.inl hc)
        refine ⟨A, fun i => ⟨⟨hAm, by rw [hPA]; linarith, by rw [hPA]; linarith, ?_⟩, hPA⟩⟩
        have e1 := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := P)).ae (hXf i)
        have e2 := (Measure.quasiMeasurePreserving_snd (μ := P) (ν := P)).ae (hXf i)
        filter_upwards [e1, e2] with z hz1 hz2 hzA hzA'
        rw [hz1, hz2]
        exact hf i ((hA2 _ hzA').trans (hA1 _ hzA))
