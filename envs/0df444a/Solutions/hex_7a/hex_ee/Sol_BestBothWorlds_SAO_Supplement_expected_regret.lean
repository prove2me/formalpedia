-- Prove2me | solution 1 for BestBothWorlds.SAO.Supplement.expected_regret
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:20:42.270364+00:00
-- url     : https://prove2.me/submissions/1dd16677-74db-4136-bce7-be873ae4406c

import Mathlib
import Definitions.hex_d2.hex_2e.Def_BestBothWorlds_SAO_Interaction
import Definitions.hex_d7.hex_73.Def_BestBothWorlds_SAO_Algorithm

open MeasureTheory

open BestBothWorlds
open BestBothWorlds.SAO

/-- Theorem 1.1 (p. 3), also the expectation display of Theorem 4.1 (p. 12).
The two constants are absolute: they precede the horizon, arm count, and instances.
SAO is run with exactly the expectation theorem's parameter `β = n^4`.
For equal arm means the pseudo-regret is zero; the gap-dependent assertion is made
when the source's minimum over positive gaps is defined. -/
theorem solution :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    ∀ K n : ℕ, 2 ≤ K → K ≤ n →
      (∀ adv : Adversary K, adv.IsBounded →
        (∑ I : Fin n → Fin K,
          pathProb (sao K n ((n : ℝ) ^ 4)) adv I * regret adv I) ≤
          A * Real.sqrt ((n : ℝ) * K) * Real.log (n : ℝ) ^ (3 / 2 : ℝ) *
            Real.log (K : ℝ)) ∧
      (∀ (ν : Fin K → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)],
        (∀ i, ν i (Set.Icc 0 1)ᶜ = 0) →
        let E : ℝ := ∫ ω,
          (∑ I : Fin n → Fin K,
            pathProb (sao K n ((n : ℝ) ^ 4)) (tableAdv ω) I *
              pseudoRegret (mean ν) I) ∂(rewardTableMeasure n ν)
        ((∃ i, 0 < gap (mean ν) i) →
          E ≤ B * (K : ℝ) / minGap (mean ν) * Real.log (n : ℝ) ^ 2 *
            Real.log (K : ℝ)) ∧
        ((∀ i, gap (mean ν) i = 0) → E = 0)) := by
          have sao_step : ∀ (K : ℕ) (β : ℝ) (s : SAOState K) (a : Fin K) (g : ℝ) (hs : s.tau0 = none) (hne : s.active.Nonempty) (s' : SAOState K) (hs' : s' = saoStep K β s (a, g)),
              s'.t = s.t + 1 ∧
              (∀ i, s'.Gtil i = s.Gtil i + (if a = i then g / s.p i else 0)) ∧
              (∀ i, s'.Ghat i = s.Ghat i + (if a = i then g else 0)) ∧
              (∀ i, s'.T i = s.T i + (if a = i then 1 else 0)) ∧
              s'.active ⊆ s.active ∧ s'.active.Nonempty ∧
              (∀ i, (i ∉ s.active ∨ i ∈ s'.active) → s'.tau i = s.tau i ∧ s'.q i = s.q i) ∧
              (∀ i ∈ s.active, i ∉ s'.active → s'.tau i = s.t + 1 ∧ s'.q i = s.p i ∧
                ∃ j ∈ s.active, 6 * width K β ((s.t + 1 : ℕ) : ℝ) <
                  s'.Gtil j / ((s.t + 1 : ℕ) : ℝ) - s'.Gtil i / ((s.t + 1 : ℕ) : ℝ)) ∧
              (∀ i ∈ s'.active, ∀ j ∈ s'.active,
                s'.Gtil j / ((s.t + 1 : ℕ) : ℝ) - s'.Gtil i / ((s.t + 1 : ℕ) : ℝ) ≤
                  6 * width K β ((s.t + 1 : ℕ) : ℝ)) ∧
              (∀ i ∈ s'.active, s'.p i =
                (1 - ∑ j ∈ Finset.univ \ s'.active, s'.q j * s'.tau j / (((s.t + 1 : ℕ) : ℝ) + 1)) /
                  s'.active.card) ∧
              (∀ i, i ∉ s'.active → s'.p i = s'.q i * s'.tau i / (((s.t + 1 : ℕ) : ℝ) + 1)) ∧
              (s'.tau0 = none ∨ s'.tau0 = some (s.t + 1)) ∧
              (s'.tau0 = none ↔ ∀ i,
                (1 ≤ s'.T i →
                  |s'.Gtil i / ((s.t + 1 : ℕ) : ℝ) - s'.Ghat i / s'.T i| ≤
                    Real.sqrt (2 * Real.log β / s'.T i) +
                    Real.sqrt (4 * (K * (min (s'.tau i) (s.t + 1) : ℕ) / ((s.t + 1 : ℕ) : ℝ) ^ 2 +
                      (((s.t + 1 : ℕ) : ℝ) - (min (s'.tau i) (s.t + 1) : ℕ)) /
                        (s'.q i * s'.tau i * ((s.t + 1 : ℕ) : ℝ))) * Real.log β +
                      5 * (K * Real.log β / (min (s'.tau i) (s.t + 1) : ℕ)) ^ 2)) ∧
                (i ∉ s'.active →
                  (2 ≤ s'.tau i → ∀ j ∈ s'.active,
                    s'.Gtil j / ((s.t + 1 : ℕ) : ℝ) - s'.Gtil i / ((s.t + 1 : ℕ) : ℝ) ≤
                      10 * width K β ((s'.tau i : ℝ) - 1)) ∧
                  (∃ j ∈ s'.active, 2 * width K β (s'.tau i) <
                    s'.Gtil j / ((s.t + 1 : ℕ) : ℝ) - s'.Gtil i / ((s.t + 1 : ℕ) : ℝ)))) := by
            have sao_step_max (K : ℕ) (A : Finset (Fin K)) (f : Fin K → ℝ) (M : ℝ)
                (h1 : ∃ j ∈ A, f j = M) (h2 : ∀ j ∈ A, f j ≤ M) : maxOver A f = M := by
              obtain ⟨j, hj, hM⟩ := h1
              have hA : A.Nonempty := ⟨j, hj⟩
              have h : maxOver A f = A.sup' hA f := dif_pos hA
              rw [h]
              exact le_antisymm (Finset.sup'_le hA f h2) (hM ▸ Finset.le_sup' f hj)
            have sao_step_fold (σ ι V : Type) (f : σ → ι → σ) (v : σ → ι → V) (D C : ι → V → Prop) (z : ι → V) (b I : σ → Prop) (hz : ∀ i, ¬ D i (z i)) (hf : ∀ s i, I s → I (f s i) ∧ (∀ j, (D j (v s j) → j ≠ i) → v (f s i) j = v s j) ∧
                  (D i (v s i) → v (f s i) i = z i) ∧ (b (f s i) ↔ b s ∨ C i (v (f s i) i))) (l : List ι) (s : σ) (hs : I s) :
                I (l.foldl f s) ∧ (∀ j, ¬ D j (v s j) → v (l.foldl f s) j = v s j) ∧
                (∀ j ∈ l, D j (v s j) → v (l.foldl f s) j = z j) ∧
                (b (l.foldl f s) ↔ b s ∨ ∃ i ∈ l, C i (v (l.foldl f s) i)) := by
              clear sao_step_max
              induction l generalizing s with
              | nil =>
                exact ⟨hs, fun j _ => rfl, fun j hj => absurd hj List.not_mem_nil, Or.inl,
                  fun h => h.elim id (fun ⟨i, hi, _⟩ => absurd hi List.not_mem_nil)⟩
              | cons a l ih =>
                obtain ⟨g1, g2, g3, g4⟩ := hf s a hs
                obtain ⟨k1, k2, k3, k4⟩ := ih (f s a) g1
                rw [List.foldl_cons]
                have ha : ¬ D a (v (f s a) a) := by
                  by_cases h : D a (v s a)
                  · rw [g3 h]
                    exact hz a
                  · rw [g2 a (fun h' => absurd h' h)]
                    exact h
                refine ⟨k1, ?_, ?_, ?_⟩
                · intro j hj
                  have e := g2 j (fun h' => absurd h' hj)
                  exact (k2 j (fun h => hj (e ▸ h))).trans e
                · intro j hj hD
                  by_cases hja : j = a
                  · subst hja
                    exact (k2 j ha).trans (g3 hD)
                  · exact k3 j (List.mem_of_ne_of_mem hja hj) ((g2 j (fun _ => hja)).symm ▸ hD)
                · rw [k4, g4, ← k2 a ha, List.exists_mem_cons_iff, or_assoc]
            have sao_step_arm (K t : ℕ) (w M : ℝ) (hw : 0 ≤ w) (Ht : Fin K → ℝ) (A A' : Finset (Fin K)) (tau tau' : Fin K → ℕ) (q q' : Fin K → ℝ) (i : Fin K) (x : ℝ) (d : Prop) (inst : Decidable d) (hd : d = (i ∈ A ∧ maxOver A Ht - Ht i > w)) (h1 : A' = if d then A.erase i else A) (h2 : tau' = if d then Function.update tau i t else tau) (h3 : q' = if d then Function.update q i x else q) (hI : (∃ j ∈ A, Ht j = M) ∧ ∀ j ∈ A, Ht j ≤ M) :
                ((∃ j ∈ A', Ht j = M) ∧ ∀ j ∈ A', Ht j ≤ M) ∧
                (∀ j, (j ∈ A ∧ w < M - Ht j → j ≠ i) → (j ∈ A', tau' j, q' j) = (j ∈ A, tau j, q j)) ∧
                (i ∈ A ∧ w < M - Ht i → (i ∈ A', tau' i, q' i) = (False, t, x)) := by
              clear sao_step_fold
              rw [sao_step_max K A Ht M hI.1 hI.2] at hd
              by_cases h : d
              · rw [if_pos h] at h1 h2 h3
                subst h1 h2 h3
                replace hd := hd ▸ h
                obtain ⟨⟨k, hk, hkM⟩, hle⟩ := hI
                have hki : k ≠ i := by
                  rintro rfl
                  exact absurd (hw.trans_lt hd.2) (by rw [hkM, sub_self]; exact lt_irrefl 0)
                refine ⟨⟨⟨k, Finset.mem_erase.mpr ⟨hki, hk⟩, hkM⟩,
                  fun j hj => hle j (Finset.mem_of_mem_erase hj)⟩, ?_, ?_⟩
                · intro j hj
                  have hji : j ≠ i := fun h => hj (h ▸ hd) h
                  rw [Function.update_of_ne hji, Function.update_of_ne hji, Finset.mem_erase,
                    eq_true hji, true_and]
                · intro _
                  rw [Function.update_self, Function.update_self, eq_false (Finset.notMem_erase i A)]
              · rw [if_neg h] at h1 h2 h3
                subst h1 h2 h3
                exact ⟨hI, fun _ _ => rfl, fun h' => absurd h' (hd ▸ h)⟩
            have sao_step_or (b : Bool) (P : Prop) (h : Decidable P) :
                (b || @decide P h) = true ↔ b = true ∨ P := by
              clear sao_step_max sao_step_fold sao_step_arm
              rw [Bool.or_eq_true, decide_eq_true_iff]
            have sao_step_main (K t : ℕ) (β : ℝ) (p Ht Hh : Fin K → ℝ) (T : Fin K → ℕ)
                (A A' : Finset (Fin K)) (tau tau' : Fin K → ℕ) (q q' : Fin K → ℝ) (o : Option ℕ)
                (hA : A.Nonempty) (r : Finset (Fin K) × (Fin K → ℕ) × (Fin K → ℝ) × Bool)
                (hr : (List.finRange K).foldl (armStep K β t p Ht Hh T) (A, tau, q, false) = r)
                (eA : A' = r.1) (eτ : tau' = r.2.1) (eq : q' = r.2.2.1)
                (eo : o = if r.2.2.2 = true then some t else none) (w : ℝ) (hw' : w = 6 * width K β t)
                (X Y : ℕ → ℝ) (hX : X = fun τ : ℕ => 10 * width K β ((τ : ℝ) - 1))
                (hY : Y = fun τ : ℕ => 2 * width K β τ) (R : Fin K → ℕ → ℝ → ℝ)
                (hR : R = fun i τ q => Real.sqrt (2 * Real.log β / T i) +
                  Real.sqrt (4 * (K * (min τ t : ℕ) / (t : ℝ) ^ 2 + ((t : ℝ) - (min τ t : ℕ)) / (q * τ * t)) *
                    Real.log β + 5 * (K * Real.log β / (min τ t : ℕ)) ^ 2)) :
                A' ⊆ A ∧ A'.Nonempty ∧
                (∀ i, (i ∉ A ∨ i ∈ A') → tau' i = tau i ∧ q' i = q i) ∧
                (∀ i ∈ A, i ∉ A' → tau' i = t ∧ q' i = p i ∧ ∃ j ∈ A, w < Ht j - Ht i) ∧
                (∀ i ∈ A', ∀ j ∈ A', Ht j - Ht i ≤ w) ∧
                (o = none ∨ o = some t) ∧
                (o = none ↔ ∀ i, (1 ≤ T i → |Ht i - Hh i| ≤ R i (tau' i) (q' i)) ∧
                  (i ∉ A' → (2 ≤ tau' i → ∀ j ∈ A', Ht j - Ht i ≤ X (tau' i)) ∧
                    ∃ j ∈ A', Y (tau' i) < Ht j - Ht i)) := by
              obtain ⟨B, tau1, q1, b⟩ := r
              subst eA eτ eq
              have hw : 0 ≤ w := hw' ▸ mul_nonneg (Nat.ofNat_nonneg 6) (Real.sqrt_nonneg _)
              subst hw'
              obtain ⟨j0, hj0, hM0⟩ := Finset.exists_mem_eq_sup' hA Ht
              have hle0 : ∀ j ∈ A, Ht j ≤ Ht j0 := fun j hj => hM0 ▸ Finset.le_sup' Ht hj
              clear hM0
              generalize hM : Ht j0 = M at hle0
              have k := sao_step_fold _ (Fin K) (Prop × ℕ × ℝ) (armStep K β t p Ht Hh T)
                (fun s j => (j ∈ s.1, s.2.1 j, s.2.2.1 j)) (fun j x => x.1 ∧ 6 * width K β t < M - Ht j)
                (fun i x => (1 ≤ T i ∧ |Ht i - Hh i| > R i x.2.1 x.2.2) ∨
                  (¬ x.1 ∧ 2 ≤ x.2.1 ∧ M - Ht i > X x.2.1) ∨ (¬ x.1 ∧ M - Ht i ≤ Y x.2.1))
                (fun i => (False, t, p i)) (fun s => s.2.2.2 = true)
                (fun s => (∃ j ∈ s.1, Ht j = M) ∧ ∀ j ∈ s.1, Ht j ≤ M) (fun i h => h.1)
                (fun s i hI => by
                  generalize hS : armStep K β t p Ht Hh T s i = S
                  unfold armStep at hS
                  extract_lets B deact A1 tau1 q1 tstar test13 test14 test15 at hS
                  subst hS
                  have y := sao_step_arm K t _ M hw Ht s.1 A1 s.2.1 tau1 s.2.2.1 q1 i (p i)
                    deact _ rfl rfl rfl rfl hI
                  refine ⟨y.1, y.2.1, y.2.2, ?_⟩
                  subst hX hY hR
                  rw [← sao_step_max K _ Ht M y.1.1 y.1.2]
                  exact sao_step_or _ _ _)
                (List.finRange K) (A, tau, q, false) ⟨⟨j0, hj0, hM⟩, hle0⟩
              rw [hr] at k
              clear hr hR hX hY hle0
              obtain ⟨⟨⟨j1, hj1, hM1⟩, hle1⟩, k2, k3, k4⟩ := k
              have hin : ∀ i ∈ A', i ∈ A ∧ M - Ht i ≤ 6 * width K β t := by
                intro i hi
                by_cases hD : i ∈ A ∧ 6 * width K β t < M - Ht i
                · exact (Eq.mp (Prod.mk.inj (k3 i (List.mem_finRange i) hD)).1 hi).elim
                · have h : i ∈ A := Eq.mp (Prod.mk.inj (k2 i hD)).1 hi
                  exact ⟨h, not_lt.mp (fun h' => hD ⟨h, h'⟩)⟩
              refine ⟨fun i hi => (hin i hi).1, ⟨j1, hj1⟩, ?_, ?_, ?_, ?_, ?_⟩
              · intro i hi
                exact Prod.mk.inj (Prod.mk.inj (k2 i (fun hD => hi.elim (fun h => h hD.1)
                  (fun h => absurd hD.2 (not_lt.mpr (hin i h).2))))).2
              · intro i hi hi'
                have hD : i ∈ A ∧ 6 * width K β t < M - Ht i := by
                  by_contra hD
                  exact hi' (Eq.mpr (Prod.mk.inj (k2 i hD)).1 hi)
                have e := Prod.mk.inj (Prod.mk.inj (k3 i (List.mem_finRange i) hD)).2
                exact ⟨e.1, e.2, j0, hj0, hM.symm ▸ hD.2⟩
              · intro i hi j hj
                exact (sub_le_sub_right (hle1 j hj) _).trans (hin i hi).2
              · rw [eo]
                cases b
                · exact Or.inl rfl
                · exact Or.inr rfl
              · have hb : o = none ↔ ¬ (b = true) := by
                  rw [eo]
                  cases b
                  · exact ⟨fun _ h => Bool.false_ne_true h, fun _ => rfl⟩
                  · exact ⟨fun h => absurd h (Option.some_ne_none t), fun h => absurd rfl h⟩
                refine hb.trans ⟨?_, ?_⟩
                · intro hnb i
                  have hC := fun h => hnb (k4.mpr (Or.inr ⟨i, List.mem_finRange i, h⟩))
                  refine ⟨fun hT => not_lt.mp (fun h => hC (Or.inl ⟨hT, h⟩)), fun hi => ⟨?_, j1, hj1, ?_⟩⟩
                  · intro h2 j hj
                    exact (sub_le_sub_right (hle1 j hj) _).trans
                      (not_lt.mp (fun h => hC (Or.inr (Or.inl ⟨hi, h2, h⟩))))
                  · rw [hM1]
                    exact not_le.mp (fun h => hC (Or.inr (Or.inr ⟨hi, h⟩)))
                · intro hall hbt
                  rcases k4.mp hbt with h | ⟨i, _, ⟨hT, h⟩ | ⟨hi, h2, h⟩ | ⟨hi, h⟩⟩
                  · exact Bool.false_ne_true h
                  · exact absurd h (not_lt.mpr ((hall i).1 hT))
                  · exact absurd h (not_lt.mpr (hM1 ▸ ((hall i).2 hi).1 h2 j1 hj1))
                  · obtain ⟨j, hj, h3⟩ := ((hall i).2 hi).2
                    exact absurd (h3.trans_le ((sub_le_sub_right (hle1 j hj) _).trans h)) (lt_irrefl _)
            intro K β s a g hs hne s' hs'
            clear sao_step_max sao_step_fold sao_step_arm sao_step_or
            unfold saoStep at hs'
            rw [hs] at hs'
            have m := sao_step_main K _ β _ _ _ _ _ _ _ _ _ _ _ hne _ rfl (congrArg SAOState.active hs')
              (congrArg SAOState.tau hs') (congrArg SAOState.q hs') (congrArg SAOState.tau0 hs')
              _ rfl _ _ rfl rfl _ rfl
            subst hs'
            refine ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, m.1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2.1,
              fun i hi => ?_, fun i hi => ?_, m.2.2.2.2.2⟩
            · exact if_pos hi
            · exact if_neg hi
          have sao_inv : ∀ (K n : ℕ) (hK : 2 ≤ K) (β : ℝ) (h : History K) (s : SAOState K) (hs : s = saoState K n β h),
              s.active.Nonempty ∧ s.t ≤ h.length ∧ (s.tau0 = none → s.t = h.length) ∧
              (∀ τ, s.tau0 = some τ → τ = s.t ∧ 1 ≤ τ) ∧
              (∀ i ∈ s.active, s.tau i = n ∧ 1 / (K : ℝ) ≤ s.p i ∧ s.p i ≤ 1 / (s.active.card : ℝ)) ∧
              (∀ i, i ∉ s.active → 1 ≤ s.tau i ∧ s.tau i ≤ s.t ∧ 1 / (K : ℝ) ≤ s.q i ∧ s.q i ≤ 1 ∧
                s.p i = s.q i * s.tau i / ((s.t : ℝ) + 1)) ∧
              (∑ i, s.p i = 1) ∧ (∀ i, 0 < s.p i) ∧
              (∑ i ∈ Finset.univ \ s.active, s.q i ≤ 1 + Real.log K) := by
            have sao_inv_a (K : ℕ) (A : Finset (Fin K)) (p : Fin K → ℝ) (P : ℝ) (hc : (0 : ℝ) < A.card) (hP : ∀ i ∈ A, p i = P) (h0 : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) :
                P ≤ 1 / (A.card : ℝ) := by
              clear sao_step
              rw [le_div_iff₀' hc, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_congr rfl hP, ← h1]
              exact Finset.sum_le_univ_sum_of_nonneg (fun i => (h0 i).le)
            have sao_inv_b (c d P S L : ℝ) (hd : 0 < d) (hle : d ≤ c) (hP : P ≤ 1 / c) (h : S + Real.log c ≤ L) :
                (c - d) * P + S + Real.log d ≤ L := by
              clear sao_step sao_inv_a
              have hc := hd.trans_le hle
              have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hc hd)
              rw [inv_div, Real.log_div hc.ne' hd.ne', ← div_self hc.ne', ← sub_div, ← mul_one_div] at h1
              have h2 := le_sub_iff_add_le.mp ((mul_le_mul_of_nonneg_left hP (sub_nonneg.mpr hle)).trans h1)
              rw [add_right_comm]
              exact (add_le_add h2 le_rfl).trans ((add_comm _ _).trans_le h)
            have sao_inv_c (K : ℕ) (A : Finset (Fin K)) (p f : Fin K → ℝ) (hc : (A.card : ℝ) ≠ 0) (h1 : ∀ i ∈ A, p i = (1 - ∑ j ∈ Finset.univ \ A, f j) / A.card) (h2 : ∀ i, i ∉ A → p i = f i) :
                ∑ i, p i = 1 := by
              clear sao_step sao_inv_a sao_inv_b
              rw [← Finset.sum_sdiff (Finset.subset_univ A), Finset.sum_congr rfl h1, Finset.sum_const,
                nsmul_eq_mul, mul_div_cancel₀ _ hc,
                Finset.sum_congr rfl (fun j hj => h2 j (Finset.mem_sdiff.mp hj).2), add_sub_cancel]
            have sao_inv_d (K : ℕ) (A : Finset (Fin K)) (hne : A.Nonempty) (p p' : Fin K → ℝ) (P P' : ℝ) (hA : ∀ i ∈ A, p i = P) (hA' : ∀ i ∈ A, p' i = P') (hoff : ∀ i, i ∉ A → p' i ≤ p i) (hs : ∑ i, p' i = ∑ i, p i) :
                P ≤ P' := by
              clear sao_step sao_inv_a sao_inv_b sao_inv_c
              refine le_of_not_gt fun hlt => ?_
              obtain ⟨i, hi⟩ := hne
              have hin : ∀ j ∈ A, p' j < p j := fun j hj => ((hA' j hj).trans_lt hlt).trans_eq (hA j hj).symm
              refine (Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, hin i hi⟩).ne hs
              by_cases hj : j ∈ A
              · exact (hin j hj).le
              · exact hoff j hj
            have sao_inv_e (K : ℕ) (A B : Finset (Fin K)) (hsub : B ⊆ A) (q q' : Fin K → ℝ) (P L : ℝ) (hB : (0 : ℝ) < B.card) (hP : P ≤ 1 / (A.card : ℝ)) (h : ∑ j ∈ Finset.univ \ A, q j + Real.log A.card ≤ L) (hq : ∀ j, j ∉ A → q' j = q j) (hD : ∀ j ∈ A, j ∉ B → q' j = P) :
                ∑ j ∈ Finset.univ \ B, q' j + Real.log B.card ≤ L := by
              clear sao_step sao_inv_a sao_inv_c sao_inv_d
              rw [← Finset.sum_sdiff (Finset.sdiff_subset_sdiff (Finset.subset_univ _) hsub),
                sdiff_sdiff_sdiff_cancel_left (Finset.subset_univ A),
                Finset.sum_congr rfl (fun j hj => hq j (Finset.mem_sdiff.mp hj).2),
                Finset.sum_congr rfl (fun j hj => hD j (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hj).2),
                Finset.sum_const, nsmul_eq_mul, Finset.cast_card_sdiff hsub]
              exact sao_inv_b _ _ P _ L hB (Nat.cast_le.mpr (Finset.card_le_card hsub)) hP h
            have sao_inv_f (q : ℝ) (n : ℕ) (hq : 0 < q) (T : ℕ) (hT : 0 < T) :
                0 < q * T / ((n : ℝ) + 1) ∧ q * T / (((n + 1 : ℕ) : ℝ) + 1) ≤ q * T / ((n : ℝ) + 1) := by
              clear sao_step sao_inv_a sao_inv_b sao_inv_c sao_inv_d sao_inv_e
              have hm := mul_pos hq (Nat.cast_pos.mpr hT)
              have hx : (0 : ℝ) < n.succ := Nat.cast_pos.mpr n.succ_pos
              rw [← Nat.cast_succ n, ← Nat.cast_succ]
              exact ⟨div_pos hm hx, div_le_div_of_nonneg_left hm.le hx (Nat.cast_le.mpr n.succ.le_succ)⟩
            have sao_inv_g (K : ℕ) (A : Finset (Fin K)) (hA : A = Finset.univ) (q : Fin K → ℝ) :
                ∑ j ∈ Finset.univ \ A, q j + Real.log A.card ≤ Real.log K := by
              clear sao_step sao_inv_a sao_inv_b sao_inv_c sao_inv_d sao_inv_e sao_inv_f
              rw [hA, Finset.sdiff_self, Finset.sum_empty, Finset.card_univ, Fintype.card_fin, zero_add]
            have sao_inv_h (S L : ℝ) (c : ℕ) (h : S + Real.log c ≤ L) :
                S ≤ 1 + L := by
              clear sao_step sao_inv_a sao_inv_b sao_inv_c sao_inv_d sao_inv_e sao_inv_f sao_inv_g
              exact le_add_of_nonneg_of_le zero_le_one
                (le_of_add_le_of_nonneg_left h (Real.log_natCast_nonneg c))
            intro K n hK β h s hs
            clear sao_inv_b
            refine And.right (a := (∃ P, 1 / (K : ℝ) ≤ P ∧ ∀ i ∈ s.active, s.p i = P) ∧
              ∑ i ∈ Finset.univ \ s.active, s.q i + Real.log s.active.card ≤ Real.log K) ?_
            have hK2 : 0 < K := Nat.zero_lt_of_lt hK
            have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr hK2
            have hK1 : 0 < 1 / (K : ℝ) := one_div_pos.mpr hK0
            clear hK
            induction h using List.reverseRecOn generalizing s with
            | nil =>
              have hs' : s = SAOState.init K n := hs
              subst hs'
              clear hs
              have hg := sao_inv_g K (SAOState.init K n).active rfl (SAOState.init K n).q
              refine ⟨⟨⟨1 / (K : ℝ), le_rfl, fun _ _ => rfl⟩, hg⟩,
                ⟨⟨0, hK2⟩, Finset.mem_univ _⟩, le_rfl, fun _ => rfl,
                fun _ hτ => absurd hτ.symm (Option.some_ne_none _), fun i _ => ⟨rfl, le_rfl, ?_⟩,
                fun i hi => absurd (Finset.mem_univ i) hi, ?_, fun _ => hK1, sao_inv_h _ _ _ hg⟩
              · exact (congrArg (fun m : ℕ => 1 / (m : ℝ)) (Finset.card_fin K).symm).le
              · refine (Finset.sum_const _).trans ?_
                rw [Finset.card_fin, nsmul_eq_mul]
                exact mul_one_div_cancel hK0.ne'
            | append_singleton l o ih =>
              obtain ⟨s0, hs0⟩ : ∃ s, s = saoState K n β l := ⟨_, rfl⟩
              have e : s = saoStep K β s0 o := by
                rw [hs, saoState, List.foldl_append, List.foldl_cons, List.foldl_nil, hs0, saoState]
              clear hs
              obtain ⟨⟨⟨P, hP, hpP⟩, i8⟩, i1, i2, i3, i4, hτ, i5, i6, i7, i9⟩ := ih s0 hs0
              clear ih hs0
              rw [List.length_append]
              cases h0 : s0.tau0 with
              | some τ =>
                have e2 : s = s0 := by
                  rw [e, saoStep, h0]
                rw [e2]
                exact ⟨⟨⟨P, hP, hpP⟩, i8⟩, i1, Nat.le_succ_of_le i2,
                  fun hn => absurd (h0.symm.trans hn) (Option.some_ne_none _), i4, hτ, i5, i6, i7, i9⟩
              | none =>
                clear i4 i9
                obtain ⟨j1, -, -, -, j5, j6, j7, j8, -, j10, j11, j12, -⟩ :=
                  sao_step K β s0 o.1 o.2 h0 i1 s e
                clear e
                have hc : (0 : ℝ) < s.active.card := Nat.cast_pos.mpr j6.card_pos
                have hsum : ∑ i, s.p i = 1 := sao_inv_c K s.active s.p _ hc.ne' j10 j11
                have hin : ∀ i, i ∉ s.active → s.p i ≤ s0.p i ∧ 0 < s.p i ∧ 1 ≤ s.tau i ∧
                    s.tau i ≤ s0.t + 1 ∧ 1 / (K : ℝ) ≤ s.q i ∧ s.q i ≤ 1 := by
                  intro i hi
                  rw [j11 i hi]
                  by_cases hA : i ∈ s0.active
                  · obtain ⟨k1, k2, _⟩ := j8 i hA hi
                    have hT : 0 < s0.t + 1 := Nat.succ_pos _
                    rw [k1, k2]
                    refine ⟨(sao_inv_f _ s0.t (i7 i) _ hT).2.trans_eq ?_, (sao_inv_f _ _ (i7 i) _ hT).1, hT,
                      le_rfl, hP.trans_eq (hpP i hA).symm,
                      (Finset.single_le_sum (fun i _ => (i7 i).le) (Finset.mem_univ i)).trans_eq i6⟩
                    rw [Nat.cast_succ s0.t]
                    exact mul_div_cancel_right₀ _ (Nat.cast_add_one_ne_zero s0.t)
                  · obtain ⟨k1, k2⟩ := j7 i (Or.inl hA)
                    obtain ⟨m1, m2, m3, m4, m5⟩ := i5 i hA
                    have hq := hK1.trans_le m3
                    rw [k1, k2, m5]
                    exact ⟨(sao_inv_f _ _ hq _ m1).2, (sao_inv_f _ _ hq _ m1).1, m1, Nat.le_succ_of_le m2,
                      m3, m4⟩
                obtain ⟨Q, hQ⟩ : ∃ Q, ∀ i ∈ s.active, s.p i = Q := ⟨_, j10⟩
                have hPP := hP.trans (sao_inv_d K s.active j6 s0.p s.p P Q (fun i hi => hpP i (j5 hi)) hQ
                  (fun i hi => (hin i hi).1) (hsum.trans i6.symm))
                clear j10
                have hpos : ∀ i, 0 < s.p i := by
                  intro i
                  by_cases hi : i ∈ s.active
                  · exact (hK1.trans_le hPP).trans_eq (hQ i hi).symm
                  · exact (hin i hi).2.1
                have hS : ∑ i ∈ Finset.univ \ s.active, s.q i + Real.log s.active.card ≤ Real.log K := by
                  obtain ⟨i0, hi0⟩ := j6
                  exact sao_inv_e K s0.active s.active j5 s0.q s.q P _ hc
                    ((hpP i0 (j5 hi0)).symm.trans_le (hτ i0 (j5 hi0)).2.2) i8
                    (fun j hj => (j7 j (Or.inl hj)).2)
                    (fun j hj hj' => ((j8 j hj hj').2.1).trans (hpP j hj))
                rw [j1]
                refine ⟨⟨⟨Q, hPP, hQ⟩, hS⟩, j6, Nat.succ_le_succ i2, fun _ => congrArg Nat.succ (i3 h0), ?_,
                  fun i hi => ⟨((j7 i (Or.inr hi)).1).trans (hτ i (j5 hi)).1, hPP.trans_eq (hQ i hi).symm,
                    (hQ i hi).trans_le (sao_inv_a K s.active s.p Q hc hQ hpos hsum)⟩,
                  fun i hi => ?_, hsum, hpos, sao_inv_h _ _ _ hS⟩
                · intro τ hτ'
                  rcases j12 with hn | hn
                  · exact absurd (hτ'.symm.trans hn) (Option.some_ne_none _)
                  · have hτ2 : s0.t + 1 = τ := Option.some.inj (hn.symm.trans hτ')
                    exact ⟨hτ2.symm, hτ2 ▸ Nat.succ_pos _⟩
                · obtain ⟨_, _, k1, k2, k3, k4⟩ := hin i hi
                  exact ⟨k1, k2, k3, k4, j11 i hi⟩
          have sao_prob : ∀ (K n : ℕ) (hK : 2 ≤ K) (β : ℝ) (h : History K),
              (∀ i, 0 < sao K n β h i) ∧ ∑ i, sao K n β h i = 1 := by
            clear sao_step
            have sao_prob_a (g x S k : ℝ) (h0 : 0 ≤ g) (h1 : g ≤ 1) (hx : 0 < x) (hS : 0 < S) (hk : 0 < k) :
                0 < (1 - g) * x / S + g / k := by
              clear sao_inv
              rcases h0.eq_or_lt with hg | hg
              · rw [← hg, sub_zero, one_mul, zero_div, add_zero]
                exact div_pos hx hS
              · exact add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg (sub_nonneg.mpr h1) hx.le) hS.le)
                  (div_pos hg hk)
            have sao_prob_b (K : ℕ) (g : ℝ) (f : Fin K → ℝ) (hS : ∑ k, f k ≠ 0) (hK : (K : ℝ) ≠ 0) :
                ∑ i, ((1 - g) * f i / ∑ k, f k + g / K) = 1 := by
              clear sao_inv sao_prob_a
              rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, mul_div_cancel_right₀ _ hS,
                Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hK, sub_add_cancel]
            have sao_prob_c (K : ℕ) (hK : 0 < K) (prm : Exp3PParams) (h0 : 0 ≤ prm.gamma) (h1 : prm.gamma ≤ 1) (h : History K) :
                (∀ i, 0 < exp3P K prm h i) ∧ ∑ i, exp3P K prm h i = 1 := by
              clear sao_inv
              have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr hK
              rcases List.eq_nil_or_concat' h with hn | ⟨l, o, hl⟩
              · rw [hn]
                refine ⟨fun i => one_div_pos.mpr hK0, (Finset.sum_const _).trans ?_⟩
                rw [Finset.card_fin, nsmul_eq_mul]
                exact mul_one_div_cancel hK0.ne'
              · obtain ⟨G, hG⟩ : ∃ G : Fin K → ℝ, exp3P K prm h = fun i =>
                    (1 - prm.gamma) * Real.exp (prm.eta * G i) / ∑ k, Real.exp (prm.eta * G k) +
                      prm.gamma / K := by
                  rw [hl, exp3P, exp3PState, List.foldl_concat]
                  exact ⟨_, rfl⟩
                have hS : 0 < ∑ k, Real.exp (prm.eta * G k) :=
                  Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
                rw [hG]
                exact ⟨fun i => sao_prob_a _ _ _ _ h0 h1 (Real.exp_pos _) hS hK0,
                  sao_prob_b K prm.gamma (fun i => Real.exp (prm.eta * G i)) hS.ne' hK0.ne'⟩
            intro K n hK β h
            clear sao_prob_a sao_prob_b
            rw [sao]
            cases h0 : (saoState K n β h).tau0 with
            | none =>
              have hv := (sao_inv K n hK β h _ rfl).2.2.2.2.2.2
              exact ⟨hv.2.1, hv.1⟩
            | some τ =>
              exact sao_prob_c K (Nat.zero_lt_of_lt hK) (exp3PTuned K (n - τ) (K / β))
                (le_min zero_le_one (mul_nonneg (by norm_num only) (Real.sqrt_nonneg _))) (min_le_left _ _)
                (h.drop τ)
          have path_step : ∀ (K n : ℕ) (β : ℝ) (adv : Adversary K) (I : Fin n → Fin K) (r : Fin n),
              saoState K n β ((history adv I).take ((r : ℕ) + 1)) =
                saoStep K β (saoState K n β ((history adv I).take (r : ℕ))) (I r, reward adv I r (I r)) := by
            clear sao_step sao_inv sao_prob
            intro K n β adv I r
            have hget : (history adv I)[(r : ℕ)]? = some (I r, reward adv I r (I r)) := by
              unfold history
              rw [List.getElem?_ofFn, dif_pos r.2]
            have htake : (history adv I).take ((r : ℕ) + 1) =
                (history adv I).take (r : ℕ) ++ [(I r, reward adv I r (I r))] := by
              rw [List.take_add_one, hget]
              rfl
            unfold saoState
            rw [htake, List.foldl_append]
            rfl
          have path_est_filter (n r : ℕ) (hr : r < n) (P : Fin n → Prop) [DecidablePred P] :
              Finset.univ.filter (fun k : Fin n => (k : ℕ) < r + 1 ∧ P k) =
                if P ⟨r, hr⟩ then
                  insert (⟨r, hr⟩ : Fin n) (Finset.univ.filter (fun k : Fin n => (k : ℕ) < r ∧ P k))
                else Finset.univ.filter (fun k : Fin n => (k : ℕ) < r ∧ P k) := by
            by_cases hP : P ⟨r, hr⟩
            · rw [if_pos hP]
              ext k
              rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter]
              constructor
              · rintro ⟨h0, h1, h2⟩
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with h | h
                · exact Or.inr ⟨h0, h, h2⟩
                · exact Or.inl (Fin.ext h)
              · rintro (h | ⟨h0, h1, h2⟩)
                · rw [h]
                  exact ⟨Finset.mem_univ _, Nat.lt_succ_self _, hP⟩
                · exact ⟨h0, Nat.lt_succ_of_lt h1, h2⟩
            · rw [if_neg hP]
              refine Finset.filter_congr (fun k _ => ⟨fun h => ⟨lt_of_le_of_ne (Nat.le_of_lt_succ h.1)
                (fun e => hP ((Fin.ext e : k = ⟨r, hr⟩) ▸ h.2)), h.2⟩, fun h => ⟨Nat.lt_succ_of_lt h.1, h.2⟩⟩)
          have path_est_notmem (n r : ℕ) (hr : r < n) (P : Fin n → Prop) [DecidablePred P] :
              (⟨r, hr⟩ : Fin n) ∉ Finset.univ.filter (fun k : Fin n => (k : ℕ) < r ∧ P k) := by
            exact fun h => lt_irrefl _ (Finset.mem_filter.mp h).2.1
          have path_est_sum (n r : ℕ) (hr : r < n) (P : Fin n → Prop) [DecidablePred P]
              (f : Fin n → ℝ) :
              ∑ k ∈ Finset.univ.filter (fun k : Fin n => (k : ℕ) < r + 1 ∧ P k), f k =
                (∑ k ∈ Finset.univ.filter (fun k : Fin n => (k : ℕ) < r ∧ P k), f k) +
                  if P ⟨r, hr⟩ then f ⟨r, hr⟩ else 0 := by
            rw [path_est_filter n r hr P]
            by_cases hP : P ⟨r, hr⟩
            · rw [if_pos hP, if_pos hP, Finset.sum_insert (path_est_notmem n r hr P), add_comm]
            · rw [if_neg hP, if_neg hP, add_zero]
          have path_est_card (n r : ℕ) (hr : r < n) (P : Fin n → Prop) [DecidablePred P] :
              (Finset.univ.filter (fun k : Fin n => (k : ℕ) < r + 1 ∧ P k)).card =
                (Finset.univ.filter (fun k : Fin n => (k : ℕ) < r ∧ P k)).card +
                  if P ⟨r, hr⟩ then 1 else 0 := by
            rw [path_est_filter n r hr P]
            by_cases hP : P ⟨r, hr⟩
            · rw [if_pos hP, if_pos hP, Finset.card_insert_of_notMem (path_est_notmem n r hr P)]
            · rw [if_neg hP, if_neg hP, add_zero]
          have path_est_frozen (K : ℕ) (β : ℝ) (s : SAOState K) (o : Fin K × ℝ)
              (h : s.tau0 ≠ none) : saoStep K β s o = s := by
            obtain ⟨τ, hs⟩ := Option.ne_none_iff_exists'.mp h
            unfold saoStep
            rw [hs]
          have path_est_step (K : ℕ) (β : ℝ) (s : SAOState K) (a : Fin K) (g : ℝ)
              (h : s.tau0 = none) : (saoStep K β s (a, g)).t = s.t + 1 ∧
                ∀ i, (saoStep K β s (a, g)).Gtil i = s.Gtil i + (if a = i then g / s.p i else 0) ∧
                (saoStep K β s (a, g)).Ghat i = s.Ghat i + (if a = i then g else 0) ∧
                (saoStep K β s (a, g)).T i = s.T i + (if a = i then 1 else 0) := by
            cases s
            cases h
            exact ⟨rfl, fun i => ⟨rfl, rfl, rfl⟩⟩
          have path_est_gen (K n : ℕ) (β : ℝ) (S : ℕ → SAOState K) (I : Fin n → Fin K)
              (g : Fin n → Fin K → ℝ) (P : ℕ → Fin K → ℝ) (hS0 : S 0 = SAOState.init K n)
              (hS : ∀ r : Fin n, S ((r : ℕ) + 1) = saoStep K β (S (r : ℕ)) (I r, g r (I r)))
              (hP : ∀ k, (S k).tau0 = none → P (k + 1) = (S k).p) (r : ℕ) (hr : r ≤ n)
              (h0 : (S r).tau0 = none) :
              (∀ k ≤ r, (S k).tau0 = none) ∧ ∀ i,
                (S r).Gtil i = ∑ k ∈ Finset.univ.filter (fun k : Fin n => (k : ℕ) < r ∧ I k = i),
                  g k i / P ((k : ℕ) + 1) i ∧
                (S r).Ghat i = ∑ k ∈ Finset.univ.filter (fun k : Fin n => (k : ℕ) < r ∧ I k = i), g k i ∧
                (S r).T i = (Finset.univ.filter (fun k : Fin n => (k : ℕ) < r ∧ I k = i)).card := by
            induction r with
            | zero =>
              refine ⟨fun k hk => ?_, fun i => ?_⟩
              · rw [Nat.le_zero.mp hk]
                exact h0
              · have he : Finset.univ.filter (fun k : Fin n => (k : ℕ) < 0 ∧ I k = i) = ∅ :=
                  Finset.filter_false_of_mem (fun k _ h => Nat.not_lt_zero _ h.1)
                rw [he, hS0]
                exact ⟨rfl, rfl, rfl⟩
            | succ r ih =>
              have hs := hS ⟨r, hr⟩
              dsimp only at hs
              by_cases h0' : (S r).tau0 = none
              · obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hr) h0'
                refine ⟨fun k hk => ?_, fun i => ?_⟩
                · rcases Nat.lt_or_eq_of_le hk with h | h
                  · exact ih1 k (Nat.le_of_lt_succ h)
                  · rw [h]
                    exact h0
                · obtain ⟨g1, g2, g3⟩ := ih2 i
                  obtain ⟨-, e⟩ := path_est_step K β (S r) (I ⟨r, hr⟩) (g ⟨r, hr⟩ (I ⟨r, hr⟩)) h0'
                  obtain ⟨e1, e2, e3⟩ := e i
                  rw [hs, path_est_sum n r hr, path_est_sum n r hr, path_est_card n r hr, ← g1, ← g2, ← g3,
                    e1, e2, e3, hP r h0']
                  refine ⟨?_, ?_, rfl⟩
                  · by_cases hi : I ⟨r, hr⟩ = i
                    · rw [if_pos hi, if_pos hi, hi]
                    · rw [if_neg hi, if_neg hi]
                  · by_cases hi : I ⟨r, hr⟩ = i
                    · rw [if_pos hi, if_pos hi, hi]
                    · rw [if_neg hi, if_neg hi]
              · rw [path_est_frozen K β _ _ h0'] at hs
                rw [hs] at h0
                exact absurd h0 h0'
          have path_est (K n : ℕ) (hK : 2 ≤ K) (β : ℝ) (adv : Adversary K) (I : Fin n → Fin K) (r : ℕ)
              (hr : r ≤ n) (h0 : (saoState K n β ((history adv I).take r)).tau0 = none) :
              (∀ k ≤ r, (saoState K n β ((history adv I).take k)).tau0 = none ∧
                (saoState K n β ((history adv I).take k)).t = k ∧
                probAt (sao K n β) adv I (k + 1) = (saoState K n β ((history adv I).take k)).p) ∧
              (∀ i, (saoState K n β ((history adv I).take r)).Gtil i = estReward (sao K n β) adv I i r ∧
                (saoState K n β ((history adv I).take r)).Ghat i = algReward adv I i r ∧
                (saoState K n β ((history adv I).take r)).T i = pullCount I i r) := by
            have hprob : ∀ k, (saoState K n β ((history adv I).take k)).tau0 = none →
                probAt (sao K n β) adv I (k + 1) = (saoState K n β ((history adv I).take k)).p := by
              intro k hk
              unfold probAt sao
              rw [Nat.add_sub_cancel, hk]
            have hlen : (history adv I).length = n := List.length_ofFn
            obtain ⟨h1, h2⟩ := path_est_gen K n β (fun k => saoState K n β ((history adv I).take k)) I
              (reward adv I) (probAt (sao K n β) adv I) rfl (path_step K n β adv I) hprob r hr h0
            refine ⟨fun k hk => ⟨h1 k hk, ?_, hprob k (h1 k hk)⟩, h2⟩
            rw [(sao_inv K n hK β _ _ rfl).2.2.1 (h1 k hk), List.length_take, hlen,
              min_eq_left (hk.trans hr)]
          have path_prob_reward (K k : ℕ) (adv : Adversary K) (a : Fin K) (I : Fin k → Fin K)
              (r : Fin k) (i : Fin K) : reward adv (Fin.cons a I : Fin (k + 1) → Fin K) r.succ i =
                reward (fun l => adv (a :: l)) I r i := by
            unfold reward
            rw [List.ofFn_cons]
            rfl
          have path_prob_history (K k : ℕ) (adv : Adversary K) (a : Fin K) (I : Fin k → Fin K) :
              history adv (Fin.cons a I : Fin (k + 1) → Fin K) =
                (a, adv [] a) :: history (fun l => adv (a :: l)) I := by
            unfold history
            rw [List.ofFn_succ]
            refine congrArg₂ List.cons rfl (congrArg List.ofFn (funext fun r => ?_))
            rw [path_prob_reward]
            rfl
          have path_prob_cons (K k : ℕ) (π : Policy K) (adv : Adversary K) (a : Fin K)
              (I : Fin k → Fin K) :
              pathProb π adv (Fin.cons a I : Fin (k + 1) → Fin K) =
                π [] a * pathProb (fun h => π ((a, adv [] a) :: h)) (fun l => adv (a :: l)) I := by
            unfold pathProb probAt
            rw [Fin.prod_univ_succ, path_prob_history]
            rfl
          have path_prob_sum (K k : ℕ) (F : (Fin (k + 1) → Fin K) → ℝ) :
              ∑ I : Fin (k + 1) → Fin K, F I =
                ∑ a : Fin K, ∑ I : Fin k → Fin K, F (Fin.cons a I) := by
            rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Fin K)).sum_comp, Fintype.sum_prod_type]
            rfl
          have path_prob_total (K n : ℕ) : ∀ (π : Policy K) (_ : ∀ h, ∑ i, π h i = 1)
              (adv : Adversary K), ∑ I : Fin n → Fin K, pathProb π adv I = 1 := by
            induction n with
            | zero =>
              intro π _ adv
              rw [Fintype.sum_unique]
              exact Finset.prod_empty
            | succ n ih =>
              intro π h1 adv
              rw [path_prob_sum]
              refine (Finset.sum_congr rfl (fun a _ => ?_)).trans (h1 [])
              rw [Finset.sum_congr rfl (fun I _ => path_prob_cons K n π adv a I), ← Finset.mul_sum,
                ih _ (fun h => h1 _) _, mul_one]
          have path_prob (K n : ℕ) (π : Policy K) (h0 : ∀ h i, 0 ≤ π h i) (h1 : ∀ h, ∑ i, π h i = 1)
              (adv : Adversary K) :
              (∀ I : Fin n → Fin K, 0 ≤ pathProb π adv I) ∧ ∑ I : Fin n → Fin K, pathProb π adv I = 1 := by
            exact ⟨fun I => Finset.prod_nonneg (fun r _ => h0 _ _), path_prob_total K n π h1 adv⟩
          have path_tower : ∀ (K n : ℕ) (π : Policy K) (h1 : ∀ h, ∑ i, π h i = 1) (adv : Adversary K) (r : Fin n) (Φ : List (Fin K) → Fin K → ℝ),
              ∑ I : Fin n → Fin K, pathProb π adv I * Φ ((List.ofFn I).take r) (I r) =
                ∑ I : Fin n → Fin K, pathProb π adv I *
                  ∑ a, probAt π adv I ((r : ℕ) + 1) a * Φ ((List.ofFn I).take r) a := by
            clear sao_step sao_inv sao_prob path_step path_est_filter path_est_notmem path_est_sum path_est_card path_est_frozen path_est_step path_est_gen path_est path_prob_reward path_prob
            intro K n π h1 adv r Φ
            induction n generalizing π adv Φ with
            | zero => exact r.elim0
            | succ n ih =>
              rw [path_prob_sum]
              refine Fin.cases ?_ (fun j => ?_) r
              · have hR : ∑ I : Fin (n + 1) → Fin K, pathProb π adv I * ∑ a, π [] a * Φ [] a =
                    ∑ a, π [] a * Φ [] a := by
                  rw [← Finset.sum_mul, path_prob_total K (n + 1) π h1 adv, one_mul]
                refine Eq.trans (Finset.sum_congr rfl (fun a _ => ?_)) hR.symm
                rw [Finset.sum_congr rfl (fun I _ => congrArg (· * _) (path_prob_cons K n π adv a I))]
                show ∑ I : Fin n → Fin K, π [] a * _ * Φ [] a = _
                rw [← Finset.sum_mul, ← Finset.mul_sum, path_prob_total K n _ (fun h => h1 _) _, mul_one]
              · rw [path_prob_sum]
                refine Finset.sum_congr rfl (fun a _ => ?_)
                have key := congrArg (π [] a * ·) (ih (fun h => π ((a, adv [] a) :: h)) (fun h => h1 _)
                  (fun l => adv (a :: l)) j (fun l => Φ (a :: l)))
                rw [Finset.mul_sum, Finset.mul_sum] at key
                refine Eq.trans (Finset.sum_congr rfl (fun I _ => ?_))
                  (key.trans (Finset.sum_congr rfl (fun I _ => ?_)))
                · rw [path_prob_cons, List.ofFn_cons, mul_assoc]
                  rfl
                · unfold probAt
                  rw [path_prob_cons, List.ofFn_cons, path_prob_history, mul_assoc]
                  rfl
          have adv_mgf : ∀ (K n : ℕ) (π : Policy K) (h0 : ∀ h i, 0 < π h i) (h1 : ∀ h, ∑ i, π h i = 1) (adv : Adversary K) (hadv : adv.IsBounded) (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (j : Fin K) (t : ℕ) (ht : t ≤ n),
              ∑ I : Fin n → Fin K, pathProb π adv I *
                Real.exp (lam * (cumReward adv I j t - estReward π adv I j t) -
                  lam ^ 2 * ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < t),
                    1 / probAt π adv I ((r : ℕ) + 1) j) ≤ 1 := by
            clear sao_step sao_inv sao_prob path_step path_est_filter path_est_notmem path_est_sum path_est_card path_est_frozen path_est_step path_est_gen path_est path_prob_reward path_prob_history path_prob_cons path_prob_sum path_prob_total
            have adv_mgf_exp (x : ℝ) (hx : x ≤ 1) :
                Real.exp x ≤ 1 + x + x ^ 2 := by
              clear path_prob path_tower
              rcases le_total (-1) x with h | h
              · have h2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (abs_le.mpr ⟨h, hx⟩))).2
                rwa [sub_sub, sub_le_iff_le_add'] at h2
              · have h1 := Real.exp_le_one_iff.mpr (h.trans neg_one_lt_zero.le)
                linarith only [h, h1, sq_nonneg (x + 1)]
            have adv_mgf_sc (p u v c : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hu : u ≤ 1) (hv : 0 ≤ v) (h : p * v = u) (hc : u * v ≤ c) :
                Real.exp u + p * (Real.exp (u - v) - Real.exp u) ≤ Real.exp c := by
              clear path_prob path_tower
              have h1 := mul_le_mul_of_nonneg_left (adv_mgf_exp u hu) (sub_nonneg.mpr hp1)
              have h2 := mul_le_mul_of_nonneg_left (adv_mgf_exp (u - v) ((sub_le_self u hv).trans hu)) hp
              have h3 := sq_nonneg u
              rw [mul_sub, ← add_sub_assoc, add_sub_right_comm, ← one_sub_mul]
              refine (add_le_add h1 h2).trans (le_trans ?_ ((add_le_add_left hc 1).trans (Real.add_one_le_exp c)))
              linear_combination h3 + (-1 - 2 * u + v) * h
            have adv_mgf_step (K : ℕ) (p : Fin K → ℝ) (hp : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1) (j : Fin K) (g lam : ℝ) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
                ∑ a, p a * Real.exp (lam * (g - (if a = j then g / p j else 0)) - lam ^ 2 / p j) ≤ 1 := by
              clear path_prob path_tower adv_mgf_exp
              have hterm : ∀ a, p a * Real.exp (lam * (g - (if a = j then g / p j else 0)) - lam ^ 2 / p j) =
                  (p a * Real.exp (lam * g) + (if a = j then p j * (Real.exp (lam * g - lam * (g / p j)) -
                    Real.exp (lam * g)) else 0)) * Real.exp (- (lam ^ 2 / p j)) := by
                intro a
                rw [sub_eq_add_neg (lam * _), Real.exp_add, ← mul_assoc]
                by_cases h : a = j
                · rw [if_pos h, if_pos h, h, mul_sub, mul_sub, add_sub_cancel]
                · rw [if_neg h, if_neg h, sub_zero, add_zero]
              rw [Finset.sum_congr rfl (fun a _ => hterm a), ← Finset.sum_mul, Finset.sum_add_distrib,
                ← Finset.sum_mul, hp1, one_mul, Finset.sum_ite_eq', if_pos (Finset.mem_univ j), Real.exp_neg]
              rw [← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
              have hpj := hp j
              have hg : lam * g ≤ 1 := mul_le_one₀ hl1 hg0 hg1
              have hv : lam * (g / p j) = lam * g / p j := (mul_div_assoc _ _ _).symm
              rw [hv]
              refine adv_mgf_sc _ _ _ _ hpj.le ?_ hg (div_nonneg (mul_nonneg hl0 hg0) hpj.le)
                (mul_div_cancel₀ _ hpj.ne') ?_
              · exact hp1 ▸ Finset.single_le_sum (fun a _ => (hp a).le) (Finset.mem_univ j)
              · rw [← mul_div_assoc, sq]
                have := mul_le_of_le_one_right hl0 hg1
                exact div_le_div_of_nonneg_right (mul_self_le_mul_self (mul_nonneg hl0 hg0) this) hpj.le
            have adv_mgf_G (K : ℕ) (Y : List (Fin K) → Fin K → ℝ) :
                ∃ G : List (Fin K) → ℝ, G [] = 0 ∧ ∀ l a, G (l ++ [a]) = G l + Y l a := by
              clear path_prob path_tower adv_mgf_exp adv_mgf_sc adv_mgf_step
              have h : ∀ l : List (Fin K), (l.foldl (fun (s : List (Fin K) × ℝ) a =>
                  (s.1 ++ [a], s.2 + Y s.1 a)) ([], 0)).1 = l := by
                intro l
                induction l using List.reverseRecOn with
                | nil => rfl
                | append_singleton l a ih => rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
              refine ⟨fun l => (l.foldl (fun (s : List (Fin K) × ℝ) a =>
                  (s.1 ++ [a], s.2 + Y s.1 a)) ([], 0)).2, rfl, fun l a => ?_⟩
              beta_reduce
              rw [List.foldl_append, List.foldl_cons, List.foldl_nil, h]
            have adv_mgf_sum (K n : ℕ) (Y : List (Fin K) → Fin K → ℝ) (G : List (Fin K) → ℝ) (hG0 : G [] = 0) (hG : ∀ l a, G (l ++ [a]) = G l + Y l a) (I : Fin n → Fin K) (t : ℕ) (ht : t ≤ n) :
                G ((List.ofFn I).take t) = ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < t),
                  Y ((List.ofFn I).take r) (I r) := by
              clear path_prob path_tower adv_mgf_exp adv_mgf_sc adv_mgf_step adv_mgf_G
              induction t with
              | zero =>
                rw [List.take_zero, hG0, Finset.filter_false_of_mem (fun r _ => Nat.not_lt_zero _),
                  Finset.sum_empty]
              | succ t ih =>
                have e : Finset.univ.filter (fun r : Fin n => (r : ℕ) < t + 1) =
                    insert ⟨t, ht⟩ (Finset.univ.filter (fun r : Fin n => (r : ℕ) < t)) := by
                  ext r
                  rw [Finset.mem_filter_univ, Finset.mem_insert, Finset.mem_filter_univ, Fin.ext_iff,
                    Nat.lt_succ_iff_lt_or_eq, or_comm]
                have hl : t < (List.ofFn I).length := by rw [List.length_ofFn]; exact ht
                rw [e, Finset.sum_insert (by rw [Finset.mem_filter_univ]; exact Nat.lt_irrefl t),
                  ← ih (Nat.le_of_lt ht), List.take_succ_eq_append_getElem hl, hG, List.getElem_ofFn, add_comm]
            have adv_mgf_super (K n : ℕ) (π : Policy K) (h0 : ∀ h i, 0 < π h i) (h1 : ∀ h, ∑ i, π h i = 1) (adv : Adversary K) (Y : List (Fin K) → Fin K → ℝ) (G : List (Fin K) → ℝ) (hG0 : G [] = 0) (hG : ∀ l a, G (l ++ [a]) = G l + Y l a) (hY : ∀ (I : Fin n → Fin K) (r : Fin n),
                  ∑ a, probAt π adv I ((r : ℕ) + 1) a * Real.exp (Y ((List.ofFn I).take r) a) ≤ 1) (t : ℕ) (ht : t ≤ n) :
                ∑ I : Fin n → Fin K, pathProb π adv I * Real.exp (G ((List.ofFn I).take t)) ≤ 1 := by
              clear adv_mgf_exp adv_mgf_sc adv_mgf_step adv_mgf_G adv_mgf_sum
              have hpp := path_prob K n π (fun h i => (h0 h i).le) h1 adv
              induction t with
              | zero =>
                refine (Finset.sum_congr rfl (fun I _ => ?_)).trans_le hpp.2.le
                rw [List.take_zero, hG0, Real.exp_zero, mul_one]
              | succ t ih =>
                have key := path_tower K n π h1 adv ⟨t, ht⟩ (fun l a => Real.exp (G l) * Real.exp (Y l a))
                refine (Finset.sum_congr rfl fun I _ => ?_).trans_le (key.trans_le
                  ((Finset.sum_le_sum fun I _ => ?_).trans (ih (Nat.le_of_lt ht))))
                · have hl : t < (List.ofFn I).length := by rw [List.length_ofFn]; exact ht
                  rw [List.take_succ_eq_append_getElem hl, hG, Real.exp_add, List.getElem_ofFn]
                · refine mul_le_mul_of_nonneg_left ?_ (hpp.1 I)
                  refine (Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _).trans_le ?_
                  rw [← Finset.mul_sum]
                  exact mul_le_of_le_one_right (Real.exp_pos _).le (hY I ⟨t, ht⟩)
            have adv_mgf_hist (K n : ℕ) (adv : Adversary K) (I : Fin n → Fin K) (r : ℕ) :
                (history adv I).take r =
                  ((List.ofFn I).take r).mapIdx (fun k a => (a, adv (((List.ofFn I).take r).take k) a)) := by
              clear path_prob path_tower adv_mgf_exp adv_mgf_sc adv_mgf_step adv_mgf_G adv_mgf_sum adv_mgf_super
              refine List.ext_getElem ?_ ?_
              · rw [List.length_mapIdx, List.length_take, List.length_take, history, List.length_ofFn,
                  List.length_ofFn]
              · intro k hk1 hk2
                have hkr : min k r = k :=
                  min_eq_left (Nat.lt_of_lt_of_le hk1 (List.length_take_le _ _)).le
                simp only [history, reward, List.getElem_take, List.getElem_ofFn, List.getElem_mapIdx,
                  List.take_take, hkr]
            intro K n π h0 h1 adv hadv lam hl0 hl1 j t ht
            clear path_prob path_tower adv_mgf_exp adv_mgf_sc
            obtain ⟨P, hP⟩ : ∃ P : List (Fin K) → Fin K → ℝ, (∀ (I : Fin n → Fin K) (r : ℕ),
                probAt π adv I (r + 1) = P ((List.ofFn I).take r)) ∧ (∀ l a, 0 < P l a) ∧
                ∀ l, ∑ a, P l a = 1 :=
              ⟨fun l => π (l.mapIdx (fun k a => (a, adv (l.take k) a))),
                fun I r => congrArg π (adv_mgf_hist K n adv I r), fun l => h0 _, fun l => h1 _⟩
            obtain ⟨G, hG0, hG⟩ := adv_mgf_G K (fun l a =>
              lam * (adv l j - (if a = j then adv l j / P l j else 0)) - lam ^ 2 / P l j)
            refine (Finset.sum_congr rfl (fun I _ => ?_)).trans_le
              (adv_mgf_super K n π h0 h1 adv _ G hG0 hG (fun I r => ?_) t ht)
            · rw [adv_mgf_sum K n _ G hG0 hG I t ht, Finset.sum_sub_distrib, ← Finset.mul_sum,
                Finset.sum_sub_distrib, cumReward, estReward,
                ← Finset.filter_filter, Finset.sum_filter (fun r : Fin n => I r = j), Finset.mul_sum _ _ (lam ^ 2)]
              simp only [hP.1, reward, mul_one_div]
            · rw [hP.1 I r]
              exact adv_mgf_step K _ (hP.2.1 _) (hP.2.2 _) j _ lam (hadv _ j).1 (hadv _ j).2 hl0 hl1
          have exp3P_regret : ∀ (K n m : ℕ) (hK : 2 ≤ K) (hKn : K ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n) (adv : Adversary K) (hadv : adv.IsBounded),
              ∑ I : Fin m → Fin K,
                pathProb (exp3P K (exp3PTuned K m (K / (n : ℝ) ^ 4))) adv I * regret adv I ≤
                100 * Real.sqrt ((n : ℝ) * K * Real.log n) := by
            clear sao_step sao_inv sao_prob path_step path_est_filter path_est_notmem path_est_sum path_est_card path_est_frozen path_est_step path_est_gen path_est path_prob_reward path_prob_history path_prob_cons path_prob_sum path_prob_total path_tower
            have exp3P_regret_weights (K : ℕ) (prm : Exp3PParams) (h : History K) (i : Fin K) :
                (exp3PState K prm h).1 i =
                  (1 - prm.gamma) * (Real.exp (prm.eta * (exp3PState K prm h).2 i) /
                    ∑ k, Real.exp (prm.eta * (exp3PState K prm h).2 k)) + prm.gamma / K := by
              clear path_prob adv_mgf
              rcases List.eq_nil_or_concat' h with rfl | ⟨l, o, rfl⟩
              · show 1 / (K : ℝ) = (1 - prm.gamma) * (Real.exp (prm.eta * 0) /
                  ∑ _k : Fin K, Real.exp (prm.eta * 0)) + prm.gamma / K
                rw [mul_zero, Real.exp_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul, mul_one, mul_one_div, ← add_div, sub_add_cancel]
              · rw [exp3PState, List.foldl_append]
                exact congrArg (· + prm.gamma / (K : ℝ)) (mul_div_assoc _ _ _)
            have exp3P_regret_prob (K : ℕ) (hK : 0 < K) (prm : Exp3PParams) (hg0 : 0 < prm.gamma) (hg1 : prm.gamma ≤ 1) (h : History K) :
                0 < ∑ k, Real.exp (prm.eta * (exp3PState K prm h).2 k) ∧
                ((∀ i, 0 < exp3P K prm h i) ∧ ∑ i, exp3P K prm h i = 1) ∧
                ∀ i, prm.gamma / K ≤ (exp3PState K prm h).1 i ∧
                  (1 - prm.gamma) * (Real.exp (prm.eta * (exp3PState K prm h).2 i) /
                    ∑ k, Real.exp (prm.eta * (exp3PState K prm h).2 k)) ≤ (exp3PState K prm h).1 i := by
              clear path_prob adv_mgf
              have hK0 : (0 : ℝ) < K := Nat.cast_pos.2 hK
              have hp := exp3P_regret_weights K prm h
              have hW : 0 < ∑ k, Real.exp (prm.eta * (exp3PState K prm h).2 k) :=
                Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
              have hg := div_pos hg0 hK0
              have hq : ∀ i, prm.gamma / K ≤ (exp3PState K prm h).1 i := fun i => (le_add_of_nonneg_left
                (mul_nonneg (sub_nonneg.2 hg1) (div_nonneg (Real.exp_pos _).le hW.le))).trans_eq (hp i).symm
              refine ⟨hW, ⟨fun i => hg.trans_le (hq i), ?_⟩,
                fun i => ⟨hq i, (le_add_of_nonneg_right hg.le).trans_eq (hp i).symm⟩⟩
              · rw [exp3P, Finset.sum_congr rfl (fun i _ => hp i), Finset.sum_add_distrib, ← Finset.mul_sum,
                  ← Finset.sum_div, div_self hW.ne', Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul, mul_div_cancel₀ _ hK0.ne', mul_one, sub_add_cancel]
            have exp3P_regret_one (η e d p q : ℝ) (hη : 0 ≤ η) (hd0 : 0 ≤ d) (hd1 : d ≤ e) (hp : 0 < p) (hq : q ≤ p) (hc : η * e ≤ p) :
                q * (Real.exp (η * (d / p)) - 1) ≤ η * d + η * e * (η * (d / p)) := by
              clear path_prob adv_mgf exp3P_regret_weights exp3P_regret_prob
              have hu : p * (η * (d / p)) = η * d := by rw [mul_left_comm, mul_div_cancel₀ _ hp.ne']
              have hu0 : 0 ≤ η * (d / p) := mul_nonneg hη (div_nonneg hd0 hp.le)
              have hu1 : η * (d / p) ≤ 1 := by
                rw [← mul_div_assoc, div_le_one hp]
                exact (mul_le_mul_of_nonneg_left hd1 hη).trans hc
              generalize η * (d / p) = u at hu hu0 hu1
              have h1 : Real.exp u - 1 ≤ u ^ 2 + u := sub_le_iff_le_add.1 ((le_abs_self _).trans
                (Real.abs_exp_sub_one_sub_id_le ((abs_of_nonneg hu0).trans_le hu1)))
              have h2 := mul_le_mul hq h1 (sub_nonneg.2 (Real.one_le_exp hu0)) hp.le
              have h3 : p * (u ^ 2 + u) = η * d + η * d * u := by rw [← hu]; ring
              rw [h3] at h2
              exact h2.trans (add_le_add_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hd1 hη) hu0) _)
            have exp3P_regret_pot (K : ℕ) (η c b g W W' : ℝ) (hη : 0 ≤ η) (hc0 : 0 ≤ c) (a : Fin K) (p E d : Fin K → ℝ) (hd : ∀ i, d i = (if a = i then g else 0) + b) (hd0 : ∀ i, 0 ≤ d i) (hd1 : ∀ i, d i ≤ 1 + b) (hW0 : 0 < W) (hW : ∑ i, E i = W) (hp : ∀ i, 0 < p i) (hq : ∀ i, c * (E i / W) ≤ p i) (hc : ∀ i, η * (1 + b) ≤ p i) (hW0' : 0 < W') (hW' : ∑ i, E i * Real.exp (η * (d i / p i)) = W') :
                c * (Real.log W' - Real.log W) ≤
                  η * (g + K * b) + η * (1 + b) * ∑ i, η * (d i / p i) := by
              clear path_prob adv_mgf exp3P_regret_weights exp3P_regret_prob
              rw [← Real.log_div hW0'.ne' hW0.ne']
              refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hW0' hW0)) hc0).trans ?_
              have e1 : c * (W' / W - 1) = ∑ i, c * (E i / W) * (Real.exp (η * (d i / p i)) - 1) := by
                have e0 : ∀ i, c * (E i / W) * (Real.exp (η * (d i / p i)) - 1) =
                    c * (E i * Real.exp (η * (d i / p i)) / W - E i / W) := fun i => by ring
                rw [Finset.sum_congr rfl (fun i _ => e0 i), ← Finset.mul_sum, Finset.sum_sub_distrib,
                  ← Finset.sum_div, ← Finset.sum_div, hW, hW', div_self hW0.ne']
              have e2 : ∑ i, d i = g + K * b := by
                rw [Finset.sum_congr rfl (fun i _ => hd i), Finset.sum_add_distrib, Finset.sum_ite_eq,
                  if_pos (Finset.mem_univ _), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul]
              rw [e1, ← e2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_le_sum fun i _ =>
                exp3P_regret_one η (1 + b) (d i) (p i) _ hη (hd0 i) (hd1 i) (hp i) (hq i) (hc i)
            have exp3P_regret_pots (K : ℕ) (hK : 0 < K) (prm : Exp3PParams) (hη : 0 ≤ prm.eta) (hγ0 : 0 < prm.gamma) (hγ1 : prm.gamma ≤ 1) (hb : 0 ≤ prm.betaP) (hc : prm.eta * (1 + prm.betaP) ≤ prm.gamma / K) (h : History K) :
                (∀ o ∈ h, 0 ≤ o.2 ∧ o.2 ≤ 1) → (∀ k, 0 ≤ (exp3PState K prm h).2 k) ∧
                (1 - prm.gamma) * (Real.log (∑ k, Real.exp (prm.eta * (exp3PState K prm h).2 k)) -
                    Real.log K) ≤
                  prm.eta * ((h.map Prod.snd).sum + h.length * (K * prm.betaP)) +
                    prm.eta * (1 + prm.betaP) * ∑ i, prm.eta * (exp3PState K prm h).2 i := by
              clear path_prob adv_mgf exp3P_regret_weights exp3P_regret_one
              have key : ∀ c η e s n o B X D u a L : ℝ, c * (u - L) ≤ η * (s + n * B) + e * X →
                  c * (a - u) ≤ η * (o + B) + e * D →
                  c * (a - L) ≤ η * (s + o + (n + 1) * B) + e * (X + D) := by
                intro c η e s n o B X D u a L h1 h2
                have h := add_le_add h1 h2
                rw [← mul_add, add_comm (u - L), sub_add_sub_cancel, add_add_add_comm, ← mul_add, ← mul_add,
                  add_add_add_comm s, ← add_one_mul] at h
                exact h
              induction h using List.reverseRecOn with
              | nil =>
                refine fun _ => ⟨fun _ => le_rfl, le_of_eq ?_⟩
                have e1 : ∀ i : Fin K, prm.eta * (exp3PState K prm []).2 i = 0 := fun i => mul_zero _
                have e2 : ∑ i : Fin K, Real.exp (prm.eta * (exp3PState K prm []).2 i) = K := by
                  rw [Finset.sum_congr rfl (fun i _ => (congrArg Real.exp (e1 i)).trans Real.exp_zero),
                    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
                rw [e2, Finset.sum_eq_zero (fun i _ => e1 i), sub_self, mul_zero, List.map_nil, List.sum_nil,
                  List.length_nil, Nat.cast_zero, zero_mul, add_zero, mul_zero, mul_zero, add_zero]
              | append_singleton l o ih =>
                intro hh
                obtain ⟨hG, hi⟩ := ih (fun u hu => hh u (List.mem_append_left _ hu))
                obtain ⟨hg0, hg1⟩ := hh o (List.mem_append_right _ (List.mem_singleton_self o))
                have hW' := (exp3P_regret_prob K hK prm hγ0 hγ1 (l ++ [o])).1
                obtain ⟨hW, ⟨hp, -⟩, hw⟩ := exp3P_regret_prob K hK prm hγ0 hγ1 l
                change ∀ i, 0 < (exp3PState K prm l).1 i at hp
                have hd0 := fun i => add_nonneg (ite_nonneg (p := o.1 = i) hg0 le_rfl) hb
                have hd1 : ∀ i, (if o.1 = i then o.2 else 0) + prm.betaP ≤ 1 + prm.betaP := fun i =>
                  add_le_add_left (by split_ifs; exacts [hg1, zero_le_one]) _
                have hst : exp3PState K prm (l ++ [o]) = exp3PStep K prm (exp3PState K prm l) o :=
                  List.foldl_append
                have hs2 : ∀ i, (exp3PState K prm (l ++ [o])).2 i = (exp3PState K prm l).2 i +
                    ((if o.1 = i then o.2 else 0) + prm.betaP) / (exp3PState K prm l).1 i := fun i =>
                  congrFun (congrArg Prod.snd hst) i
                have hpot := exp3P_regret_pot K prm.eta (1 - prm.gamma) prm.betaP o.2 _ _ hη
                  (sub_nonneg.2 hγ1) o.1 _ _ _ (fun i => rfl) hd0 hd1 hW rfl
                  hp (fun i => (hw i).2) (fun i => hc.trans (hw i).1) hW'
                  (Finset.sum_congr rfl fun i _ => by rw [hs2, mul_add, Real.exp_add])
                refine ⟨fun k => (add_nonneg (hG k) (div_nonneg (hd0 k) (hp k).le)).trans_eq (hs2 k).symm, ?_⟩
                rw [Finset.sum_congr rfl (fun i _ => (congrArg (prm.eta * ·) (hs2 i)).trans
                    (mul_add _ _ _)),
                  Finset.sum_add_distrib, List.map_append, List.sum_append, List.length_append, Nat.cast_add,
                  List.map_singleton, List.sum_singleton, List.length_singleton, Nat.cast_one]
                exact key _ _ _ _ _ _ _ _ _ _ _ _ hi hpot
            have exp3P_regret_state (K m : ℕ) (prm : Exp3PParams) (adv : Adversary K) (I : Fin m → Fin K) (i : Fin K) :
                (exp3PState K prm (history adv I)).2 i =
                  estReward (exp3P K prm) adv I i m + prm.betaP *
                    ∑ r ∈ Finset.univ.filter (fun r : Fin m => (r : ℕ) < m),
                      1 / probAt (exp3P K prm) adv I ((r : ℕ) + 1) i := by
              clear path_prob adv_mgf exp3P_regret_weights exp3P_regret_prob exp3P_regret_one exp3P_regret_pot exp3P_regret_pots
              have hlen : (history adv I).length = m := List.length_ofFn
              have h1 := Finset.sum_range_sub
                (fun t => (exp3PState K prm ((history adv I).take t)).2 i) m
              rw [List.take_of_length_le hlen.le, Finset.sum_range] at h1
              have h2 : (exp3PState K prm (history adv I)).2 i = _ := (sub_zero _).symm.trans h1.symm
              have h3 : ∀ r : Fin m, (exp3PState K prm ((history adv I).take ((r : ℕ) + 1))).2 i -
                  (exp3PState K prm ((history adv I).take (r : ℕ))).2 i =
                  (if I r = i then reward adv I r i / probAt (exp3P K prm) adv I ((r : ℕ) + 1) i else 0) +
                    prm.betaP * (1 / probAt (exp3P K prm) adv I ((r : ℕ) + 1) i) := fun r => by
                have hget : (history adv I)[(r : ℕ)]'(hlen.symm ▸ r.2) = (I r, reward adv I r (I r)) :=
                  List.getElem_ofFn _
                rw [← List.take_append_getElem (hlen.symm ▸ r.2), hget, exp3PState, List.foldl_append]
                refine (add_sub_cancel_left _ _).trans ?_
                show ((if I r = i then reward adv I r (I r) else 0) + prm.betaP) /
                  probAt (exp3P K prm) adv I ((r : ℕ) + 1) i = _
                rw [add_div, mul_one_div]
                by_cases hI : I r = i
                · rw [if_pos hI, if_pos hI, hI]
                · rw [if_neg hI, if_neg hI, zero_div]
              rw [h2, Finset.sum_congr rfl (fun r _ => h3 r), Finset.sum_add_distrib, ← Finset.mul_sum,
                estReward, ← Finset.filter_filter, Finset.filter_true_of_mem (fun (r : Fin m) _ => r.2),
                Finset.sum_filter]
            have exp3P_regret_sc (η γ e k L l S H A X G C M D : ℝ) (hη : 0 < η) (hγ : 0 ≤ γ) (hγ2 : 2 * γ ≤ 1) (hL : 0 ≤ L) (h : (1 - γ) * (l - L) ≤ η * (S + H) + η * e * X) (he : 0 ≤ η * e) (hX : X ≤ k * l) (hc : η * e * k ≤ γ) (hl : 0 ≤ l) (hA : L ≤ η * A) (hG : η * G ≤ l) (hC : C ≤ M) (hD0 : 0 ≤ D) (hD : C - G ≤ D) :
                C ≤ 2 * γ * M + H + A + D + S := by
              clear path_prob adv_mgf exp3P_regret_weights exp3P_regret_prob exp3P_regret_one exp3P_regret_pot exp3P_regret_pots exp3P_regret_state
              have h0 := sub_nonneg.2 hγ2
              have h1 := mul_le_mul_of_nonneg_left hX he
              have h2 := mul_le_mul_of_nonneg_right hc hl
              have h3 := mul_le_mul_of_nonneg_left hG h0
              have h4 := mul_nonneg hγ hL
              have h' := h.trans (add_le_add_right ((h1.trans_eq (mul_assoc _ _ _).symm).trans h2) _)
              have h5 : η * ((1 - 2 * γ) * G) ≤ η * (S + H + A) := by
                rw [mul_add η _ A, mul_left_comm]
                generalize η * (S + H) = Y at h'
                generalize η * A = Z at hA
                generalize η * G = U at h3
                linear_combination h' + h3 + h4 + hA
              have h6 := le_of_mul_le_mul_left h5 hη
              have h7 := mul_le_mul_of_nonneg_left hD h0
              have h8 := mul_nonneg hγ hD0
              have h9 := mul_le_mul_of_nonneg_left hC hγ
              linear_combination h6 + h7 + 2 * h8 + 2 * h9
            have exp3P_regret_dev (b k L c d x E : ℝ) (hk : 0 < k) (hL : Real.exp L = k) (hb : 0 < b) (hc : L ≤ b * c) (hd : b * d = 1 / k) (hx : Real.exp (b * x) ≤ E) :
                x ≤ c + d * E := by
              clear path_prob adv_mgf exp3P_regret_weights exp3P_regret_prob exp3P_regret_one exp3P_regret_pot exp3P_regret_pots exp3P_regret_state exp3P_regret_sc
              refine le_of_mul_le_mul_left ?_ hb
              have h1 := (Real.add_one_le_exp (b * x - L)).trans' (le_add_of_nonneg_right zero_le_one)
              rw [Real.exp_sub, hL, ← mul_one_div] at h1
              have h2 := h1.trans (mul_le_mul_of_nonneg_right hx (one_div_pos.2 hk).le)
              rw [← hd] at h2
              linear_combination h2 + hc
            have exp3P_regret_le (K m : ℕ) (adv : Adversary K) (hadv : adv.IsBounded) (I : Fin m → Fin K) (i : Fin K) :
                ∑ r : Fin m, reward adv I r i ≤ m := by
              clear path_prob adv_mgf exp3P_regret_weights exp3P_regret_prob exp3P_regret_one exp3P_regret_pot exp3P_regret_pots exp3P_regret_state exp3P_regret_sc exp3P_regret_dev
              refine (Finset.sum_le_card_nsmul Finset.univ _ 1 (fun r _ => (hadv _ _).2)).trans_eq ?_
              rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            have exp3P_regret_path (K m : ℕ) (hK : 0 < K) (prm : Exp3PParams) (hη : 0 < prm.eta) (hγ0 : 0 < prm.gamma) (hγ1 : 2 * prm.gamma ≤ 1) (hb : 0 < prm.betaP) (hc : prm.eta * (1 + prm.betaP) ≤ prm.gamma / K) (adv : Adversary K) (hadv : adv.IsBounded) (A c d : ℝ) (hA : Real.log K ≤ prm.eta * A) (hcd : Real.log K ≤ prm.betaP * c) (hd : prm.betaP * d = 1 / K) (hd0 : 0 ≤ d) (I : Fin m → Fin K) :
                regret adv I ≤ 2 * prm.gamma * m + m * (K * prm.betaP) + A + (c + d * ∑ j, Real.exp (prm.betaP *
                    (cumReward adv I j m - (exp3PState K prm (history adv I)).2 j))) := by
              clear path_prob adv_mgf exp3P_regret_weights exp3P_regret_prob exp3P_regret_one exp3P_regret_pot exp3P_regret_state
              have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
              have hK0 : (0 : ℝ) < K := Nat.cast_pos.2 hK
              have hL : 0 ≤ Real.log K := Real.log_nonneg (Nat.one_le_cast.2 hK)
              have hγ : prm.gamma ≤ 1 := (le_mul_of_one_le_left hγ0.le one_le_two).trans hγ1
              have hcum : ∀ i, cumReward adv I i m = ∑ r : Fin m, reward adv I r i := fun i => by
                rw [cumReward, Finset.filter_true_of_mem (fun r _ => r.isLt)]
              have hpos : ∀ (f : Fin K → ℝ) i, Real.exp (f i) ≤ ∑ j, Real.exp (f j) := fun f i =>
                Finset.single_le_sum (f := fun j => Real.exp (f j)) (fun j _ => (Real.exp_pos _).le)
                  (Finset.mem_univ i)
              obtain ⟨hG, hpot⟩ := exp3P_regret_pots K hK prm hη.le hγ0 hγ hb.le hc (history adv I)
                (fun o ho => by
                  obtain ⟨r, rfl⟩ := List.mem_ofFn.1 ho
                  exact hadv _ _)
              have hsum : ((history adv I).map Prod.snd).sum = ∑ r : Fin m, reward adv I r (I r) := by
                rw [history, List.map_ofFn, List.sum_ofFn]
                rfl
              have hlen : (history adv I).length = m := List.length_ofFn
              rw [hsum, hlen] at hpot
              rw [regret, sub_le_iff_le_add]
              refine ciSup_le (fun i => ?_)
              have hi := exp3P_regret_le K m adv hadv I i
              rw [← hcum i] at hi ⊢
              generalize (exp3PState K prm (history adv I)).2 = G at hG hpot
              have hlog : ∀ j, prm.eta * G j ≤ Real.log (∑ k, Real.exp (prm.eta * G k)) := fun j =>
                (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le (hpos (fun k => prm.eta * G k) j))).2
                  (hpos (fun k => prm.eta * G k) j)
              have hX : ∑ j, prm.eta * G j ≤ K * Real.log (∑ k, Real.exp (prm.eta * G k)) := by
                refine (Finset.sum_le_card_nsmul Finset.univ _ _ (fun j _ => hlog j)).trans_eq ?_
                rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have hE := hpos (fun j => prm.betaP * (cumReward adv I j m - G j)) i
              have hcl := (mul_nonneg hη.le (hG i)).trans (hlog i)
              have hc0 : 0 ≤ c := nonneg_of_mul_nonneg_right (hL.trans hcd) hb
              exact exp3P_regret_sc prm.eta prm.gamma (1 + prm.betaP) K _ _ _ _ A _ (G i) _ m _ hη hγ0.le hγ1
                hL hpot (mul_nonneg hη.le (add_nonneg zero_le_one hb.le)) hX ((le_div_iff₀ hK0).1 hc) hcl hA
                (hlog i) hi (add_nonneg hc0 (mul_nonneg hd0 ((Real.exp_pos _).le.trans hE)))
                (exp3P_regret_dev prm.betaP K _ c d _ _ hK0 (Real.exp_log hK0) hb hcd hd hE)
            have exp3P_regret_expect (ι κ : Type) [Fintype ι] [Fintype κ] (P R : ι → ℝ) (Z : ι → κ → ℝ) (c d : ℝ) (hd : 0 ≤ d) (hP : ∀ I, 0 ≤ P I) (hP1 : ∑ I, P I = 1) (hR : ∀ I, R I ≤ c + d * ∑ j, Z I j) (hZ : ∀ j, ∑ I, P I * Z I j ≤ 1) :
                ∑ I, P I * R I ≤ c + d * Fintype.card κ := by
              clear path_prob adv_mgf exp3P_regret_weights exp3P_regret_prob exp3P_regret_one exp3P_regret_pot exp3P_regret_pots exp3P_regret_state exp3P_regret_sc exp3P_regret_dev exp3P_regret_le exp3P_regret_path
              have h1 : ∑ I, P I * R I ≤ ∑ I, (P I * c + d * ∑ j, P I * Z I j) :=
                Finset.sum_le_sum fun I _ => (mul_le_mul_of_nonneg_left (hR I) (hP I)).trans_eq (by
                  rw [mul_add, mul_left_comm, Finset.mul_sum])
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, hP1, one_mul, ← Finset.mul_sum,
                Finset.sum_comm] at h1
              refine h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left
                ((Finset.sum_le_card_nsmul Finset.univ _ 1 (fun j _ => hZ j)).trans_eq ?_) hd) c)
              rw [Finset.card_univ, nsmul_eq_mul, mul_one]
            have exp3P_regret_triv (K m : ℕ) (hK : 0 < K) (adv : Adversary K) (hadv : adv.IsBounded) (P : (Fin m → Fin K) → ℝ) (hP : ∀ I, 0 ≤ P I) (hP1 : ∑ I, P I = 1) :
                ∑ I, P I * regret adv I ≤ m := by
              clear path_prob adv_mgf exp3P_regret_weights exp3P_regret_prob exp3P_regret_one exp3P_regret_pot exp3P_regret_pots exp3P_regret_state exp3P_regret_sc exp3P_regret_dev exp3P_regret_path exp3P_regret_expect
              have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
              have h1 : ∀ I : Fin m → Fin K, regret adv I ≤ m := fun I => by
                have h2 : 0 ≤ ∑ r : Fin m, reward adv I r (I r) :=
                  Finset.sum_nonneg (fun r _ => (hadv ((List.ofFn I).take r) (I r)).1)
                rw [regret]
                exact (sub_le_self _ h2).trans (ciSup_le (exp3P_regret_le K m adv hadv I))
              refine (Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (h1 I) (hP I)).trans_eq ?_
              rw [← Finset.sum_mul, hP1, one_mul]
            have exp3P_regret_main (K m : ℕ) (hK : 0 < K) (prm : Exp3PParams) (hη : 0 < prm.eta) (hγ0 : 0 < prm.gamma) (hγ1 : 2 * prm.gamma ≤ 1) (hb : 0 < prm.betaP) (hb1 : prm.betaP ≤ 1) (hc : prm.eta * (1 + prm.betaP) ≤ prm.gamma / K) (adv : Adversary K) (hadv : adv.IsBounded) (A B : ℝ) (hA : Real.log K ≤ prm.eta * A) (hB : Real.log K + 1 ≤ prm.betaP * B) (hP : ∀ I : Fin m → Fin K, 0 ≤ pathProb (exp3P K prm) adv I) (hP1 : ∑ I : Fin m → Fin K, pathProb (exp3P K prm) adv I = 1) :
                ∑ I : Fin m → Fin K, pathProb (exp3P K prm) adv I * regret adv I ≤
                  2 * prm.gamma * m + m * (K * prm.betaP) + A + B := by
              clear path_prob exp3P_regret_weights exp3P_regret_one exp3P_regret_pot exp3P_regret_pots exp3P_regret_sc exp3P_regret_dev exp3P_regret_le exp3P_regret_triv
              have hK0 : (0 : ℝ) < K := Nat.cast_pos.2 hK
              have hpr := fun h => (exp3P_regret_prob K hK prm hγ0
                ((le_mul_of_one_le_left hγ0.le one_le_two).trans hγ1) h).2.1
              have hd0 : 0 ≤ 1 / prm.betaP / K := div_nonneg (one_div_pos.2 hb).le hK0.le
              have hcd : Real.log K ≤ prm.betaP * (B - 1 / prm.betaP) := by
                rw [mul_sub, mul_one_div_cancel hb.ne']
                exact le_sub_iff_add_le.2 hB
              have hd : prm.betaP * (1 / prm.betaP / K) = 1 / K := by
                rw [← mul_div_assoc, mul_one_div_cancel hb.ne']
              refine (exp3P_regret_expect _ (Fin K) _ _ _ _ _ hd0 hP hP1
                (fun I => (exp3P_regret_path K m hK prm hη hγ0 hγ1 hb hc adv hadv A _ _ hA hcd hd hd0
                  I).trans_eq (add_assoc _ _ _).symm) (fun j => ?_)).trans_eq ?_
              · refine le_of_eq_of_le (Finset.sum_congr rfl (fun I _ => ?_)) (adv_mgf K m (exp3P K prm)
                  (fun h => (hpr h).1) (fun h => (hpr h).2) adv hadv prm.betaP hb.le hb1 j m le_rfl)
                rw [exp3P_regret_state K m prm adv I j, ← sub_sub, mul_sub, pow_two, mul_assoc]
              · rw [Fintype.card_fin, div_mul_cancel₀ _ hK0.ne', add_assoc, sub_add_cancel]
            have exp3P_regret_sq (a N R c q : ℝ) (ha : 0 < a) (hN : 0 < N) (hc : 0 ≤ c) (hq : c * c = q) (h : N * a ≤ q * R) :
                0 < Real.sqrt (a / N) ∧
                  Real.sqrt (a / N) * (N * Real.sqrt (a / N)) = a ∧
                  N * Real.sqrt (a / N) ≤ c * Real.sqrt R := by
              clear path_prob adv_mgf exp3P_regret_weights exp3P_regret_prob exp3P_regret_one exp3P_regret_pot exp3P_regret_pots exp3P_regret_state exp3P_regret_sc exp3P_regret_dev exp3P_regret_le exp3P_regret_path exp3P_regret_expect exp3P_regret_triv exp3P_regret_main
              have h1 : Real.sqrt (a / N) * (N * Real.sqrt (a / N)) = a := by
                rw [mul_left_comm, Real.mul_self_sqrt (div_pos ha hN).le, mul_div_cancel₀ _ hN.ne']
              have h2 := Real.le_sqrt_of_sq_le (x := N * Real.sqrt (a / N)) (y := q * R) (by
                rw [pow_two, mul_assoc, h1]
                exact h)
              rw [← hq, Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc] at h2
              exact ⟨Real.sqrt_pos.2 (div_pos ha hN), h1, h2⟩
            have exp3P_regret_ar (α β k m w t b L l S : ℝ) (hα : α * (1 + 1 / 10) ≤ β) (hα0 : 0 ≤ α) (hα1 : 1 ≤ 2 * α) (hβ : 2 * β ≤ 5) (hk : 1 ≤ k) (hm : 0 < m) (hw : 0 < w) (hw1 : w * (m * k * w) = L) (hw2 : m * k * w ≤ S) (ht1 : t * (m * k * t) = 4 * l) (ht2 : m * k * t ≤ S) (hL : 0 ≤ L) (hl0 : 0 ≤ l) (hLl : L ≤ l) (hl : 1 - 2⁻¹ ≤ l) (hb : b = min 1 t) :
                (t ≤ 1 / 10 → 2 * (β * (k * w)) ≤ 1 → b = t ∧ α * w * (1 + t) ≤ β * (k * w) / k ∧
                  L ≤ α * w * (2 * (m * k * w)) ∧ L + 1 ≤ t * (m * k * t) ∧
                  2 * (β * (k * w)) * m + m * (k * t) + 2 * (m * k * w) + m * k * t ≤ 10 * S) ∧
                ((1 / 10 < t ∨ 1 < 2 * (β * (k * w))) → m ≤ 10 * S) := by
              clear path_prob adv_mgf exp3P_regret_weights exp3P_regret_prob exp3P_regret_one exp3P_regret_pot exp3P_regret_pots exp3P_regret_state exp3P_regret_sc exp3P_regret_dev exp3P_regret_le exp3P_regret_path exp3P_regret_expect exp3P_regret_triv exp3P_regret_main exp3P_regret_sq
              have hk0 : 0 < k := zero_lt_one.trans_le hk
              have h1o : (1 : ℝ) / 10 ≤ 1 := by norm_num
              have h10 : (0 : ℝ) < 10 := by norm_num
              have h5 : (5 : ℝ) ≤ 10 := by norm_num
              have hmk : m ≤ m * k := le_mul_of_one_le_right hm.le hk
              have hu : 0 ≤ m * k * w := (mul_pos (hm.trans_le hmk) hw).le
              have hu2 := mul_le_mul_of_nonneg_right hβ hu
              refine ⟨fun h1 h2 => ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
              · exact hb.trans (min_eq_right (h1.trans h1o))
              · rw [mul_left_comm, mul_div_cancel_left₀ _ hk0.ne', mul_assoc, mul_left_comm, mul_comm β]
                exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (add_le_add_right h1 1)
                  hα0).trans hα) hw.le
              · rw [mul_mul_mul_comm, hw1, mul_comm α]
                exact le_mul_of_one_le_left hL hα1
              · rw [ht1]; linear_combination hLl + 2 * hl + hl0
              · have e : 2 * (β * (k * w)) * m = 2 * β * (m * k * w) := by
                  rw [← mul_assoc 2, mul_comm _ m, mul_left_comm, mul_assoc m]
                rw [e, ← mul_assoc m]
                generalize m * k * w = u at hu2 hw2 hu
                generalize m * k * t = T at ht2
                linear_combination hu2 + 8 * hw2 + 2 * ht2 + hu
              · rintro (h | h)
                · have h3 := le_mul_of_one_le_right (hm.le.trans hmk) ((div_lt_iff₀' h10).1 h).le
                  rw [mul_left_comm] at h3
                  exact (hmk.trans h3).trans (mul_le_mul_of_nonneg_left ht2 h10.le)
                · have h3 := le_mul_of_one_le_right hm.le h.le
                  rw [← mul_assoc 2, mul_left_comm, ← mul_assoc m] at h3
                  refine (h3.trans hu2).trans (mul_le_mul h5 hw2 hu h10.le)
            intro K n m hK hKn hm hmn adv hadv
            clear adv_mgf exp3P_regret_weights exp3P_regret_one exp3P_regret_pot exp3P_regret_pots exp3P_regret_state exp3P_regret_sc exp3P_regret_dev exp3P_regret_le exp3P_regret_path exp3P_regret_expect
            have hK' : 0 < K := Nat.zero_lt_of_lt hK
            have hK1 : (1 : ℝ) < K := Nat.one_lt_cast.2 hK
            have hK0 : (0 : ℝ) < K := Nat.cast_pos.2 hK'
            have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
            have hKn' : (K : ℝ) ≤ n := Nat.cast_le.2 hKn
            have hmn' : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
            have hn0 : (0 : ℝ) < n := hK0.trans_le hKn'
            have hN : (0 : ℝ) < m * K := mul_pos hm0 hK0
            have hL : 0 < Real.log K := Real.log_pos hK1
            have hLl : Real.log K ≤ Real.log n := Real.log_le_log hK0 hKn'
            have hl2 : 1 - 2⁻¹ ≤ Real.log n := ((Real.one_sub_inv_le_log_of_pos
              two_pos).trans (Real.log_le_log two_pos (Nat.ofNat_le_cast.2 hK))).trans hLl
            have hl0 := hL.trans_le hLl
            have hR := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmn' hK0.le) hl0.le
            have h4 : (m : ℝ) * K * (4 * Real.log n) ≤ 4 * (n * K * Real.log n) :=
              (mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left hR four_pos.le)
            have h41 : (1 : ℝ) ≤ 4 := by norm_num
            have h22 : (2 : ℝ) * 2 = 4 := (two_mul 2).trans two_add_two_eq_four
            obtain ⟨hw, hw1, hw2⟩ := exp3P_regret_sq _ _ _ 2 4 hL hN two_pos.le h22
              ((mul_le_mul_of_nonneg_left (hLl.trans (le_mul_of_one_le_left hl0.le h41))
                hN.le).trans h4)
            obtain ⟨ht, ht1, ht2⟩ := exp3P_regret_sq _ _ _ 2 4 (mul_pos four_pos hl0) hN two_pos.le h22 h4
            have hη : (exp3PTuned K m (K / (n : ℝ) ^ 4)).eta = 0.95 * Real.sqrt (Real.log K / (m * K)) := rfl
            have hγ : (exp3PTuned K m (K / (n : ℝ) ^ 4)).gamma =
                min 1 (1.05 * (K * Real.sqrt (Real.log K / (m * K)))) := by
              refine congrArg (min 1) (congrArg (1.05 * ·) ?_)
              rw [← mul_div_mul_right _ _ hK0.ne', mul_right_comm, mul_div_assoc,
                Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hK0.le]
            have hb : (exp3PTuned K m (K / (n : ℝ) ^ 4)).betaP =
                min 1 (Real.sqrt (4 * Real.log n / (m * K))) := by
              refine congrArg (min 1) (congrArg Real.sqrt (congrArg (· / (m * K : ℝ)) ?_))
              rw [div_div_cancel₀ hK0.ne', Real.log_pow, Nat.cast_ofNat]
            generalize exp3PTuned K m (K / (n : ℝ) ^ 4) = prm at hη hγ hb
            generalize Real.sqrt (Real.log K / (m * K)) = w at hw hw1 hw2 hη hγ
            generalize Real.sqrt (4 * Real.log n / (m * K)) = t at ht ht1 ht2 hb
            have h95 : (0 : ℝ) < 0.95 := by norm_num
            have h100 : 100 * Real.sqrt ((n : ℝ) * K * Real.log n) =
                10 * (10 * Real.sqrt ((n : ℝ) * K * Real.log n)) := by ring
            rw [h100]
            have hs := mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 10) (Real.sqrt_nonneg ((n : ℝ) * K * Real.log n))
            generalize 10 * Real.sqrt ((n : ℝ) * K * Real.log n) = S at hs ⊢
            obtain ⟨hmain, htriv⟩ := exp3P_regret_ar 0.95 1.05 K m w t _ _ _ S (by norm_num)
              h95.le (by norm_num) (by norm_num) hK1.le hm0 hw hw1 (hw2.trans hs) ht1 (ht2.trans hs) hL.le hl0.le
              hLl hl2 hb
            have hKw := mul_pos (by norm_num : (0 : ℝ) < 1.05) (mul_pos hK0 hw)
            have hγ0 : 0 < prm.gamma := (lt_min zero_lt_one hKw).trans_eq hγ.symm
            have hγ1 : prm.gamma ≤ 1 := hγ.trans_le (min_le_left _ _)
            have hpr := fun h => (exp3P_regret_prob K hK' prm hγ0 hγ1 h).2.1
            obtain ⟨hP, hP1⟩ := path_prob K m (exp3P K prm) (fun h i => ((hpr h).1 i).le)
              (fun h => (hpr h).2) adv
            by_cases h1 : t ≤ 1 / 10
            · by_cases h2 : 2 * (1.05 * (K * w)) ≤ 1
              · obtain ⟨hbe, hc, hA, hB, hfin⟩ := hmain h1 h2
                have hγe := hγ.trans (min_eq_right ((le_mul_of_one_le_left hKw.le one_le_two).trans h2))
                rw [← hγe] at h2 hc hfin
                rw [← hbe] at hc hB hfin ht
                rw [← hη] at hc hA
                exact (exp3P_regret_main K m hK' prm ((mul_pos h95 hw).trans_eq hη.symm) hγ0 h2 ht
                  (hb.trans_le (min_le_left _ _)) hc adv hadv _ _ hA hB hP hP1).trans hfin
              · exact (exp3P_regret_triv K m hK' adv hadv _ hP hP1).trans (htriv (.inr (not_le.1 h2)))
            · exact (exp3P_regret_triv K m hK' adv hadv _ hP hP1).trans (htriv (.inl (not_le.1 h1)))
          have adv_post_filter (k τ : ℕ) (f : Fin (k + 1) → ℝ) :
              ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 1) => τ + 1 ≤ (r : ℕ)), f r =
                ∑ r ∈ Finset.univ.filter (fun r : Fin k => τ ≤ (r : ℕ)), f r.succ := by
            rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ,
              if_neg (show ¬ τ + 1 ≤ ((0 : Fin (k + 1)) : ℕ) from Nat.not_succ_le_zero τ), zero_add]
            exact Finset.sum_congr rfl (fun r _ => if_congr Nat.succ_le_succ_iff rfl rfl)
          have adv_post_cons (K k τ : ℕ) (adv : Adversary K) (a : Fin K) (I : Fin k → Fin K) :
              regretFrom adv (Fin.cons a I : Fin (k + 1) → Fin K) (τ + 1) =
                regretFrom (fun l => adv (a :: l)) I τ := by
            unfold regretFrom
            refine congrArg₂ _ (congrArg _ (funext fun i => ?_)) ?_
            · rw [adv_post_filter]
              exact Finset.sum_congr rfl (fun r _ => path_prob_reward K k adv a I r i)
            · rw [adv_post_filter]
              exact Finset.sum_congr rfl (fun r _ => path_prob_reward K k adv a I r (I r))
          have adv_post_zero (K k : ℕ) (adv : Adversary K) (I : Fin k → Fin K) :
              regretFrom adv I 0 = regret adv I := by
            have h : Finset.univ.filter (fun r : Fin k => 0 ≤ (r : ℕ)) = Finset.univ :=
              Finset.filter_true_of_mem (fun r _ => Nat.zero_le _)
            unfold regretFrom regret
            rw [h]
          have adv_post_empty (K : ℕ) (adv : Adversary K) (I : Fin 0 → Fin K) (τ : ℕ) :
              regretFrom adv I τ = 0 := by
            unfold regretFrom
            rw [Finset.eq_empty_of_isEmpty (Finset.univ.filter (fun r : Fin 0 => τ ≤ (r : ℕ)))]
            exact (congrArg (· - (0 : ℝ)) Real.iSup_const_zero).trans (sub_zero 0)
          have adv_post_snoc (K n : ℕ) (β : ℝ) (h l : History K) (x : Fin K × ℝ) :
              saoState K n β (h ++ (l ++ [x])) = saoStep K β (saoState K n β (h ++ l)) x := by
            unfold saoState
            rw [← List.append_assoc, List.foldl_append (l := h ++ l)]
            rfl
          have adv_post_frozen (K n : ℕ) (β : ℝ) (h h' : History K)
              (hτ : (saoState K n β h).tau0 ≠ none) :
              saoState K n β (h ++ h') = saoState K n β h := by
            induction h' using List.reverseRecOn with
            | nil => rw [List.append_nil]
            | append_singleton l x ih => rw [adv_post_snoc, ih, path_est_frozen K β _ x hτ]
          have adv_post_late (K n : ℕ) (hK : 2 ≤ K) (β : ℝ) (h h' : History K)
              (h0 : (saoState K n β h).tau0 = none) : (saoState K n β (h ++ h')).tau0 = none ∨
                h.length + 1 ≤ (saoState K n β (h ++ h')).t := by
            induction h' using List.reverseRecOn with
            | nil =>
              rw [List.append_nil]
              exact Or.inl h0
            | append_singleton l x ih =>
              rw [adv_post_snoc]
              by_cases hs : (saoState K n β (h ++ l)).tau0 = none
              · refine Or.inr ?_
                rw [(path_est_step K β _ x.1 x.2 hs).1, (sao_inv K n hK β _ _ rfl).2.2.1 hs,
                  List.length_append]
                exact Nat.succ_le_succ (Nat.le_add_right _ _)
              · rw [path_est_frozen K β _ x hs]
                exact ih
          have adv_post_core (K : ℕ) (C : ℝ) (hC : 0 ≤ C) (k : ℕ) :
              ∀ (π : Policy K) (T : History K → ℕ) (adv : Adversary K), adv.IsBounded →
              (∀ h i, 0 ≤ π h i) → (∀ h, ∑ i, π h i = 1) →
              (∀ (h : History K) (m : ℕ), 1 ≤ m → h.length + m = k → (∀ h', T (h ++ h') = h.length) →
                ∀ adv : Adversary K, adv.IsBounded →
                ∑ I : Fin m → Fin K, pathProb (fun h' => π (h ++ h')) adv I * regret adv I ≤ C) →
              (∀ h : History K, h.length < k → (∀ h', h.length ≤ T (h ++ h')) →
                (∀ h', T (h ++ h') = h.length) ∨ (∀ h', h.length + 1 ≤ T (h ++ h'))) →
              ∑ I : Fin k → Fin K, pathProb π adv I * regretFrom adv I (T (history adv I)) ≤ C := by
            induction k with
            | zero =>
              intro π T adv _ _ _ _ _
              refine le_trans (le_of_eq (Finset.sum_eq_zero (fun I _ => ?_))) hC
              rw [adv_post_empty, mul_zero]
            | succ k ih =>
              intro π T adv hadv p0 p1 H S
              rcases S [] (Nat.succ_pos k) (fun _ => Nat.zero_le _) with h | h
              · refine le_trans (le_of_eq (Finset.sum_congr rfl (fun I _ => ?_)))
                  (H [] (k + 1) (Nat.succ_pos k) (Nat.zero_add _) h adv hadv)
                have e : T (history adv I) = 0 := h _
                rw [e, adv_post_zero]
                rfl
              · rw [path_prob_sum]
                refine le_trans (Finset.sum_le_sum (g := fun a => π [] a * C) (fun a _ => ?_))
                  (le_of_eq (by rw [← Finset.sum_mul, p1, one_mul]))
                have ih' := ih (fun h => π ((a, adv [] a) :: h)) (fun h => T ((a, adv [] a) :: h) - 1)
                  (fun l => adv (a :: l)) (fun l i => hadv _ _) (fun h i => p0 _ _) (fun h => p1 _)
                  (fun g m hm hl ht adv' hadv' => H ((a, adv [] a) :: g) m hm
                    ((Nat.succ_add _ _).trans (congrArg Nat.succ hl))
                    (fun h' => Nat.eq_add_of_sub_eq (h _) (ht h')) adv' hadv')
                  (fun g hg hge => (S ((a, adv [] a) :: g) (Nat.succ_lt_succ hg)
                    (fun h' => Nat.add_le_of_le_sub (h _) (hge h'))).imp
                    (fun e h' => Nat.sub_eq_of_eq_add (e h')) (fun e h' => Nat.le_sub_of_add_le (e h')))
                refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ih' (p0 [] a))
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun I _ => ?_)
                rw [path_prob_cons, path_prob_history, mul_assoc, ← adv_post_cons]
                exact congrArg (fun t => _ * (_ * regretFrom adv (Fin.cons a I : Fin (k + 1) → Fin K) t))
                  (Nat.sub_add_cancel (h _)).symm
          have adv_post (K n : ℕ) (hK : 2 ≤ K) (hKn : K ≤ n) (adv : Adversary K) (hadv : adv.IsBounded) :
              ∑ I : Fin n → Fin K, pathProb (sao K n ((n : ℝ) ^ 4)) adv I *
                regretFrom adv I ((saoState K n ((n : ℝ) ^ 4) (history adv I)).tau0.getD n) ≤
                100 * Real.sqrt ((n : ℝ) * K * Real.log n) := by
            have hE := exp3P_regret K n
            have hC : 0 ≤ 100 * Real.sqrt ((n : ℝ) * K * Real.log n) :=
              mul_nonneg (Nat.cast_nonneg 100) (Real.sqrt_nonneg _)
            revert hE hC
            generalize 100 * Real.sqrt ((n : ℝ) * K * Real.log n) = C
            generalize (n : ℝ) ^ 4 = β
            intro hE hC
            refine adv_post_core K C hC n (sao K n β) (fun h => (saoState K n β h).tau0.getD n) adv hadv
              (fun h i => ((sao_prob K n hK β h).1 i).le) (fun h => (sao_prob K n hK β h).2) ?_ ?_
            · intro h m hm hl ht adv' hadv'
              have ht0 := ht []
              rw [List.append_nil] at ht0
              have hs : (saoState K n β h).tau0 = some h.length := by
                cases hs : (saoState K n β h).tau0 with
                | none =>
                  rw [hs, Option.getD_none] at ht0
                  rw [ht0] at hl
                  exact absurd (Nat.add_eq_left.mp hl) (Nat.ne_of_gt hm)
                | some τ =>
                  rw [hs, Option.getD_some] at ht0
                  rw [ht0]
              have hpol : (fun h' => sao K n β (h ++ h')) = exp3P K (exp3PTuned K m (K / β)) := by
                funext h'
                have hm : n - h.length = m := Nat.sub_eq_of_eq_add' hl.symm
                unfold sao
                rw [adv_post_frozen K n _ h h' (by rw [hs]; exact Option.some_ne_none _), hs]
                dsimp only
                rw [hm, List.drop_left]
              rw [hpol]
              exact hE m hK hKn hm (hl ▸ Nat.le_add_left _ _) adv' hadv'
            · intro h hlt hge
              cases hs : (saoState K n β h).tau0 with
              | none =>
                refine Or.inr (fun h' => ?_)
                cases hs' : (saoState K n β (h ++ h')).tau0 with
                | none => exact hlt
                | some τ =>
                  rw [Option.getD_some, ((sao_inv K n hK β _ _ rfl).2.2.2.1 τ hs').1]
                  refine (adv_post_late K n hK β h h' hs).resolve_left (fun e => ?_)
                  rw [hs'] at e
                  cases e
              | some τ =>
                refine Or.inl (fun h' => ?_)
                have e := adv_post_frozen K n β h h' (by rw [hs]; exact Option.some_ne_none _)
                refine le_antisymm ?_ (hge h')
                rw [e, hs, Option.getD_some, ((sao_inv K n hK β h _ rfl).2.2.2.1 τ hs).1]
                exact (sao_inv K n hK β h _ rfl).2.1
          have adv_conc : ∀ (K n : ℕ) (hK : 2 ≤ K) (hKn : K ≤ n) (adv : Adversary K) (hadv : adv.IsBounded),
              ∑ I : Fin n → Fin K, pathProb (sao K n ((n : ℝ) ^ 4)) adv I *
                Set.indicator {I : Fin n → Fin K | ∃ (j : Fin K) (r : ℕ), 1 ≤ r ∧ r ≤ n ∧
                  (saoState K n ((n : ℝ) ^ 4) ((history adv I).take r)).tau0 = none ∧
                  (r : ℝ) * width K ((n : ℝ) ^ 4)
                      (min ((saoState K n ((n : ℝ) ^ 4) ((history adv I).take r)).tau j) r : ℕ) <
                    cumReward adv I j r - estReward (sao K n ((n : ℝ) ^ 4)) adv I j r}
                  (fun _ => (1 : ℝ)) I ≤ 1 / (n : ℝ) := by
            clear path_est_filter path_est_notmem path_est_sum path_est_card path_est_frozen path_est_step path_est_gen path_prob_reward path_prob_history path_prob_cons path_prob_sum path_prob_total path_tower exp3P_regret adv_post_filter adv_post_cons adv_post_zero adv_post_empty adv_post_snoc adv_post_frozen adv_post_late adv_post_core adv_post
            have adv_conc_mono (K n : ℕ) (hK : 2 ≤ K) (β : ℝ) (adv : Adversary K) (I : Fin n → Fin K) (r : ℕ) (hr : r ≤ n) (h0 : (saoState K n β ((history adv I).take r)).tau0 = none) (j : Fin K) (k : ℕ) (hk : j ∉ (saoState K n β ((history adv I).take k)).active) (m : ℕ) (hkm : k ≤ m) (hm : m ≤ r) :
                j ∉ (saoState K n β ((history adv I).take m)).active ∧
                (saoState K n β ((history adv I).take m)).tau j =
                  (saoState K n β ((history adv I).take k)).tau j ∧
                (saoState K n β ((history adv I).take m)).q j =
                  (saoState K n β ((history adv I).take k)).q j := by
              clear sao_prob path_prob adv_mgf
              obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
              clear hkm
              induction d with
              | zero => exact ⟨hk, rfl, rfl⟩
              | succ d ih =>
                obtain ⟨h1, h2, h3⟩ := ih (Nat.le_of_succ_le hm)
                have hst := path_step K n β adv I ⟨k + d, Nat.lt_of_lt_of_le hm hr⟩
                have hn := ((path_est K n hK β adv I r hr h0).1 (k + d) (Nat.le_of_succ_le hm)).1
                have hne := (sao_inv K n hK β _ _ (rfl : saoState K n β ((history adv I).take (k + d)) = _)).1
                obtain ⟨_, _, _, _, hsub, _, hkeep, _⟩ := sao_step K β _ _ _ hn hne _ hst
                have h4 := hkeep j (Or.inl h1)
                exact ⟨fun h => h1 (hsub h), h4.1.trans h2, h4.2.trans h3⟩
            have adv_conc_tau (K n : ℕ) (hK : 2 ≤ K) (β : ℝ) (adv : Adversary K) (I : Fin n → Fin K) (r : ℕ) (hr : r ≤ n) (hr1 : 1 ≤ r) (j : Fin K) :
                1 ≤ min ((saoState K n β ((history adv I).take r)).tau j) r ∧
                (j ∉ (saoState K n β ((history adv I).take r)).active →
                  min ((saoState K n β ((history adv I).take r)).tau j) r =
                    (saoState K n β ((history adv I).take r)).tau j) := by
              clear sao_step sao_prob path_step path_est path_prob adv_mgf adv_conc_mono
              have hi := sao_inv K n hK β _ _ (rfl : saoState K n β ((history adv I).take r) = _)
              obtain ⟨_, hlen, _, _, hact, hina, _⟩ := hi
              have hl : ((history adv I).take r).length ≤ r := List.length_take_le _ _
              by_cases h : j ∈ (saoState K n β ((history adv I).take r)).active
              · have h1 := (hact j h).1
                refine ⟨?_, fun h' => absurd h h'⟩
                rw [h1]
                exact le_min (hr1.trans hr) hr1
              · have h1 := (hina j h).1
                have h2 := (hina j h).2.1
                exact ⟨le_min h1 hr1, fun _ => min_eq_left (h2.trans (hlen.trans hl))⟩
            have adv_conc_cast (a b : ℕ) (h : a ≤ b) :
                (a : ℝ) ≤ b := by
              clear sao_step sao_inv sao_prob path_step path_est path_prob adv_mgf adv_conc_mono adv_conc_tau
              exact Nat.cast_le.mpr h
            have adv_conc_sc (κ r u k p q : ℝ) (hp : p * k = q * u) (hq : 1 / κ ≤ q) (hk : k ≤ r) (hu : 0 ≤ u) (hκ : 0 < κ) (hp0 : 0 < p) :
                u ≤ κ * p * r := by
              clear sao_step sao_inv sao_prob path_step path_est path_prob adv_mgf adv_conc_mono adv_conc_tau adv_conc_cast
              have h := mul_le_mul_of_nonneg_right ((div_le_iff₀' hκ).mp hq) hu
              rw [one_mul, mul_assoc, ← hp, ← mul_assoc] at h
              exact h.trans (mul_le_mul_of_nonneg_left hk (mul_pos hκ hp0).le)
            have adv_conc_inv (K n : ℕ) (hK : 2 ≤ K) (β : ℝ) (adv : Adversary K) (I : Fin n → Fin K) (r : ℕ) (hr : r ≤ n) (hr1 : 1 ≤ r) (h0 : (saoState K n β ((history adv I).take r)).tau0 = none) (j : Fin K) (u : ℕ) (hu : min ((saoState K n β ((history adv I).take r)).tau j) r = u) (k : ℕ) (hk : k < r) :
                1 / probAt (sao K n β) adv I (k + 1) j ≤ (K : ℝ) / u * r := by
              clear sao_step sao_prob path_step path_prob adv_mgf
              have htau := adv_conc_tau K n hK β adv I r hr hr1 j
              have hpe := (path_est K n hK β adv I r hr h0).1 k hk.le
              have hmono := fun h => adv_conc_mono K n hK β adv I r hr h0 j k h r hk.le le_rfl
              obtain ⟨_, _, _, _, hact, hina, _, hpos, _⟩ :=
                sao_inv K n hK β _ _ (rfl : saoState K n β ((history adv I).take k) = _)
              rw [hpe.2.2]
              have ht := hpe.2.1
              rw [hu] at htau
              clear hpe h0
              generalize saoState K n β ((history adv I).take r) = s' at hu htau hmono
              generalize saoState K n β ((history adv I).take k) = s at ht hmono hact hina hpos ⊢
              have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_two hK)
              have hupos : (0 : ℝ) < u := Nat.cast_pos.mpr htau.1
              rw [div_le_iff₀ (hpos j), div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hupos, one_mul,
                mul_right_comm]
              by_cases h : j ∈ s.active
              · exact adv_conc_sc K r u u _ _ rfl (hact j h).2.1
                  (adv_conc_cast u r (hu ▸ min_le_right _ _)) hupos.le hKpos (hpos j)
              · obtain ⟨_, _, hq, _, hp⟩ := hina j h
                have hm := hmono h
                have hut : s.tau j = u := hm.2.1.symm.trans (htau.2 hm.1).symm
                subst ht
                subst hut
                exact adv_conc_sc K r _ _ _ _ ((eq_div_iff (Nat.cast_add_one_ne_zero s.t)).mp hp) hq
                  ((Nat.cast_succ _).symm.trans_le (adv_conc_cast _ _ hk)) hupos.le hKpos (hpos j)
            have adv_conc_lam (y V L : ℝ) (hV : 0 < V) (hL : 0 < L) (h1 : L ≤ y) (h2 : V * L ≤ y * y) :
                ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ ∀ S T : ℝ, y + y ≤ S → T ≤ V →
                  L + lam ^ 2 * T ≤ lam * S := by
              clear sao_step sao_inv sao_prob path_step path_est path_prob adv_mgf adv_conc_mono adv_conc_tau adv_conc_cast adv_conc_sc adv_conc_inv
              rcases le_total y V with h | h
              · obtain ⟨lam, hl0, hl1, hlV⟩ : ∃ lam, 0 ≤ lam ∧ lam ≤ 1 ∧ lam * V = y :=
                  ⟨y / V, div_nonneg (hL.le.trans h1) hV.le, (div_le_one hV).mpr h, div_mul_cancel₀ y hV.ne'⟩
                refine ⟨lam, hl0, hl1, fun S T hS hT => ?_⟩
                have h3 := mul_le_mul_of_nonneg_left hS hl0
                have h4 := mul_le_mul_of_nonneg_left hT (mul_nonneg hl0 hl0)
                rw [mul_assoc lam lam V, hlV] at h4
                have h6 : L ≤ lam * y := by
                  refine le_of_mul_le_mul_left (h2.trans_eq ?_) hV
                  rw [← mul_assoc, mul_comm _ lam, hlV]
                rw [mul_add] at h3
                rw [sq]
                exact (add_le_add h6 h4).trans h3
              · refine ⟨1, zero_le_one, le_rfl, fun S T hS hT => ?_⟩
                rw [one_mul, one_pow, one_mul]
                exact (add_le_add h1 (hT.trans h)).trans hS
            have adv_conc_num (b L r : ℝ) (hb : 0 < b) (hL : 0 < L) (hr : 0 < r) (hbr : 1 ≤ b * r) :
                ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ ∀ S T : ℝ,
                  r * Real.sqrt (4 * (b * L) + 5 * (b * L) ^ 2) < S → T ≤ r * (b * r) →
                  L + lam ^ 2 * T ≤ lam * S := by
              clear sao_step sao_inv sao_prob path_step path_est path_prob adv_mgf adv_conc_mono adv_conc_tau adv_conc_cast adv_conc_sc adv_conc_inv
              have hP := mul_pos hb hL
              have hP2 := sq_nonneg (b * L)
              have hv := Real.mul_self_sqrt (add_nonneg hP.le hP2)
              have h1 := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (a := (b * L) ^ 2) hP.le)
              have h2 := (le_add_of_nonneg_right hP2).trans_eq hv.symm
              generalize Real.sqrt (b * L + (b * L) ^ 2) = v at hv h1 h2
              have h4 := (le_mul_of_one_le_left hL.le hbr).trans_eq (mul_right_comm b r L)
              have h5 := h4.trans (mul_le_mul_of_nonneg_right h1 hr.le)
              rw [mul_comm] at h5
              obtain ⟨lam, hl0, hl1, hl⟩ := adv_conc_lam (r * v) (r * (b * r)) L
                (mul_pos hr (mul_pos hb hr)) hL h5 (by
                  rw [mul_mul_mul_comm r v, mul_comm b r, ← mul_assoc r r b, mul_assoc (r * r)]
                  exact mul_le_mul_of_nonneg_left h2 (mul_self_nonneg r))
              refine ⟨lam, hl0, hl1, fun S T hS hT => hl S T (le_trans ?_ hS.le) hT⟩
              rw [← mul_add]
              refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) hr.le
              generalize b * L = P at hv hP2
              linear_combination 4 * hv + hP2
            have adv_conc_union (ι X : Type) [Fintype ι] [Fintype X] (w : ι → ℝ) (hw : ∀ I, 0 ≤ w I) (F : X → ι → ℝ) (hF : ∀ x, ∑ I, w I * Real.exp (F x I) ≤ 1) (A : Set ι) (L : ℝ) (hA : ∀ I ∈ A, ∃ x, L ≤ F x I) :
                ∑ I, w I * A.indicator (fun _ => (1 : ℝ)) I ≤ Fintype.card X * Real.exp (-L) := by
              clear sao_step sao_inv sao_prob path_step path_est path_prob adv_mgf adv_conc_mono adv_conc_tau adv_conc_cast adv_conc_sc adv_conc_inv adv_conc_lam adv_conc_num
              have h1 : ∀ I, w I * A.indicator (fun _ => (1 : ℝ)) I ≤
                  (∑ x, w I * Real.exp (F x I)) * Real.exp (-L) := by
                intro I
                rw [← Finset.mul_sum, mul_assoc]
                refine mul_le_mul_of_nonneg_left ?_ (hw I)
                have h0 : ∀ x ∈ Finset.univ, 0 ≤ Real.exp (F x I) := fun x _ => (Real.exp_pos _).le
                by_cases hI : I ∈ A
                · obtain ⟨x, hx⟩ := hA I hI
                  rw [Set.indicator_of_mem hI, Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos L)]
                  exact (Real.exp_le_exp.mpr hx).trans (Finset.single_le_sum h0 (Finset.mem_univ x))
                · rw [Set.indicator_of_notMem hI]
                  exact mul_nonneg (Finset.sum_nonneg h0) (Real.exp_pos _).le
              refine (Finset.sum_le_sum fun I _ => h1 I).trans ?_
              rw [← Finset.sum_mul, Finset.sum_comm]
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              refine (Finset.sum_le_card_nsmul _ _ 1 fun x _ => hF x).trans_eq ?_
              rw [nsmul_eq_mul, mul_one, Finset.card_univ]
            have adv_conc_sum (n r : ℕ) (f : Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c) (h : ∀ k : ℕ, k < r → ∀ hk : k < n, f ⟨k, hk⟩ ≤ c) :
                ∑ k ∈ Finset.univ.filter (fun k : Fin n => (k : ℕ) < r), f k ≤ r * c := by
              clear sao_step sao_inv sao_prob path_step path_est path_prob adv_mgf adv_conc_mono adv_conc_tau adv_conc_sc adv_conc_inv adv_conc_lam adv_conc_num adv_conc_union
              refine (Finset.sum_le_card_nsmul _ _ c fun (k : Fin n) hk =>
                h k.val (Finset.mem_filter.mp hk).2 k.isLt).trans ?_
              rw [nsmul_eq_mul, Fin.card_filter_val_lt]
              exact mul_le_mul_of_nonneg_right (adv_conc_cast _ _ (min_le_right n r)) hc
            have adv_conc_width (K r u : ℕ) (hK : 2 ≤ K) (L : ℝ) (β : ℝ) (hL : Real.log β = L) (hL0 : 0 < L) :
                ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ (1 ≤ u → u ≤ r → ∀ S T : ℝ, r * width K β u < S →
                  T ≤ r * ((K : ℝ) / u * r) → L + lam ^ 2 * T ≤ lam * S) := by
              clear sao_step sao_inv sao_prob path_step path_est path_prob adv_mgf adv_conc_mono adv_conc_tau adv_conc_sc adv_conc_inv adv_conc_lam adv_conc_union adv_conc_sum
              by_cases h : 1 ≤ u ∧ u ≤ r
              · have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_two hK)
                have hupos : (0 : ℝ) < u := Nat.cast_pos.mpr h.1
                have hur : (u : ℝ) ≤ r := adv_conc_cast u r h.2
                have hr := hupos.trans_le hur
                obtain ⟨lam, h0, h1, h2⟩ := adv_conc_num ((K : ℝ) / u) L r (div_pos hKpos hupos) hL0 hr (by
                  rw [div_mul_eq_mul_div, one_le_div hupos]
                  rw [← Nat.cast_mul]
                  exact adv_conc_cast _ _ (h.2.trans (Nat.le_mul_of_pos_left r (Nat.lt_of_succ_lt hK))))
                refine ⟨lam, h0, h1, fun _ _ S T hS => h2 S T ?_⟩
                rwa [width, hL, mul_div_right_comm, mul_div_assoc, mul_div_right_comm (K : ℝ), mul_assoc] at hS
              · exact ⟨0, le_rfl, zero_le_one, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
            intro K n hK hKn adv hadv
            clear sao_step sao_inv path_step path_est adv_conc_mono adv_conc_sc adv_conc_lam adv_conc_num
            have hπ := sao_prob K n hK ((n : ℝ) ^ 4)
            have hpp := path_prob K n _ (fun h i => ((hπ h).1 i).le) (fun h => (hπ h).2) adv
            have hn1 : 1 < n := Nat.lt_of_lt_of_le hK hKn
            have hn : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn1
            have hn0 : (0 : ℝ) < n := zero_lt_one.trans hn
            choose lam hl0 hl1 hlam using fun r u : ℕ => adv_conc_width K r u hK _ ((n : ℝ) ^ 4) rfl
              (Real.log_pos (one_lt_pow₀ hn four_ne_zero))
            refine (adv_conc_union _ (Fin K × Fin n × Fin n) _ hpp.1 _ (fun x =>
              adv_mgf K n _ (fun h => (hπ h).1) (fun h => (hπ h).2) adv hadv
                (lam (x.2.1 + 1) (x.2.2 + 1)) (hl0 _ _) (hl1 _ _) x.1 (x.2.1 + 1) x.2.1.2) _
                (Real.log ((n : ℝ) ^ 4)) (fun I hI => ?_)).trans ?_
            · obtain ⟨j, r, hr1, hrn, h0, hS⟩ := hI
              have hu1 := (adv_conc_tau K n hK ((n : ℝ) ^ 4) adv I r hrn hr1 j).1
              obtain ⟨u, hu⟩ : ∃ u, min ((saoState K n ((n : ℝ) ^ 4) ((history adv I).take r)).tau j) r = u :=
                ⟨_, rfl⟩
              have hinv := adv_conc_inv K n hK ((n : ℝ) ^ 4) adv I r hrn hr1 h0 j u hu
              have hur : u ≤ r := hu ▸ min_le_right _ _
              rw [hu] at hS hu1
              clear h0 hu
              obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hr1
              obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hu1
              refine ⟨(j, ⟨r, hrn⟩, ⟨u, Nat.lt_of_lt_of_le hur hrn⟩), le_sub_iff_add_le.mpr (hlam _ _ hu1 hur _ _ hS ?_)⟩
              exact adv_conc_sum n _ _ _ (mul_nonneg (div_nonneg (Nat.cast_nonneg K) (Nat.cast_nonneg (u + 1)))
                (Nat.cast_nonneg (r + 1))) (fun k hk _ => hinv k hk)
            · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul,
                Nat.cast_mul, Real.exp_neg, Real.exp_log (pow_pos hn0 4), ← div_eq_mul_inv,
                div_le_div_iff₀ (pow_pos hn0 4) hn0, one_mul, pow_succ (n : ℝ) 3, pow_succ' (n : ℝ) 2, sq]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (adv_conc_cast K n hKn)
                (mul_self_nonneg _)) hn0.le
          have adv_path : ∀ (K n : ℕ) (hK : 2 ≤ K) (hKn : K ≤ n) (adv : Adversary K) (hadv : adv.IsBounded) (I : Fin n → Fin K) (hgood : ∀ (j : Fin K) (r : ℕ), 1 ≤ r → r ≤ n →
                  (saoState K n ((n : ℝ) ^ 4) ((history adv I).take r)).tau0 = none →
                  cumReward adv I j r - estReward (sao K n ((n : ℝ) ^ 4)) adv I j r ≤
                  (r : ℝ) * width K ((n : ℝ) ^ 4)
                      (min ((saoState K n ((n : ℝ) ^ 4) ((history adv I).take r)).tau j) r : ℕ)) (r : ℕ) (hr : r ≤ n) (h0 : (saoState K n ((n : ℝ) ^ 4) ((history adv I).take r)).tau0 = none) (j : Fin K),
              cumReward adv I j r -
                  ∑ k ∈ Finset.univ.filter (fun k : Fin n => (k : ℕ) < r), reward adv I k (I k) ≤
                Real.sqrt (2 * Real.log ((n : ℝ) ^ 4) * K * n) +
                70 * ∑ k ∈ Finset.univ.filter (fun k : Fin n => (k : ℕ) < r),
                  Real.sqrt (K * Real.log ((n : ℝ) ^ 4) /
                    (min ((saoState K n ((n : ℝ) ^ 4) ((history adv I).take (k : ℕ))).tau (I k))
                      ((k : ℕ) + 1) : ℕ)) := by
            clear sao_prob path_est_filter path_est_notmem path_est_sum path_est_card path_est_frozen path_est_step path_est_gen path_prob_reward path_prob_history path_prob_cons path_prob_sum path_prob_total path_prob path_tower adv_mgf exp3P_regret adv_post_filter adv_post_cons adv_post_zero adv_post_empty adv_post_snoc adv_post_frozen adv_post_late adv_post_core adv_post adv_conc
            have adv_path_anti (K : ℕ) (β x y : ℝ) (hc : 0 ≤ K * Real.log β) (hx : 0 < x) (hxy : x ≤ y) :
                width K β y ≤ width K β x := by
              clear sao_step sao_inv path_step path_est
              unfold width
              rw [mul_assoc]
              have h1 : (0 : ℝ) ≤ 4 := by norm_num
              exact Real.sqrt_le_sqrt (add_le_add
                (div_le_div_of_nonneg_left (mul_nonneg h1 hc) hx hxy)
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hc (hx.le.trans hxy))
                  (div_le_div_of_nonneg_left hc hx hxy) 2)
                  (by norm_num)))
            have adv_path_key (K u r q t : ℝ) (hK : 0 < K) (hu : 0 < u) (hur : u ≤ r) (hc : u = r ∨ (u = t ∧ 1 / K ≤ q)) :
                K * u / r ^ 2 + (r - u) / (q * t * r) ≤ K / u := by
              clear sao_step sao_inv path_step path_est adv_path_anti
              rcases hc with rfl | ⟨rfl, hq⟩
              · rw [sub_self, zero_div, add_zero, sq, mul_div_mul_right K u hu.ne']
              · have hr := hu.trans_le hur
                have hq0 := (one_div_pos.2 hK).trans_le hq
                have h1 := le_mul_of_one_le_left (sub_nonneg.2 hur) ((div_le_iff₀ hK).1 hq)
                have h2 : (r - u) / (q * u * r) ≤ K / u - K / r := by
                  rw [div_le_iff₀ (mul_pos (mul_pos hq0 hu) hr), div_sub_div _ _ hu.ne' hr.ne', mul_assoc q,
                    mul_left_comm, div_mul_cancel₀ _ (mul_pos hu hr).ne', mul_comm u K, ← mul_sub, ← mul_assoc]
                  exact h1
                have h3 : K * u / r ^ 2 ≤ K / r := by
                  rw [sq, ← mul_div_mul_right K r hr.ne']
                  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hur hK.le) (mul_pos hr hr).le
                exact (add_le_add_left h3 _).trans (le_sub_iff_add_le'.1 h2)
            have adv_path_radius (K : ℕ) (β u X : ℝ) (hL : 0 ≤ Real.log β) (hX : X ≤ K / u) :
                Real.sqrt (4 * X * Real.log β + 5 * (K * Real.log β / u) ^ 2) ≤ width K β u := by
              clear sao_step sao_inv path_step path_est adv_path_anti adv_path_key
              unfold width
              refine Real.sqrt_le_sqrt (add_le_add_left ?_ _)
              rw [← div_mul_eq_mul_div, mul_div_assoc]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX zero_le_four) hL
            have adv_path_wnum (y : ℝ) (hy0 : 0 ≤ y) (hy : y ≤ 1) :
                Real.sqrt (4 * (y * 2) + 5 * (y * 2) ^ 2) ≤ 11 / 2 * Real.sqrt y := by
              clear sao_step sao_inv path_step path_est adv_path_anti adv_path_key adv_path_radius
              rw [Real.sqrt_le_iff, mul_pow (11 / 2 : ℝ), Real.sq_sqrt hy0]
              have h1 := mul_le_of_le_one_right hy0 hy
              have h2 : 4 * (y * 2) + 5 * (y * 2) ^ 2 ≤ 28 * y := by linarith only [h1]
              exact ⟨mul_nonneg (by norm_num) (Real.sqrt_nonneg y),
                h2.trans (mul_le_mul_of_nonneg_right (by norm_num) hy0)⟩
            have adv_path_core (K : ℕ) (β Hj Hk Hi Ih S u r X : ℝ) (hc : 1 ≤ K * Real.log β) (hu0 : 0 < u) (hu2 : u = 1 ∨ 2 ≤ u) (hur : u ≤ r) (hA : Hj - Hk ≤ width K β r) (hB : 2 ≤ u → ∃ v, u - 1 ≤ v ∧ Hk - Hi ≤ 10 * width K β v) (h13 : |Hi - Ih| ≤ S + X) (hX : X ≤ width K β u) (hD : Hj ≤ 1) (hD0 : 0 ≤ Ih) (hS : 0 ≤ S) :
                Hj - Ih ≤ S + 70 * Real.sqrt (K * Real.log β / u) := by
              clear sao_step sao_inv path_step path_est adv_path_key adv_path_radius
              have hc0 := zero_le_one.trans hc
              rcases le_or_gt u (K * Real.log β) with hcu | hcu
              · have h2 := Real.one_le_sqrt.2 ((one_le_div hu0).2 hcu)
                generalize Real.sqrt (K * Real.log β / u) = sq at h2 ⊢
                linarith only [h2, hD, hD0, hS]
              · have h2 : 2 ≤ u := hu2.resolve_left (hc.trans_lt hcu).ne'
                obtain ⟨v, hv, hB⟩ := hB h2
                have hv1 : u / 2 ≤ u - 1 := by linarith only [h2]
                have hv0 : 0 < u / 2 := half_pos hu0
                have hl : u / 2 ≤ u := half_le_self hu0.le
                have g1 := adv_path_anti K β _ _ hc0 hv0 (hv1.trans hv)
                have g2 := hX.trans (adv_path_anti K β _ _ hc0 hv0 hl)
                have g3 := hA.trans (adv_path_anti K β _ _ hc0 hv0 (hl.trans hur))
                have g4 := le_of_abs_le h13
                have g5 := adv_path_wnum _ (div_nonneg hc0 hu0.le) ((div_le_one hu0).2 hcu.le)
                rw [← mul_div_right_comm, ← div_div_eq_mul_div, ← mul_div_assoc, ← mul_assoc] at g5
                replace g5 : width K β (u / 2) ≤ _ := g5
                have hs := Real.sqrt_nonneg (K * Real.log β / u)
                generalize Real.sqrt (K * Real.log β / u) = sq at g5 hs ⊢
                generalize width K β (u / 2) = w0 at g1 g2 g3 g5
                generalize width K β v = w3 at g1 hB
                linarith only [hB, g1, g2, g3, g4, g5, hs]
            have adv_path_logpos (K n : ℕ) (hK : 2 ≤ K) (hKn : K ≤ n) :
                1 ≤ Real.log ((n : ℝ) ^ 4) := by
              clear sao_step sao_inv path_step path_est adv_path_anti adv_path_key adv_path_radius adv_path_wnum adv_path_core
              have hn : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 (Nat.le_trans hK hKn)
              have h3 : (3 : ℝ) ≤ 2 ^ 4 := by norm_num only
              have h4 := h3.trans (pow_le_pow_left₀ zero_le_two hn 4)
              exact (Real.le_log_iff_exp_le (zero_lt_three.trans_le h4)).2 (Real.exp_one_lt_three.le.trans h4)
            have adv_path_card (n r : ℕ) (hr : r ≤ n) :
                ((Finset.univ.filter (fun k : Fin n => (k : ℕ) < r)).card • 1 : ℝ) = r := by
              clear sao_step sao_inv path_step path_est adv_path_anti adv_path_key adv_path_radius adv_path_wnum adv_path_core adv_path_logpos
              rw [Fin.card_filter_val_lt, Nat.min_eq_right hr, nsmul_one]
            have adv_path_one (t : ℕ) (h : 1 ≤ t) :
                (t : ℝ) = 1 ∨ 2 ≤ (t : ℝ) := by
              clear sao_step sao_inv path_step path_est adv_path_anti adv_path_key adv_path_radius adv_path_wnum adv_path_core adv_path_logpos adv_path_card
              rcases Nat.eq_or_lt_of_le h with e | e
              · exact Or.inl (e ▸ Nat.cast_one)
              · exact Or.inr (Nat.ofNat_le_cast.2 e)
            have adv_path_hA (a b k w w' : ℝ) (h1 : a - b ≤ w) (h2 : 2 * w < k - b) (h3 : 0 ≤ w) (h4 : 0 ≤ w') :
                a - k ≤ w' := by
              clear sao_step sao_inv path_step path_est adv_path_anti adv_path_key adv_path_radius adv_path_wnum adv_path_core adv_path_logpos adv_path_card adv_path_one
              linarith only [h1, h2, h3, h4]
            have adv_path_freeze (K n : ℕ) (hK : 2 ≤ K) (β : ℝ) (adv : Adversary K) (I : Fin n → Fin K) (i : Fin K) (V k r : ℕ) (hkr : k ≤ r) (hr : r ≤ n) (h0 : (saoState K n β ((history adv I).take r)).tau0 = none) (hVk : V ≤ k + 1) (hV : V ≤ (saoState K n β ((history adv I).take k)).tau i) :
                V ≤ (saoState K n β ((history adv I).take r)).tau i := by
              clear adv_path_anti adv_path_key adv_path_radius adv_path_wnum adv_path_core adv_path_logpos adv_path_card adv_path_one adv_path_hA
              induction r, hkr using Nat.le_induction with
              | base => exact hV
              | succ m hkm ih =>
                obtain ⟨a1, a2, -⟩ := (path_est K n hK β adv I (m + 1) hr h0).1 m m.le_succ
                obtain ⟨-, -, -, -, -, -, c7, c8, -⟩ :=
                  sao_step K β (saoState K n β ((history adv I).take m)) (I ⟨m, hr⟩)
                    (reward adv I ⟨m, hr⟩ (I ⟨m, hr⟩)) a1
                    (sao_inv K n hK β _ _ (rfl : saoState K n β ((history adv I).take m) = _)).1
                    _ (path_step K n β adv I ⟨m, hr⟩)
                replace ih := ih (m.le_succ.trans hr) a1
                by_cases h : i ∉ (saoState K n β ((history adv I).take m)).active ∨
                    i ∈ (saoState K n β ((history adv I).take (m + 1))).active
                · exact ih.trans_eq (c7 i h).1.symm
                · rw [not_or, not_not] at h
                  rw [(c8 i h.1 h.2).1, a2]
                  exact hVk.trans (Nat.succ_le_succ hkm)
            have adv_path_fiber (K n : ℕ) (I : Fin n → Fin K) (r : ℕ) (f : Fin n → ℝ) :
                ∑ k ∈ Finset.univ.filter (fun k : Fin n => (k : ℕ) < r), f k =
                  ∑ i, ∑ k ∈ Finset.univ.filter (fun k : Fin n => (k : ℕ) < r ∧ I k = i), f k := by
              clear sao_step sao_inv path_step path_est adv_path_anti adv_path_key adv_path_radius adv_path_wnum adv_path_core adv_path_logpos adv_path_card adv_path_one adv_path_hA adv_path_freeze
              rw [← Finset.sum_fiberwise (Finset.univ.filter (fun k : Fin n => (k : ℕ) < r)) I f]
              exact Finset.sum_congr rfl (fun i _ => by rw [Finset.filter_filter])
            have adv_path_fiber_const (K n : ℕ) (I : Fin n → Fin K) (r : ℕ) (f : Fin K → ℝ) :
                ∑ k ∈ Finset.univ.filter (fun k : Fin n => (k : ℕ) < r), f (I k) =
                  ∑ i, (pullCount I i r : ℝ) * f i := by
              clear sao_step sao_inv path_step path_est adv_path_anti adv_path_key adv_path_radius adv_path_wnum adv_path_core adv_path_logpos adv_path_card adv_path_one adv_path_hA adv_path_freeze
              rw [adv_path_fiber K n I r (fun k => f (I k))]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [Finset.sum_congr rfl (fun k hk => congrArg f (Finset.mem_filter.1 hk).2.2),
                Finset.sum_const, nsmul_eq_mul]
              rfl
            have adv_path_alg_sum (K n : ℕ) (adv : Adversary K) (I : Fin n → Fin K) (r : ℕ) :
                ∑ k ∈ Finset.univ.filter (fun k : Fin n => (k : ℕ) < r), reward adv I k (I k) =
                  ∑ i, algReward adv I i r := by
              clear sao_step sao_inv path_step path_est adv_path_anti adv_path_key adv_path_radius adv_path_wnum adv_path_core adv_path_logpos adv_path_card adv_path_one adv_path_hA adv_path_freeze adv_path_fiber_const
              rw [adv_path_fiber K n I r (fun k => reward adv I k (I k))]
              exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k hk =>
                congrArg (reward adv I k) (Finset.mem_filter.1 hk).2.2))
            have adv_path_sum (K : ℕ) (T : Fin K → ℕ) (g Q : Fin K → ℝ) (C G c r R q : ℝ) (hc : 0 ≤ c) (hg0 : ∀ i, 0 ≤ g i) (hT : ∑ i, (T i : ℝ) = r) (hg : ∑ i, g i = G) (hQ : ∑ i, (T i : ℝ) * Q i ≤ q) (hr : 0 < r) (hR : r ≤ R) (h : ∀ i, 1 ≤ T i → C / r - g i / T i ≤ Real.sqrt (c / T i) + 70 * Q i) :
                C - G ≤ Real.sqrt (c * K * R) + 70 * q := by
              clear sao_step sao_inv path_step path_est adv_path_anti adv_path_key adv_path_radius adv_path_wnum adv_path_core adv_path_logpos adv_path_card adv_path_one adv_path_hA adv_path_freeze adv_path_fiber adv_path_fiber_const adv_path_alg_sum
              have h1 : ∀ i ∈ Finset.univ, (T i : ℝ) * (C / r) - g i ≤
                  Real.sqrt c * Real.sqrt (T i) + 70 * (T i * Q i) := by
                intro i _
                have e : Real.sqrt c * Real.sqrt (T i) = T i * Real.sqrt (c / T i) := by
                  rw [Real.sqrt_div hc, mul_div_left_comm, Real.div_sqrt]
                rw [e]
                rcases (T i).eq_zero_or_pos with hp | hp
                · rw [hp, Nat.cast_zero, zero_mul, zero_mul, zero_mul, mul_zero, zero_sub, add_zero]
                  exact neg_nonpos.2 (hg0 i)
                · have hp' : (0 : ℝ) < T i := Nat.cast_pos.2 hp
                  have g2 := mul_le_mul_of_nonneg_left (h i hp) hp'.le
                  rw [mul_sub, mul_div_cancel₀ _ hp'.ne', mul_add, mul_left_comm _ (70 : ℝ)] at g2
                  exact g2
              have h2 := Finset.sum_le_sum h1
              have hcK := mul_nonneg hc (Nat.cast_nonneg (α := ℝ) K)
              have h3 := Real.sum_sqrt_mul_sqrt_le (f := fun _ : Fin K => c) (g := fun i => (T i : ℝ))
                Finset.univ (fun _ => hc) (fun i => Nat.cast_nonneg _)
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hT, ← Finset.mul_sum _ _ (70 : ℝ),
                mul_div_cancel₀ _ hr.ne', hg] at h2
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hT, nsmul_eq_mul, mul_comm (K : ℝ),
                ← Real.sqrt_mul hcK] at h3
              exact h2.trans (add_le_add (h3.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hR
                hcK))) (mul_le_mul_of_nonneg_left hQ (by norm_num)))
            intro K n hK hKn adv hadv I hgood r hr h0 j
            clear adv_path_anti adv_path_wnum adv_path_fiber
            have hL := adv_path_logpos K n hK hKn
            generalize (n : ℝ) ^ 4 = β at hL hgood h0 ⊢
            have hL0 := zero_le_one.trans hL
            rcases r with _ | m
            · unfold cumReward
              rw [Finset.filter_false_of_mem (fun k _ => Nat.not_lt_zero _), Finset.sum_empty,
                Finset.sum_empty, Finset.sum_empty, mul_zero, add_zero, sub_zero]
              exact Real.sqrt_nonneg _
            · obtain ⟨hp0, hest⟩ := path_est K n hK β adv I (m + 1) hr h0
              obtain ⟨a1, a2, -⟩ := hp0 m m.le_succ
              have hg := hgood j (m + 1) m.succ_pos hr h0
              rw [← (hest j).1] at hg
              have hT0 := (adv_path_fiber_const K n I (m + 1) (fun _ => 1)).symm
              rw [Finset.sum_const, adv_path_card n _ hr] at hT0
              simp only [mul_one] at hT0
              have hr0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.2 m.succ_pos
              have hgn : ∀ i, 0 ≤ algReward adv I i (m + 1) :=
                fun i => Finset.sum_nonneg (fun k _ => (hadv _ _).1)
              obtain ⟨s, hs⟩ : ∃ s, s = saoState K n β ((history adv I).take (m + 1)) := ⟨_, rfl⟩
              obtain ⟨b2, -, -, -, -, -, -, -, t1, -, -, -, t2⟩ :=
                sao_step K β (saoState K n β ((history adv I).take m)) (I ⟨m, hr⟩)
                  (reward adv I ⟨m, hr⟩ (I ⟨m, hr⟩)) a1
                  (sao_inv K n hK β _ _ (rfl : saoState K n β ((history adv I).take m) = _)).1
                  s (hs.trans (path_step K n β adv I ⟨m, hr⟩))
              obtain ⟨-, -, -, -, e5, e6, -⟩ := sao_inv K n hK _ _ s hs
              rw [a2] at b2 t1 t2
              rw [← hs] at hg hest
              replace t2 := t2.1 (hs ▸ h0)
              refine adv_path_sum K _ _ (fun i => Real.sqrt (K * Real.log β / (min (s.tau i) (m + 1) : ℕ)))
                _ _ _ _ n _ (mul_nonneg zero_le_two hL0)
                hgn hT0 (adv_path_alg_sum K n adv I _).symm
                ?hQ hr0 (Nat.cast_le.2 hr) ?h
              case h =>
                intro i hT
                have hK1 : (1 : ℝ) ≤ K := Nat.one_le_cast.2 (Nat.le_of_succ_le hK)
                have hKL := hL.trans (le_mul_of_one_le_left hL0 hK1)
                have hK0 := zero_lt_one.trans_le hK1
                have hC : cumReward adv I j (m + 1) ≤ _ := (Finset.sum_le_card_nsmul _ _ _
                  (fun k _ => (hadv _ _).2)).trans_eq (adv_path_card n _ hr)
                have hD1 := div_le_one_of_le₀ hC hr0.le
                have hD0 := div_nonneg (hgn i) (Nat.cast_nonneg (α := ℝ) (pullCount I i (m + 1)))
                rw [← div_le_iff₀' hr0, sub_div] at hg
                generalize cumReward adv I j (m + 1) / ((m + 1 : ℕ) : ℝ) = H at hg hD1 ⊢
                have h13 := (t2 i).1
                rw [(hest i).2.1, (hest i).2.2] at h13
                replace h13 := h13 hT
                clear hgood h0 a1 hest hT0 hp0 hgn
                have hA : ∃ k ∈ s.active, H - s.Gtil k / ((m + 1 : ℕ) : ℝ) ≤ width K β ((m + 1 : ℕ) : ℝ) := by
                  by_cases hj : j ∈ s.active
                  · rw [(e5 j hj).1, Nat.min_eq_right hr] at hg
                    exact ⟨j, hj, hg⟩
                  · rw [Nat.min_eq_left ((e6 j hj).2.1.trans_eq b2)] at hg
                    obtain ⟨k, hk, hk2⟩ := ((t2 j).2 hj).2
                    exact ⟨k, hk, adv_path_hA _ _ _ _ _ hg hk2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)⟩
                obtain ⟨k, hk, hA⟩ := hA
                by_cases hi : i ∈ s.active
                · rw [(e5 i hi).1, Nat.min_eq_right hr] at h13 ⊢
                  refine adv_path_core K β H _ _ _ _ _ _ _ hKL hr0 (adv_path_one _ m.succ_pos) le_rfl hA
                    (fun _ => ⟨_, sub_le_self _ zero_le_one, (t1 i hi k hk).trans ?_⟩) h13
                    (adv_path_radius K β _ _ hL0
                      (adv_path_key _ _ _ _ _ hK0 hr0 le_rfl (Or.inl rfl))) hD1 hD0 (Real.sqrt_nonneg _)
                  exact mul_le_mul_of_nonneg_right (by norm_num only) (Real.sqrt_nonneg _)
                · obtain ⟨f1, f2, f3, -, -⟩ := e6 i hi
                  have f4 := f2.trans_eq b2
                  rw [Nat.min_eq_left f4] at h13 ⊢
                  have hu0 : (0 : ℝ) < s.tau i := Nat.cast_pos.2 f1
                  exact adv_path_core K β H _ _ _ _ _ _ _ hKL hu0 (adv_path_one _ f1) (Nat.cast_le.2 f4) hA
                    (fun h2 => ⟨_, le_rfl, ((t2 i).2 hi).1 (Nat.ofNat_le_cast.1 h2) k hk⟩) h13
                    (adv_path_radius K β _ _ hL0
                      (adv_path_key _ _ _ _ _ hK0 hu0 (Nat.cast_le.2 f4) (Or.inr ⟨rfl, f3⟩)))
                    hD1 hD0 (Real.sqrt_nonneg _)
              case hQ =>
                refine (adv_path_fiber_const K n I (m + 1) _).symm.trans_le (Finset.sum_le_sum fun k hk => ?_)
                have hk' : (k : ℕ) < m + 1 := (Finset.mem_filter.1 hk).2
                obtain ⟨-, -, -, -, g5, g6, -⟩ :=
                  sao_inv K n hK β _ _ (rfl : saoState K n β ((history adv I).take k) = _)
                have hV := adv_path_freeze K n hK β adv I (I k) _ k (m + 1) hk'.le hr h0
                  (Nat.min_le_right _ _) (Nat.min_le_left _ _)
                rw [← hs] at hV
                refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg K) hL0)
                  (Nat.cast_pos.2 (Nat.lt_min.2 ⟨?_, Nat.succ_pos _⟩))
                  (Nat.cast_le.2 (Nat.le_min.2 ⟨hV, Nat.le_trans (Nat.min_le_right _ _) hk'⟩)))
                by_cases hi : I k ∈ (saoState K n β ((history adv I).take (k : ℕ))).active
                · rw [(g5 _ hi).1]
                  exact Nat.lt_of_lt_of_le Nat.zero_lt_two (Nat.le_trans hK hKn)
                · exact (g6 _ hi).1
          have adv_mid : ∀ (K n : ℕ) (hK : 2 ≤ K) (hKn : K ≤ n) (adv : Adversary K),
              ∑ I : Fin n → Fin K, pathProb (sao K n ((n : ℝ) ^ 4)) adv I *
                ∑ k : Fin n, Set.indicator {I : Fin n → Fin K |
                    (saoState K n ((n : ℝ) ^ 4) ((history adv I).take (k : ℕ))).tau0 = none}
                  (fun I => Real.sqrt (K * Real.log ((n : ℝ) ^ 4) /
                    (min ((saoState K n ((n : ℝ) ^ 4) ((history adv I).take (k : ℕ))).tau (I k))
                      ((k : ℕ) + 1) : ℕ))) I ≤
                4 * (2 + Real.log K) * Real.sqrt ((n : ℝ) * K * Real.log ((n : ℝ) ^ 4)) := by
            clear sao_step path_step path_est_filter path_est_notmem path_est_sum path_est_card path_est_frozen path_est_step path_est_gen path_prob_reward path_prob_history path_prob_cons path_prob_sum path_prob_total adv_mgf exp3P_regret adv_post_filter adv_post_cons adv_post_zero adv_post_empty adv_post_snoc adv_post_frozen adv_post_late adv_post_core adv_post adv_conc adv_path
            have adv_mid_hist (K n : ℕ) (adv : Adversary K) :
                ∃ F : List (Fin K) → History K, ∀ (I : Fin n → Fin K) (k : ℕ),
                  (history adv I).take k = F ((List.ofFn I).take k) := by
              clear sao_inv sao_prob path_est path_prob path_tower
              refine ⟨fun l => l.mapIdx (fun m a => (a, adv (l.take m) a)), fun I k => ?_⟩
              refine List.ext_getElem ?_ (fun m h1 h2 => ?_)
              · rw [List.length_mapIdx, List.length_take, List.length_take, history, List.length_ofFn,
                  List.length_ofFn]
              · have hm : m ≤ k := (List.length_take_le _ _).trans' h1.le
                rw [List.getElem_mapIdx, List.getElem_take, List.getElem_take, List.take_take,
                  min_eq_left hm]
                simp only [history, reward, List.getElem_ofFn]
            have adv_mid_tel (a b c m : ℝ) (hb : 0 < b) (hc : 0 ≤ c) (ha2 : a * a = m) (hb2 : b * b = m + 1) :
                c / b ≤ 4 * (b * c) - 4 * (a * c) := by
              clear sao_inv sao_prob path_est path_prob path_tower adv_mid_hist
              rw [div_le_iff₀ hb]
              have h2 := mul_nonneg (mul_self_nonneg (b - a)) hc
              have h3 : c * (b * b) = c * (m + 1) := congrArg (c * ·) hb2
              have h4 : c * (a * a) = c * m := congrArg (c * ·) ha2
              linear_combination 2 * h2 + 2 * h4 - 2 * h3 + hc
            have adv_mid_sum (n : ℕ) (Z : ℝ) (hZ : 0 ≤ Z) :
                ∑ k : Fin n, Real.sqrt (Z / ((k : ℕ) + 1 : ℕ)) ≤ 4 * Real.sqrt (n * Z) := by
              clear sao_inv sao_prob path_est path_prob path_tower adv_mid_hist
              rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => Real.sqrt (Z / (k + 1 : ℕ))) n]
              induction n with
              | zero => rw [Finset.sum_range_zero]; exact mul_nonneg zero_le_four (Real.sqrt_nonneg _)
              | succ m ih =>
                have hb : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr m.succ_pos
                rw [Finset.sum_range_succ, Real.sqrt_div hZ, Real.sqrt_mul hb.le]
                rw [Real.sqrt_mul m.cast_nonneg] at ih
                have h := adv_mid_tel _ _ _ _ (Real.sqrt_pos.mpr hb) (Real.sqrt_nonneg Z)
                  (Real.mul_self_sqrt m.cast_nonneg) ((Real.mul_self_sqrt hb.le).trans (Nat.cast_succ m))
                exact (add_le_add ih h).trans_eq (add_sub_cancel _ _)
            have adv_mid_scal (u w x p q : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) (hw : 0 ≤ w) (hx : u * w = x) (hq : 0 ≤ q) (hp : p = q * u) :
                p * Real.sqrt w ≤ q * Real.sqrt x := by
              clear sao_inv sao_prob path_est path_prob path_tower adv_mid_hist adv_mid_tel adv_mid_sum
              rw [hp, mul_assoc]
              refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) hq
              rw [mul_pow, Real.sq_sqrt hw, sq, ← hx]
              exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hu hu1) hw
            have adv_mid_inact (p q Z : ℝ) (t m : ℕ) (hq : 0 ≤ q) (hZ : 0 ≤ Z) (h1 : 1 ≤ t) (h2 : t ≤ m) (hp : p = q * t / (m : ℝ)) :
                p * Real.sqrt (Z / t) ≤ q * Real.sqrt (Z / m) := by
              clear sao_inv sao_prob path_est path_prob path_tower adv_mid_hist adv_mid_tel adv_mid_sum
              have ht : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp h1)
              exact adv_mid_scal _ _ _ _ _ (div_nonneg t.cast_nonneg m.cast_nonneg)
                (div_le_one_of_le₀ (Nat.cast_le.mpr h2) m.cast_nonneg) (div_nonneg hZ t.cast_nonneg)
                ((mul_comm _ _).trans (div_mul_div_cancel₀ ht)) hq (hp.trans (mul_div_assoc _ _ _))
            have adv_mid_core (K : ℕ) (A : Finset (Fin K)) (p q f : Fin K → ℝ) (B M : ℝ) (hB : 0 ≤ B) (hA : ∀ i ∈ A, f i = B) (hN : ∀ i, i ∉ A → p i * f i ≤ q i * B) (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) (hq : ∑ i ∈ Finset.univ \ A, q i ≤ 1 + M) :
                ∑ i, p i * f i ≤ (2 + M) * B := by
              clear sao_inv sao_prob path_est path_prob path_tower adv_mid_hist adv_mid_tel adv_mid_sum adv_mid_scal adv_mid_inact
              have e1 : ∑ i ∈ Finset.univ \ A, p i * f i ≤ (1 + M) * B := by
                refine (Finset.sum_le_sum (fun i hi => hN i (Finset.mem_sdiff.mp hi).2)).trans ?_
                rw [← Finset.sum_mul]
                exact mul_le_mul_of_nonneg_right hq hB
              have e2 : ∑ i ∈ A, p i * f i ≤ 1 * B := by
                rw [Finset.sum_congr rfl (fun i hi => congrArg (p i * ·) (hA i hi)), ← Finset.sum_mul, ← hp1]
                exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.subset_univ A) (fun i _ _ => (hp i).le)) hB
              rw [← Finset.sum_sdiff (Finset.subset_univ A)]
              linarith only [e1, e2]
            have adv_mid_tow (K n : ℕ) (π : Policy K) (hp : ∀ h, (∀ i, 0 < π h i) ∧ ∑ i, π h i = 1) (adv : Adversary K) (f : Fin n → History K → Fin K → ℝ) (C : Fin n → ℝ) (hf : ∀ (k : Fin n) (I : Fin n → Fin K),
                  ∑ a, probAt π adv I ((k : ℕ) + 1) a * f k ((history adv I).take k) a ≤ C k) :
                ∑ I : Fin n → Fin K, pathProb π adv I * ∑ k, f k ((history adv I).take k) (I k) ≤
                  ∑ k, C k := by
              clear sao_inv sao_prob path_est adv_mid_tel adv_mid_sum adv_mid_scal adv_mid_inact adv_mid_core
              obtain ⟨F, hF⟩ := adv_mid_hist K n adv
              obtain ⟨h0, h1⟩ := path_prob K n π (fun h i => ((hp h).1 i).le) (fun h => (hp h).2) adv
              simp only [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_le_sum (fun k _ => ?_)
              have h2 := path_tower K n π (fun h => (hp h).2) adv k (fun l a => f k (F l) a)
              simp only [← hF] at h2
              rw [h2]
              refine (Finset.sum_le_sum (fun I _ => mul_le_mul_of_nonneg_left (hf k I) (h0 I))).trans ?_
              rw [← Finset.sum_mul, h1, one_mul]
            intro K n hK hKn adv
            clear path_prob path_tower adv_mid_hist adv_mid_tel adv_mid_scal
            classical
            simp only [Set.indicator_apply]
            have hZ := mul_nonneg (K.cast_nonneg (α := ℝ)) (Real.log_natCast_nonneg (n ^ 4))
            rw [Nat.cast_pow] at hZ
            have hM := add_nonneg (zero_le_two (α := ℝ)) (Real.log_natCast_nonneg K)
            rw [mul_assoc (n : ℝ)]
            generalize (n : ℝ) ^ 4 = β at hZ ⊢
            generalize (K : ℝ) * Real.log β = Z at hZ ⊢
            refine (adv_mid_tow K n _ (sao_prob K n hK β) adv (fun k h a =>
              if (saoState K n β h).tau0 = none then
                Real.sqrt (Z / (min ((saoState K n β h).tau a) ((k : ℕ) + 1) : ℕ)) else 0)
              (fun k => (2 + Real.log K) * Real.sqrt (Z / ((k : ℕ) + 1 : ℕ))) (fun k I => ?_)).trans ?_
            · by_cases h0 : (saoState K n β ((history adv I).take (k : ℕ))).tau0 = none
              · obtain ⟨hp, -⟩ := path_est K n hK β adv I k k.2.le h0
                obtain ⟨-, ht, hpa⟩ := hp k le_rfl
                rw [hpa]
                obtain ⟨-, -, -, -, hact, hin, hp1, hp0, hq⟩ := sao_inv K n hK β _ _ rfl
                simp only [if_pos h0]
                generalize saoState K n β ((history adv I).take (k : ℕ)) = s at ht hact hin hp1 hp0 hq ⊢
                refine adv_mid_core K s.active s.p s.q _ _ _ (Real.sqrt_nonneg _) (fun i hi => ?_)
                  (fun i hi => ?_) hp0 hp1 hq
                · rw [(hact i hi).1, min_eq_right (Nat.succ_le_of_lt k.2)]
                · obtain ⟨h1, h2, h3, -, h5⟩ := hin i hi
                  rw [ht] at h2
                  have h2 := h2.trans (Nat.le_succ k)
                  rw [min_eq_left h2]
                  refine adv_mid_inact _ _ Z _ _ (h3.trans' (one_div_nonneg.mpr K.cast_nonneg)) hZ h1 h2 ?_
                  rw [h5, ht, Nat.cast_succ]
              · simp only [if_neg h0, mul_zero, Finset.sum_const_zero]
                exact mul_nonneg hM (Real.sqrt_nonneg _)
            · rw [← Finset.mul_sum]
              exact (mul_le_mul_of_nonneg_left (adv_mid_sum n Z hZ) hM).trans_eq
                ((mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm)
          have adv_final : ∀ (K n : ℕ) (hK : 2 ≤ K) (hKn : K ≤ n) (adv : Adversary K) (hadv : adv.IsBounded),
              (∑ I : Fin n → Fin K, pathProb (sao K n ((n : ℝ) ^ 4)) adv I * regret adv I) ≤
                1000000 * Real.sqrt ((n : ℝ) * K) * Real.log (n : ℝ) ^ (3 / 2 : ℝ) * Real.log (K : ℝ) := by
            clear path_est_filter path_est_notmem path_est_sum path_est_card path_est_frozen path_est_step path_est_gen path_prob_reward path_prob_history path_prob_cons path_prob_sum path_prob_total path_tower adv_mgf exp3P_regret adv_post_filter adv_post_cons adv_post_zero adv_post_empty adv_post_snoc adv_post_frozen adv_post_late adv_post_core
            have adv_final_sqrt (c z W : ℝ) (hc : 1 ≤ c) (hz : z = c * W) :
                Real.sqrt z ≤ c * Real.sqrt W := by
              clear sao_step sao_inv sao_prob path_step path_est path_prob adv_post adv_conc adv_path adv_mid
              rw [hz, Real.sqrt_mul (zero_le_one.trans hc)]
              exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_left (zero_le_one.trans hc)).mpr
                (le_self_pow₀ hc two_ne_zero)) (Real.sqrt_nonneg W)
            have adv_final_lin (E u A1 A2 Y l M : ℝ) (hl : 1 ≤ 2 * l) (hM : 1 ≤ 2 * M) (hM0 : 0 ≤ M) (hu : u ≤ 1) (h1 : A1 ≤ 2 * A2) (h2 : A2 ≤ 4 * Y) (hY : 1 ≤ Y) (hE : E ≤ u + (1 + A1 + 70 * (4 * (2 + M) * A2)) + 100 * Y) :
                E ≤ 1000000 * (l * (M * Y)) := by
              clear sao_step sao_inv sao_prob path_step path_est path_prob adv_post adv_conc adv_path adv_mid adv_final_sqrt
              have hY0 := zero_le_one.trans hY
              have h3 := mul_le_mul_of_nonneg_left h2 hM0
              have h4 := mul_le_mul_of_nonneg_right hM hY0
              have h5 := mul_le_mul_of_nonneg_right hl (mul_nonneg hM0 hY0)
              linear_combination hE + hu + h1 + 562 * h2 + 280 * h3 + 500000 * h5 + 249440 * h4 + 247092 * hY
            have adv_final_num (N k l M E : ℝ) (hNk : 0 ≤ N * k) (h1 : 2 ≤ N * k) (hl0 : 0 ≤ l) (hM0 : 0 ≤ M) (hl : 1 ≤ 2 * l) (hM : 1 ≤ 2 * M) (hE : E ≤ N * (1 / N) + (1 + Real.sqrt (2 * (4 * l) * k * N) +
                  70 * (4 * (2 + M) * Real.sqrt (N * k * (4 * l)))) + 100 * Real.sqrt (N * k * l)) :
                E ≤ 1000000 * Real.sqrt (N * k) * l ^ (3 / 2 : ℝ) * M := by
              clear sao_step sao_inv sao_prob path_step path_est path_prob adv_post adv_conc adv_path adv_mid
              have hY := Real.one_le_sqrt.mpr (hl.trans (mul_le_mul_of_nonneg_right h1 hl0))
              have h := adv_final_lin _ _ _ _ _ l M hl hM hM0 ((mul_one_div N N).trans_le (div_self_le_one N))
                (adv_final_sqrt 2 _ _ one_le_two (by ring))
                (adv_final_sqrt 4 _ _ Nat.one_le_ofNat (mul_left_comm (N * k) 4 l)) hY hE
              rw [Real.sqrt_mul hNk l] at h
              rw [Real.rpow_div_two_eq_sqrt _ hl0, Real.rpow_ofNat, pow_succ, Real.sq_sqrt hl0]
              refine h.trans_eq ?_
              ring
            have adv_final_round (K n : ℕ) (hK : 2 ≤ K) (β : ℝ) (adv : Adversary K) (I : Fin n → Fin K) (hn : 0 < n) (m : ℕ) (hm : m ≤ n) :
                ∃ r < n, (saoState K n β ((history adv I).take r)).tau0 = none ∧
                  (saoState K n β ((history adv I).take m)).tau0.getD m ≤ r + 1 ∧
                  r ≤ (saoState K n β ((history adv I).take m)).tau0.getD m := by
              clear sao_prob path_est path_prob adv_post adv_conc adv_path adv_mid adv_final_sqrt adv_final_lin adv_final_num
              induction m with
              | zero => exact ⟨0, hn, rfl, Nat.zero_le _, le_rfl⟩
              | succ m ih =>
                obtain ⟨r, h1, h2, h3, h4⟩ := ih (Nat.le_of_succ_le hm)
                have hp := path_step K n β adv I ⟨m, hm⟩
                dsimp only at hp
                rw [hp]
                have hi := sao_inv K n hK β ((history adv I).take m) _ rfl
                cases hs : (saoState K n β ((history adv I).take m)).tau0 with
                | none =>
                  refine ⟨m, hm, hs, ?_⟩
                  have ht := (hi.2.2.1 hs).trans (List.length_take_of_le
                    ((Nat.le_of_succ_le hm).trans_eq List.length_ofFn.symm))
                  have hst := (sao_step K β _ (I ⟨m, hm⟩)
                    (reward adv I ⟨m, hm⟩ (I ⟨m, hm⟩)) hs hi.1 _ rfl).2.2.2.2.2.2.2.2.2.2.2.1
                  rw [ht] at hst
                  rcases hst with h | h
                  · rw [h]; exact ⟨le_rfl, Nat.le_succ m⟩
                  · rw [h]; exact ⟨le_rfl, Nat.le_succ m⟩
                | some σ =>
                  have hfr : ∀ t, t = saoState K n β ((history adv I).take m) →
                      ∀ o, saoStep K β t o = t := by
                    intro t ht o
                    rw [← ht] at hs
                    rw [saoStep, hs]
                  rw [hfr _ rfl, hs]
                  rw [hs] at h3 h4
                  exact ⟨r, h1, h2, h3, h4⟩
            have adv_final_split (K n : ℕ) (hK : 2 ≤ K) (adv : Adversary K) (I : Fin n → Fin K) (τ : ℕ) (C : ℝ) (hC : ∀ j, cumReward adv I j τ -
                  ∑ k ∈ Finset.univ.filter (fun k : Fin n => (k : ℕ) < τ), reward adv I k (I k) ≤ C) :
                regret adv I ≤ C + regretFrom adv I τ := by
              clear sao_step sao_inv sao_prob path_step path_est path_prob adv_post adv_conc adv_path adv_mid adv_final_sqrt adv_final_lin adv_final_num adv_final_round
              have hne : Nonempty (Fin K) := ⟨⟨0, Nat.lt_of_succ_le (Nat.le_of_succ_le hK)⟩⟩
              have hsp : ∀ f : Fin n → ℝ, ∑ r, f r =
                  ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < τ), f r +
                  ∑ r ∈ Finset.univ.filter (fun r : Fin n => τ ≤ (r : ℕ)), f r := by
                intro f
                rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin n => (r : ℕ) < τ) f,
                  Finset.filter_congr (fun r _ => not_lt)]
              rw [regret, regretFrom, hsp, add_sub_assoc', ← sub_sub, sub_le_sub_iff_right,
                sub_le_iff_le_add]
              refine ciSup_le (fun j => ?_)
              rw [hsp]
              have h1 := le_ciSup (Set.finite_range (fun i : Fin K => ∑ r ∈ Finset.univ.filter
                (fun r : Fin n => τ ≤ (r : ℕ)), reward adv I r i)).bddAbove j
              have h2 := hC j
              rw [cumReward] at h2
              linarith only [h1, h2]
            have adv_final_sum (n : ℕ) (A B : Finset (Fin n)) (a : Fin n) (x y d s : Fin n → ℝ) (Q : ℝ) (hx0 : ∀ k, 0 ≤ x k) (hx : ∀ k, x k ≤ 1) (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 ≤ d k) (hs : ∀ k ∈ A, s k ≤ d k) (hAB : A ⊆ B) (hBA : B ⊆ insert a A) (ha : a ∉ A) (h : ∑ k ∈ A, x k - ∑ k ∈ A, y k ≤ Q + 70 * ∑ k ∈ A, s k) :
                ∑ k ∈ B, x k - ∑ k ∈ B, y k ≤ 1 + Q + 70 * ∑ k, d k := by
              clear sao_step sao_inv sao_prob path_step path_est path_prob adv_post adv_conc adv_path adv_mid adv_final_sqrt adv_final_lin adv_final_num adv_final_round adv_final_split
              have e1 := (Finset.sum_le_sum hs).trans
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun k _ _ => hd k))
              have e2 := Finset.sum_le_sum_of_subset_of_nonneg hAB (fun k _ _ => hy k)
              have e3 := Finset.sum_le_sum_of_subset_of_nonneg hBA (fun k _ _ => hx0 k)
              rw [Finset.sum_insert ha] at e3
              linarith only [h, e1, e2, e3, hx a]
            have adv_final_sum_bad (n : ℕ) (B : Finset (Fin n)) (x y d : Fin n → ℝ) (Q : ℝ) (hx : ∀ k, x k ≤ 1) (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 ≤ d k) (hQ : 0 ≤ Q) :
                ∑ k ∈ B, x k - ∑ k ∈ B, y k ≤ n + (1 + Q + 70 * ∑ k, d k) := by
              clear sao_step sao_inv sao_prob path_step path_est path_prob adv_post adv_conc adv_path adv_mid adv_final_sqrt adv_final_lin adv_final_num adv_final_round adv_final_split adv_final_sum
              have e0 := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => hd k)
              have e1 := Finset.sum_le_card_nsmul B x 1 (fun k _ => hx k)
              rw [nsmul_one] at e1
              have e3 : (B.card : ℝ) ≤ n := Nat.cast_le.mpr (card_finset_fin_le B)
              have e2 := Finset.sum_nonneg (fun k (_ : k ∈ B) => hy k)
              exact (sub_le_self _ e2).trans ((e1.trans e3).trans (le_add_of_nonneg_right
                (add_nonneg (add_nonneg zero_le_one hQ) (mul_nonneg (Nat.ofNat_nonneg 70) e0))))
            have adv_final_ind (ι : Type) (s : Set ι) (I : ι) (a b c : ℝ) (h1 : I ∈ s → a ≤ c + b) (h2 : I ∉ s → a ≤ b) :
                a ≤ c * Set.indicator s (fun _ => (1 : ℝ)) I + b := by
              clear sao_step sao_inv sao_prob path_step path_est path_prob adv_post adv_conc adv_path adv_mid adv_final_sqrt adv_final_lin adv_final_num adv_final_round adv_final_split adv_final_sum adv_final_sum_bad
              by_cases h : I ∈ s
              · rw [Set.indicator_of_mem h, mul_one]; exact h1 h
              · rw [Set.indicator_of_notMem h, mul_zero, zero_add]; exact h2 h
            have adv_final_indle (ι : Type) (s : Set ι) (f : ι → ℝ) (I : ι) (b : ℝ) (h : I ∈ s) (hb : b ≤ f I) :
                b ≤ Set.indicator s f I := by
              clear sao_step sao_inv sao_prob path_step path_est path_prob adv_post adv_conc adv_path adv_mid adv_final_sqrt adv_final_lin adv_final_num adv_final_round adv_final_split adv_final_sum adv_final_sum_bad adv_final_ind
              exact hb.trans_eq (Set.indicator_of_mem h f).symm
            have adv_final_alg (ι : Type) [Fintype ι] (P ind S R X : ι → ℝ) (a q u v w : ℝ) (ha : 0 ≤ a) (h0 : ∀ I, 0 ≤ P I) (hP : ∑ I, P I = 1) (h1 : ∑ I, P I * ind I ≤ u) (h2 : ∑ I, P I * S I ≤ v) (h3 : ∑ I, P I * R I ≤ w) (h : ∀ I, X I ≤ a * ind I + (q + 70 * S I) + R I) :
                ∑ I, P I * X I ≤ a * u + (q + 70 * v) + w := by
              clear sao_step sao_inv sao_prob path_step path_est path_prob adv_post adv_conc adv_path adv_mid adv_final_sqrt adv_final_lin adv_final_num adv_final_round adv_final_split adv_final_sum adv_final_sum_bad adv_final_ind adv_final_indle
              have e : ∀ I, P I * (a * ind I + (q + 70 * S I) + R I) =
                  a * (P I * ind I) + (P I * q + 70 * (P I * S I)) + P I * R I := fun I => by ring
              refine (Finset.sum_le_sum (fun I _ => mul_le_mul_of_nonneg_left (h I) (h0 I))).trans ?_
              rw [Finset.sum_congr rfl (fun I _ => e I), Finset.sum_add_distrib, Finset.sum_add_distrib,
                Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, hP, one_mul]
              have h4 := mul_le_mul_of_nonneg_left h1 ha
              linarith only [h4, h2, h3]
            intro K n hK hKn adv hadv
            clear sao_step sao_inv path_step adv_final_sqrt adv_final_lin
            have hn0 : 0 < n := (Nat.lt_of_succ_le (Nat.le_of_succ_le hK)).trans_le hKn
            have hK2 := (Nat.cast_two (R := ℝ)).symm.trans_le (Nat.cast_le.mpr hK)
            have hnK : (K : ℝ) ≤ n := Nat.cast_le.mpr hKn
            have hK1 : (1 : ℝ) ≤ K := one_le_two.trans hK2
            have hM := Real.one_sub_inv_le_log_of_pos (two_pos (α := ℝ))
            rw [← one_div, sub_half] at hM
            replace hM := hM.trans (Real.log_le_log two_pos hK2)
            replace hM := (div_le_iff₀' (two_pos (α := ℝ))).mp hM
            have hl := hM.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans_le hK1) hnK)
              zero_le_two)
            refine adv_final_num _ _ _ _ _ (mul_nonneg n.cast_nonneg K.cast_nonneg)
              (hK2.trans (le_mul_of_one_le_left K.cast_nonneg (hK1.trans hnK))) 
              (Real.log_natCast_nonneg n) (Real.log_natCast_nonneg K) hl hM ?_
            have hlog : 4 * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ 4) := by rw [Real.log_pow, Nat.cast_ofNat]
            rw [hlog]
            have hpr := sao_prob K n hK ((n : ℝ) ^ 4)
            obtain ⟨hp0, hp1⟩ := path_prob K n (sao K n ((n : ℝ) ^ 4)) (fun h i => ((hpr h).1 i).le)
              (fun h => (hpr h).2) adv
            refine adv_final_alg _ _ _ _ _ _ _ _ _ _ _ n.cast_nonneg hp0 hp1 (adv_conc K n hK hKn adv hadv)
              (adv_mid K n hK hKn adv) (adv_post K n hK hKn adv hadv) (fun I => ?_)
            refine adv_final_split K n hK adv I _ _ (fun j => ?_)
            have hd : ∀ (s : Set (Fin n → Fin K)) (f : (Fin n → Fin K) → ℝ),
                0 ≤ Set.indicator s (fun I => Real.sqrt (f I)) I :=
              fun s f => Set.indicator_nonneg (fun _ _ => Real.sqrt_nonneg _) _
            refine adv_final_ind _ _ _ _ _ _ (fun _ => ?_) (fun hb => ?_)
            · exact adv_final_sum_bad n _ (fun k => reward adv I k j) (fun k => reward adv I k (I k)) _ _
                (fun k => (hadv _ _).2) (fun k => (hadv _ _).1) (fun k => hd _ _) (Real.sqrt_nonneg _)
            · obtain ⟨r, h1, h2, h3, h4⟩ := adv_final_round K n hK ((n : ℝ) ^ 4) adv I hn0 n le_rfl
              rw [List.take_of_length_le (l := history adv I) List.length_ofFn.le] at h3 h4
              refine adv_final_sum n _ _ ⟨r, h1⟩ (fun k => reward adv I k j)
                (fun k => reward adv I k (I k)) _ _ _
                (fun k => (hadv _ _).1) (fun k => (hadv _ _).2) (fun k => (hadv _ _).1) (fun k => hd _ _)
                (fun k hk => ?_) (Finset.monotone_filter_right _ (fun k _ hk => lt_of_lt_of_le hk h4))
                (fun k hk => ?_) (fun hm => lt_irrefl r (Finset.mem_filter.mp hm).2)
                (adv_path K n hK hKn adv hadv I (fun j r a1 a2 a3 => not_lt.mp
                  (fun hc => hb ⟨j, r, a1, a2, a3, hc⟩)) r h1.le h2 j)
              · exact adv_final_indle _ _ _ _ _ ((path_est K n hK ((n : ℝ) ^ 4) adv I r h1.le h2).1 k
                  (Finset.mem_filter.mp hk).2.le).1 le_rfl
              · rcases Nat.lt_succ_iff_lt_or_eq.mp (lt_of_lt_of_le (Finset.mem_filter.mp hk).2 h3)
                  with h5 | h5
                · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h5⟩)
                · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h5))
          have sao_meas : ∀ (K n : ℕ) (β : ℝ) (I : Fin n → Fin K) (r : ℕ) (i : Fin K),
              MeasurableSet {ω : Fin n → Fin K → ℝ |
                i ∈ (saoState K n β ((history (tableAdv ω) I).take r)).active} ∧
              MeasurableSet {ω : Fin n → Fin K → ℝ |
                (saoState K n β ((history (tableAdv ω) I).take r)).tau0 = none} ∧
              (Measurable fun ω : Fin n → Fin K → ℝ =>
                (saoState K n β ((history (tableAdv ω) I).take r)).tau i) ∧
              (Measurable fun ω : Fin n → Fin K → ℝ =>
                (saoState K n β ((history (tableAdv ω) I).take r)).T i) ∧
              (Measurable fun ω : Fin n → Fin K → ℝ =>
                (saoState K n β ((history (tableAdv ω) I).take r)).q i) ∧
              (Measurable fun ω : Fin n → Fin K → ℝ =>
                (saoState K n β ((history (tableAdv ω) I).take r)).p i) ∧
              (Measurable fun ω : Fin n → Fin K → ℝ =>
                (saoState K n β ((history (tableAdv ω) I).take r)).Gtil i) ∧
              (Measurable fun ω : Fin n → Fin K → ℝ =>
                (saoState K n β ((history (tableAdv ω) I).take r)).Ghat i) ∧
              (Measurable fun ω : Fin n → Fin K → ℝ =>
                probAt (sao K n β) (tableAdv ω) I (r + 1) i) := by
            clear sao_step sao_inv sao_prob path_step path_est_filter path_est_notmem path_est_sum path_est_card path_est_step path_est_gen path_est path_prob_reward path_prob_history path_prob_cons path_prob_sum path_prob_total path_prob path_tower adv_mgf exp3P_regret adv_post_filter adv_post_cons adv_post_zero adv_post_empty adv_post_frozen adv_post_late adv_post_core adv_post adv_conc adv_path adv_mid adv_final
            have sao_meas_cset (Ω α : Type) [MeasurableSpace Ω] [Countable α] (X : Ω → α) (hX : ∀ a, MeasurableSet {ω | X ω = a}) (P : α → Ω → Prop) (hP : ∀ a, MeasurableSet {ω | P a ω}) :
                MeasurableSet {ω | P (X ω) ω} := by
              clear path_est_frozen adv_post_snoc
              have h : {ω | P (X ω) ω} = ⋃ a, ({ω | X ω = a} ∩ {ω | P a ω}) := by
                refine Set.ext (fun ω => ⟨fun h => Set.mem_iUnion.mpr ⟨X ω, rfl, h⟩, fun h => ?_⟩)
                obtain ⟨a, rfl, h⟩ := Set.mem_iUnion.mp h
                exact h
              rw [h]
              exact MeasurableSet.iUnion (fun a => (hX a).inter (hP a))
            have sao_meas_cfun (Ω α β : Type) [MeasurableSpace Ω] [MeasurableSpace β] [Countable α] (X : Ω → α) (hX : ∀ a, MeasurableSet {ω | X ω = a}) (F : α → Ω → β) (hF : ∀ a, Measurable (F a)) :
                Measurable (fun ω => F (X ω) ω) := by
              clear path_est_frozen adv_post_snoc
              intro S hS
              exact sao_meas_cset Ω α X hX (fun a ω => F a ω ∈ S) (fun a => hF a hS)
            have sao_meas_pset (Ω : Type) [MeasurableSpace Ω] (D P Q R : Ω → Prop) (hD : MeasurableSet {ω | D ω}) (hP : MeasurableSet {ω | P ω}) (hQ : MeasurableSet {ω | Q ω}) (h1 : ∀ ω, D ω → (R ω ↔ P ω)) (h2 : ∀ ω, ¬ D ω → (R ω ↔ Q ω)) :
                MeasurableSet {ω | R ω} := by
              clear path_est_frozen adv_post_snoc sao_meas_cset sao_meas_cfun
              have h : {ω | R ω} = ({ω | D ω} ∩ {ω | P ω}) ∪ ({ω | D ω}ᶜ ∩ {ω | Q ω}) :=
                Set.ext fun ω => ⟨fun h => (Classical.em (D ω)).elim (fun d => Or.inl ⟨d, (h1 ω d).1 h⟩)
                  (fun d => Or.inr ⟨d, (h2 ω d).1 h⟩),
                  fun h => h.elim (fun x => (h1 ω x.1).2 x.2) (fun x => (h2 ω x.1).2 x.2)⟩
              rw [h]
              exact (hD.inter hP).union (hD.compl.inter hQ)
            have sao_meas_pfun (Ω β : Type) [MeasurableSpace Ω] [MeasurableSpace β] (D : Ω → Prop) (f g h : Ω → β) (hD : MeasurableSet {ω | D ω}) (hg : Measurable g) (hh : Measurable h) (h1 : ∀ ω, D ω → f ω = g ω) (h2 : ∀ ω, ¬ D ω → f ω = h ω) :
                Measurable f := by
              clear path_est_frozen adv_post_snoc sao_meas_cset sao_meas_cfun
              intro S hS
              exact sao_meas_pset Ω D (fun ω => g ω ∈ S) (fun ω => h ω ∈ S) (fun ω => f ω ∈ S) hD (hg hS)
                (hh hS) (fun ω hω => by rw [h1 ω hω]) (fun ω hω => by rw [h2 ω hω])
            have sao_meas_maxOver (Ω : Type) [MeasurableSpace Ω] (K : ℕ) (A : Ω → Finset (Fin K)) (hA : ∀ A0, MeasurableSet {ω | A ω = A0}) (f : Ω → Fin K → ℝ) (hf : ∀ i, Measurable fun ω => f ω i) :
                Measurable (fun ω => maxOver (A ω) (f ω)) := by
              clear path_est_frozen adv_post_snoc sao_meas_cset sao_meas_pset sao_meas_pfun
              refine sao_meas_cfun Ω (Finset (Fin K)) ℝ A hA (fun A0 ω => maxOver A0 (f ω)) ?_
              intro A0
              by_cases h : A0.Nonempty
              · have e : (fun ω => maxOver A0 (f ω)) = A0.sup' h (fun i ω => f ω i) := by
                  funext ω
                  rw [Finset.sup'_apply]
                  unfold maxOver
                  rw [dif_pos h]
                show Measurable (fun ω => maxOver A0 (f ω))
                rw [e]
                exact Finset.measurable_sup' h (fun i _ => hf i)
              · have e : (fun ω => maxOver A0 (f ω)) = fun _ => (0 : ℝ) := by
                  funext ω
                  unfold maxOver
                  rw [dif_neg h]
                show Measurable (fun ω => maxOver A0 (f ω))
                rw [e]
                exact measurable_const
            have sao_meas_add (Ω : Type) [MeasurableSpace Ω] (f g : Ω → ℝ) (hf : Measurable f) (hg : Measurable g) :
                Measurable fun ω => f ω + g ω := by
              clear path_est_frozen adv_post_snoc sao_meas_cset sao_meas_cfun sao_meas_pset sao_meas_pfun sao_meas_maxOver
              exact hf.fun_add hg
            have sao_meas_sub (Ω : Type) [MeasurableSpace Ω] (f g : Ω → ℝ) (hf : Measurable f) (hg : Measurable g) :
                Measurable fun ω => f ω - g ω := by
              clear path_est_frozen adv_post_snoc sao_meas_cset sao_meas_cfun sao_meas_pset sao_meas_pfun sao_meas_maxOver sao_meas_add
              exact hf.fun_sub hg
            have sao_meas_mul (Ω : Type) [MeasurableSpace Ω] (f g : Ω → ℝ) (hf : Measurable f) (hg : Measurable g) :
                Measurable fun ω => f ω * g ω := by
              clear path_est_frozen adv_post_snoc sao_meas_cset sao_meas_cfun sao_meas_pset sao_meas_pfun sao_meas_maxOver sao_meas_add sao_meas_sub
              exact hf.fun_mul hg
            have sao_meas_div (Ω : Type) [MeasurableSpace Ω] (f g : Ω → ℝ) (hf : Measurable f) (hg : Measurable g) :
                Measurable fun ω => f ω / g ω := by
              clear path_est_frozen adv_post_snoc sao_meas_cset sao_meas_cfun sao_meas_pset sao_meas_pfun sao_meas_maxOver sao_meas_add sao_meas_sub sao_meas_mul
              simp only [div_eq_mul_inv]
              exact hf.fun_mul hg.fun_inv
            have sao_meas_smul (Ω : Type) [MeasurableSpace Ω] (f : Ω → ℝ) (c : ℝ) (hf : Measurable f) :
                Measurable fun ω => c * f ω := by
              clear path_est_frozen adv_post_snoc sao_meas_cset sao_meas_cfun sao_meas_pset sao_meas_pfun sao_meas_maxOver sao_meas_add sao_meas_sub sao_meas_div
              exact sao_meas_mul Ω _ f measurable_const hf
            have sao_meas_sq (Ω : Type) [MeasurableSpace Ω] (f : Ω → ℝ) (hf : Measurable f) :
                Measurable fun ω => f ω ^ 2 := by
              clear path_est_frozen adv_post_snoc sao_meas_cset sao_meas_cfun sao_meas_pset sao_meas_pfun sao_meas_maxOver sao_meas_add sao_meas_sub sao_meas_mul sao_meas_div sao_meas_smul
              exact hf.pow_const 2
            have sao_meas_lt (Ω : Type) [MeasurableSpace Ω] (f g : Ω → ℝ) (hf : Measurable f) (hg : Measurable g) :
                MeasurableSet {ω | f ω < g ω} := by
              clear path_est_frozen adv_post_snoc sao_meas_cset sao_meas_cfun sao_meas_pset sao_meas_pfun sao_meas_maxOver sao_meas_add sao_meas_sub sao_meas_mul sao_meas_div sao_meas_smul sao_meas_sq
              exact measurableSet_lt hf hg
            have sao_meas_width (Ω : Type) [MeasurableSpace Ω] (K : ℕ) (β : ℝ) (x : Ω → ℝ) (hx : Measurable x) :
                Measurable (fun ω => width K β (x ω)) := by
              clear path_est_frozen adv_post_snoc sao_meas_cset sao_meas_cfun sao_meas_pset sao_meas_pfun sao_meas_maxOver sao_meas_sub sao_meas_mul sao_meas_lt
              unfold width
              exact (sao_meas_add Ω _ _ (sao_meas_div Ω _ _ measurable_const hx)
                (sao_meas_smul Ω _ 5 (sao_meas_sq Ω _ (sao_meas_div Ω _ _ measurable_const hx)))).sqrt
            have sao_meas_natcast (Ω : Type) [MeasurableSpace Ω] (x : Ω → ℕ) (hx : Measurable x) :
                Measurable (fun ω => ((x ω : ℕ) : ℝ)) := by
              clear path_est_frozen adv_post_snoc sao_meas_cset sao_meas_cfun sao_meas_pset sao_meas_pfun sao_meas_maxOver sao_meas_add sao_meas_sub sao_meas_mul sao_meas_div sao_meas_smul sao_meas_sq sao_meas_lt sao_meas_width
              exact (measurable_of_countable (fun m : ℕ => (m : ℝ))).comp hx
            have sao_meas_natset (Ω : Type) [MeasurableSpace Ω] (x : Ω → ℕ) (hx : Measurable x) (P : ℕ → Prop) :
                MeasurableSet {ω | P (x ω)} := by
              clear path_est_frozen adv_post_snoc sao_meas_cset sao_meas_cfun sao_meas_pset sao_meas_pfun sao_meas_maxOver sao_meas_add sao_meas_sub sao_meas_mul sao_meas_div sao_meas_smul sao_meas_sq sao_meas_lt sao_meas_width sao_meas_natcast
              exact hx (MeasurableSet.of_discrete (s := {m | P m}))
            have sao_meas_dset (Ω α : Type) [MeasurableSpace Ω] [Countable α] (X : Ω → α) (hX : ∀ a, MeasurableSet {ω | X ω = a}) (P : α → Prop) :
                MeasurableSet {ω | P (X ω)} := by
              clear path_est_frozen adv_post_snoc sao_meas_cfun sao_meas_pset sao_meas_pfun sao_meas_maxOver sao_meas_add sao_meas_sub sao_meas_mul sao_meas_div sao_meas_smul sao_meas_sq sao_meas_lt sao_meas_width sao_meas_natcast sao_meas_natset
              exact sao_meas_cset Ω α X hX (fun a _ => P a) (fun a => MeasurableSet.const (P a))
            have sao_meas_ite (Ω : Type) [MeasurableSpace Ω] (c : Prop) [Decidable c] (f g : Ω → ℝ) (hf : Measurable f) (hg : Measurable g) :
                Measurable fun ω => if c then f ω else g ω := by
              clear path_est_frozen adv_post_snoc sao_meas_cset sao_meas_cfun sao_meas_pset sao_meas_pfun sao_meas_maxOver sao_meas_add sao_meas_sub sao_meas_mul sao_meas_div sao_meas_smul sao_meas_sq sao_meas_lt sao_meas_width sao_meas_natcast sao_meas_natset sao_meas_dset
              exact Measurable.ite (MeasurableSet.const c) hf hg
            have sao_meas_opt (α : Type) (c : Prop) (x : α) (y : Option α) (h1 : c → y = some x) (h2 : ¬ c → y = none) (m : Option α) :
                y = m ↔ (c ∧ some x = m) ∨ (¬ c ∧ none = m) := by
              clear path_est_frozen adv_post_snoc sao_meas_cset sao_meas_cfun sao_meas_pset sao_meas_pfun sao_meas_maxOver sao_meas_add sao_meas_sub sao_meas_mul sao_meas_div sao_meas_smul sao_meas_sq sao_meas_lt sao_meas_width sao_meas_natcast sao_meas_natset sao_meas_dset sao_meas_ite
              by_cases h : c
              · rw [h1 h]
                exact ⟨fun e => Or.inl ⟨h, e⟩, fun e => e.elim (fun e => e.2) (fun e => absurd h e.1)⟩
              · rw [h2 h]
                exact ⟨fun e => Or.inr ⟨h, e⟩, fun e => e.elim (fun e => absurd e.1 h) (fun e => e.2)⟩
            have sao_meas_arm (K : ℕ) (β : ℝ) (i : Fin K) (t : ℕ) (p Ht Hh : Fin K → ℝ) (T : Fin K → ℕ) (s r : Finset (Fin K) × (Fin K → ℕ) × (Fin K → ℝ) × Bool) (hr : r = armStep K β t p Ht Hh T s i) (D : Prop) (hD : D = (i ∈ s.1 ∧ maxOver s.1 Ht - Ht i > 6 * width K β t)) :
                (D → r.1 = s.1.erase i ∧ r.2.1 = Function.update s.2.1 i t ∧
                  r.2.2.1 = Function.update s.2.2.1 i (p i)) ∧
                (¬ D → r.1 = s.1 ∧ r.2.1 = s.2.1 ∧ r.2.2.1 = s.2.2.1) := by
              clear path_est_frozen adv_post_snoc sao_meas_cset sao_meas_cfun sao_meas_pset sao_meas_pfun sao_meas_maxOver sao_meas_add sao_meas_sub sao_meas_mul sao_meas_div sao_meas_smul sao_meas_sq sao_meas_lt sao_meas_width sao_meas_natcast sao_meas_natset sao_meas_dset sao_meas_ite sao_meas_opt
              rw [hr, hD]
              exact ⟨fun h => ⟨if_pos h, if_pos h, if_pos h⟩, fun h => ⟨if_neg h, if_neg h, if_neg h⟩⟩
            have sao_meas_fold (Ω : Type) [MeasurableSpace Ω] (K : ℕ) (β : ℝ) (l : List (Fin K)) (t : Ω → ℕ) (p Ht Hh : Ω → Fin K → ℝ) (T : Ω → Fin K → ℕ) (ht : Measurable t) (hp : ∀ i, Measurable fun ω => p ω i) (hHt : ∀ i, Measurable fun ω => Ht ω i) (hHh : ∀ i, Measurable fun ω => Hh ω i) (hT : ∀ i, Measurable fun ω => T ω i) (u : Ω → Finset (Fin K) × (Fin K → ℕ) × (Fin K → ℝ) × Bool) :
                ∀ (s : Ω → Finset (Fin K) × (Fin K → ℕ) × (Fin K → ℝ) × Bool),
                (u = fun ω => l.foldl (armStep K β (t ω) (p ω) (Ht ω) (Hh ω) (T ω)) (s ω)) →
                (∀ A0, MeasurableSet {ω | (s ω).1 = A0}) → (∀ j, Measurable fun ω => (s ω).2.1 j) →
                (∀ j, Measurable fun ω => (s ω).2.2.1 j) → MeasurableSet {ω | (s ω).2.2.2 = true} →
                (∀ A0, MeasurableSet {ω | (u ω).1 = A0}) ∧ (∀ j, Measurable fun ω => (u ω).2.1 j) ∧
                (∀ j, Measurable fun ω => (u ω).2.2.1 j) ∧ MeasurableSet {ω | (u ω).2.2.2 = true} := by
              clear path_est_frozen adv_post_snoc sao_meas_cset sao_meas_cfun sao_meas_opt
              classical
              induction l with
              | nil =>
                intro s hu hA htau hq hb
                subst hu
                exact ⟨hA, htau, hq, hb⟩
              | cons i l ih =>
                intro s hu hA htau hq hb
                obtain ⟨v, hv⟩ : ∃ v, v = fun ω => armStep K β (t ω) (p ω) (Ht ω) (Hh ω) (T ω) (s ω) i :=
                  ⟨_, rfl⟩
                have ct := sao_meas_natcast Ω t ht
                have hD := (sao_meas_dset Ω (Finset (Fin K)) (fun ω => (s ω).1) hA (fun A0 => i ∈ A0)).inter
                  (sao_meas_lt Ω _ _ (sao_meas_smul Ω _ 6 (sao_meas_width Ω K β _ ct))
                    (sao_meas_sub Ω _ _ (sao_meas_maxOver Ω K (fun ω => (s ω).1) hA Ht hHt) (hHt i)))
                have e := fun ω => sao_meas_arm K β i (t ω) (p ω) (Ht ω) (Hh ω) (T ω) (s ω) (v ω)
                  (congrFun hv ω) _ rfl
                have h1 : ∀ A0, MeasurableSet {ω | (v ω).1 = A0} := fun A0 =>
                  sao_meas_pset Ω _ _ _ _ hD
                    (sao_meas_dset Ω (Finset (Fin K)) (fun ω => (s ω).1) hA (fun B => B.erase i = A0))
                    (hA A0) (fun ω hω => iff_of_eq (congrArg (· = A0) ((e ω).1 hω).1))
                    (fun ω hω => iff_of_eq (congrArg (· = A0) ((e ω).2 hω).1))
                have h2 : ∀ j, Measurable fun ω => (v ω).2.1 j := fun j =>
                  sao_meas_pfun Ω ℕ _ _ _ _ hD (Measurable.ite (MeasurableSet.const (j = i)) ht (htau j))
                    (htau j) (fun ω hω => (congrFun ((e ω).1 hω).2.1 j).trans (Function.update_apply _ _ _ _))
                    (fun ω hω => congrFun ((e ω).2 hω).2.1 j)
                have h3 : ∀ j, Measurable fun ω => (v ω).2.2.1 j := fun j =>
                  sao_meas_pfun Ω ℝ _ _ _ _ hD (sao_meas_ite Ω (j = i) _ _ (hp i) (hq j)) (hq j)
                    (fun ω hω => (congrFun ((e ω).1 hω).2.2 j).trans (Function.update_apply _ _ _ _))
                    (fun ω hω => congrFun ((e ω).2 hω).2.2 j)
                have cT := sao_meas_natcast Ω (fun ω => T ω i) (hT i)
                have ctau := sao_meas_natcast Ω _ (h2 i)
                have cm := sao_meas_natcast Ω (fun ω => min ((v ω).2.1 i) (t ω)) ((h2 i).min ht)
                have hM := sao_meas_sub Ω _ _ (sao_meas_maxOver Ω K (fun ω => (v ω).1) h1 Ht hHt) (hHt i)
                have hiA := sao_meas_dset Ω (Finset (Fin K)) (fun ω => (v ω).1) h1 (fun A0 => i ∉ A0)
                have c1 := sao_meas_smul Ω _ 4 (sao_meas_add Ω _ _
                  (sao_meas_div Ω _ _ (sao_meas_smul Ω _ (K : ℝ) cm) (sao_meas_sq Ω _ ct))
                  (sao_meas_div Ω _ _ (sao_meas_sub Ω _ _ ct cm)
                    (sao_meas_mul Ω _ _ (sao_meas_mul Ω _ _ (h3 i) ctau) ct)))
                have c2 := sao_meas_smul Ω _ 5 (sao_meas_sq Ω _ (sao_meas_div Ω _ _
                  (measurable_const (a := K * Real.log β)) cm))
                have t13 := (sao_meas_natset Ω (fun ω => T ω i) (hT i) (fun m => 1 ≤ m)).inter
                  (sao_meas_lt Ω _ _ (sao_meas_add Ω _ _ (sao_meas_div Ω _ _
                    (measurable_const (a := 2 * Real.log β)) cT).sqrt
                    (sao_meas_add Ω _ _ (sao_meas_mul Ω _ _ c1 (measurable_const (a := Real.log β))) c2).sqrt)
                    (sao_meas_sub Ω _ _ (hHt i) (hHh i)).abs)
                have t14 := hiA.inter ((sao_meas_natset Ω _ (h2 i) (fun m => 2 ≤ m)).inter
                  (sao_meas_lt Ω _ _ (sao_meas_smul Ω _ 10 (sao_meas_width Ω K β _
                    (sao_meas_sub Ω _ _ ctau (measurable_const (a := 1))))) hM))
                have t15 := hiA.inter (measurableSet_le hM (sao_meas_smul Ω _ 2 (sao_meas_width Ω K β _ ctau)))
                refine ih v (by rw [hv]; exact hu) h1 h2 h3 (MeasurableSet.congr (hb.union (t13.union (t14.union t15))) (Set.ext fun ω => ?_))
                rw [hv]
                refine (Iff.trans (Bool.or_eq_true_iff) (or_congr Iff.rfl (Iff.trans decide_eq_true_iff ?_))).symm
                refine or_congr ?_ ?_
                · exact Iff.rfl
                refine or_congr ?_ ?_
                · exact Iff.rfl
                · exact Iff.rfl
            have sao_meas_steq (K : ℕ) (β : ℝ) (s : SAOState K) (a : Fin K) (g : ℝ) (h : s.tau0 = none) (t : ℕ) (Gt Gh : Fin K → ℝ) (T : Fin K → ℕ) (r : Finset (Fin K) × (Fin K → ℕ) × (Fin K → ℝ) × Bool) (ht : t = s.t + 1) (hGt : Gt = fun i => s.Gtil i + if a = i then g / s.p i else 0) (hGh : Gh = fun i => s.Ghat i + if a = i then g else 0) (hT : T = fun i => s.T i + if a = i then 1 else 0) (hr : r = (List.finRange K).foldl (armStep K β t s.p (fun i => Gt i / (t : ℝ))
                  (fun i => Gh i / (T i : ℝ)) T) (s.active, s.tau, s.q, false)) :
                saoStep K β s (a, g) = ⟨t, r.1, r.2.1, r.2.2.1, fun i => if i ∈ r.1 then
                    (1 - ∑ j ∈ Finset.univ \ r.1, r.2.2.1 j * r.2.1 j / ((t : ℝ) + 1)) / r.1.card
                  else r.2.2.1 i * r.2.1 i / ((t : ℝ) + 1), Gt, Gh, T,
                  if r.2.2.2 then some t else none⟩ := by
              clear path_est_frozen adv_post_snoc sao_meas_cset sao_meas_cfun sao_meas_pset sao_meas_pfun sao_meas_maxOver sao_meas_add sao_meas_sub sao_meas_mul sao_meas_div sao_meas_smul sao_meas_sq sao_meas_lt sao_meas_width sao_meas_natcast sao_meas_natset sao_meas_dset sao_meas_ite sao_meas_opt sao_meas_arm sao_meas_fold
              cases s
              cases h
              subst ht hGt hGh hT hr
              rfl
            have sao_meas_state (Ω : Type) [MeasurableSpace Ω] (K n : ℕ) (β : ℝ) (gs : List (Fin K × (Ω → ℝ))) (hgs : ∀ x ∈ gs, Measurable x.2) :
                ∀ u : Ω → SAOState K, (u = fun ω => saoState K n β (gs.map (fun x => (x.1, x.2 ω)))) →
                (Measurable fun ω => (u ω).t) ∧ (∀ A0, MeasurableSet {ω | (u ω).active = A0}) ∧
                  (∀ i, Measurable fun ω => (u ω).tau i) ∧ (∀ i, Measurable fun ω => (u ω).q i) ∧
                  (∀ i, Measurable fun ω => (u ω).p i) ∧ (∀ i, Measurable fun ω => (u ω).Gtil i) ∧
                  (∀ i, Measurable fun ω => (u ω).Ghat i) ∧ (∀ i, Measurable fun ω => (u ω).T i) ∧
                  (∀ m, MeasurableSet {ω | (u ω).tau0 = m}) := by
              clear sao_meas_cset sao_meas_maxOver sao_meas_smul sao_meas_sq sao_meas_lt sao_meas_width sao_meas_dset sao_meas_arm
              induction gs using List.reverseRecOn with
              | nil =>
                intro u hu
                subst hu
                exact ⟨measurable_const, fun A0 => MeasurableSet.const ((SAOState.init K n).active = A0),
                  fun _ => measurable_const,
                  fun _ => measurable_const, fun _ => measurable_const, fun _ => measurable_const,
                  fun _ => measurable_const, fun _ => measurable_const,
                  fun m => MeasurableSet.const ((SAOState.init K n).tau0 = m)⟩
              | append_singleton l x ih =>
                intro u hu
                have hl : ∀ y ∈ l, Measurable y.2 := fun y hy => hgs y (List.mem_append_left _ hy)
                have hx : Measurable x.2 := hgs x (List.mem_append_right _ (List.mem_singleton.mpr rfl))
                obtain ⟨s, hs⟩ : ∃ s, s = fun ω => saoState K n β (l.map (fun x => (x.1, x.2 ω))) := ⟨_, rfl⟩
                have hu' : u = fun ω => saoStep K β (s ω) (x.1, x.2 ω) := by
                  rw [hu, hs]
                  funext ω
                  rw [List.map_append]
                  exact adv_post_snoc K n β [] _ (x.1, x.2 ω)
                obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ih hl s hs
                have e2 : ∀ ω, ¬ (s ω).tau0 = none → u ω = s ω := fun ω hω =>
                  (congrFun hu' ω).trans (path_est_frozen K β (s ω) (x.1, x.2 ω) hω)
                have hD := h9 none
                have m1 := h1.add_const 1
                have m6 := fun i => sao_meas_add Ω _ _ (h6 i) (sao_meas_ite Ω (x.1 = i) _ _ (sao_meas_div Ω _ _ hx (h5 i))
                  (measurable_const (a := (0 : ℝ))))
                have m7 := fun i => sao_meas_add Ω _ _ (h7 i) (sao_meas_ite Ω (x.1 = i) _ _ hx
                    (measurable_const (a := (0 : ℝ))))
                have m8 := fun i => (h8 i).add_const (if x.1 = i then 1 else 0)
                have ct := sao_meas_natcast Ω _ m1
                obtain ⟨r, hr⟩ : ∃ r : Ω → Finset (Fin K) × (Fin K → ℕ) × (Fin K → ℝ) × Bool, r = _ := ⟨_, rfl⟩
                obtain ⟨F1, F2, F3, F4⟩ := sao_meas_fold Ω K β (List.finRange K) _ (fun ω => (s ω).p) _ _
                  _ m1 h5 (fun i => sao_meas_div Ω _ _ (m6 i) ct)
                  (fun i => sao_meas_div Ω _ _ (m7 i) (sao_meas_natcast Ω _ (m8 i))) m8 r
                  (fun ω => ((s ω).active, (s ω).tau, (s ω).q, false)) hr h2 h3 h4
                  (MeasurableSet.const (false = true))
                have e := fun ω hω => (congrFun hu' ω).trans (sao_meas_steq K β (s ω) x.1 (x.2 ω) hω _ _ _ _ (r ω)
                  rfl rfl rfl rfl (congrFun hr ω))
                have ct1 := sao_meas_add Ω _ _ ct (measurable_const (a := 1))
                have hterm := fun j => sao_meas_div Ω _ _
                  (sao_meas_mul Ω _ _ (F3 j) (sao_meas_natcast Ω _ (F2 j))) ct1
                have m5 := fun i => sao_meas_cfun Ω (Finset (Fin K)) ℝ (fun ω => (r ω).1) F1 _ (fun A =>
                    sao_meas_ite Ω (i ∈ A) _ _
                      (sao_meas_div Ω _ _ (sao_meas_sub Ω _ _ (measurable_const (a := 1))
                        (Finset.measurable_fun_sum (Finset.univ \ A) (fun j _ => hterm j)))
                          (measurable_const (a := (A.card : ℝ)))) (hterm i))
                refine ⟨?_, fun A0 => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_,
                  fun i => ?_, fun m => ?_⟩
                · exact sao_meas_pfun Ω ℕ _ _ _ _ hD m1 h1 (fun ω h => congrArg SAOState.t (e ω h))
                    (fun ω h => congrArg SAOState.t (e2 ω h))
                · exact sao_meas_pset Ω _ _ _ _ hD (F1 A0) (h2 A0)
                    (fun ω h => by rw [e ω h]) (fun ω h => by rw [e2 ω h])
                · exact sao_meas_pfun Ω ℕ _ _ _ _ hD (F2 i) (h3 i)
                    (fun ω h => congrArg (fun y => SAOState.tau y i) (e ω h))
                    (fun ω h => congrArg (fun y => SAOState.tau y i) (e2 ω h))
                · exact sao_meas_pfun Ω ℝ _ _ _ _ hD (F3 i) (h4 i)
                    (fun ω h => congrArg (fun y => SAOState.q y i) (e ω h))
                    (fun ω h => congrArg (fun y => SAOState.q y i) (e2 ω h))
                · exact sao_meas_pfun Ω ℝ _ _ _ _ hD (m5 i) (h5 i)
                    (fun ω h => congrArg (fun y => SAOState.p y i) (e ω h))
                    (fun ω h => congrArg (fun y => SAOState.p y i) (e2 ω h))
                · exact sao_meas_pfun Ω ℝ _ _ _ _ hD (m6 i) (h6 i)
                    (fun ω h => congrArg (fun y => SAOState.Gtil y i) (e ω h))
                    (fun ω h => congrArg (fun y => SAOState.Gtil y i) (e2 ω h))
                · exact sao_meas_pfun Ω ℝ _ _ _ _ hD (m7 i) (h7 i)
                    (fun ω h => congrArg (fun y => SAOState.Ghat y i) (e ω h))
                    (fun ω h => congrArg (fun y => SAOState.Ghat y i) (e2 ω h))
                · exact sao_meas_pfun Ω ℕ _ _ _ _ hD (m8 i) (h8 i)
                    (fun ω h => congrArg (fun y => SAOState.T y i) (e ω h))
                    (fun ω h => congrArg (fun y => SAOState.T y i) (e2 ω h))
                · exact sao_meas_pset Ω _ _ _ _ hD
                    ((F4.inter (sao_meas_natset Ω _ m1 (fun y => some y = m))).union
                      (F4.compl.inter (MeasurableSet.const (none = m)))) (h9 m)
                    (fun ω h => sao_meas_opt _ _ _ _ (fun c => (congrArg SAOState.tau0 (e ω h)).trans (if_pos c))
                      (fun c => (congrArg SAOState.tau0 (e ω h)).trans (if_neg c)) m)
                    (fun ω h => by rw [e2 ω h])
            have sao_meas_exp3P (Ω : Type) [MeasurableSpace Ω] (K : ℕ) (prm : Exp3PParams) (gs : List (Fin K × (Ω → ℝ))) (hgs : ∀ x ∈ gs, Measurable x.2) :
                ∀ u : Ω → (Fin K → ℝ) × (Fin K → ℝ),
                  (∀ ω, u ω = exp3PState K prm (gs.map (fun x => (x.1, x.2 ω)))) →
                  (∀ i, Measurable fun ω => (u ω).1 i) ∧ (∀ i, Measurable fun ω => (u ω).2 i) := by
              clear path_est_frozen adv_post_snoc sao_meas_cset sao_meas_cfun sao_meas_pset sao_meas_pfun sao_meas_maxOver sao_meas_sub sao_meas_mul sao_meas_sq sao_meas_lt sao_meas_width sao_meas_natcast sao_meas_natset sao_meas_dset sao_meas_opt sao_meas_arm sao_meas_fold sao_meas_steq sao_meas_state
              induction gs using List.reverseRecOn with
              | nil =>
                intro u hu
                obtain rfl := funext hu
                exact ⟨fun _ => measurable_const, fun _ => measurable_const⟩
              | append_singleton l x ih =>
                intro u hu
                have hl : ∀ y ∈ l, Measurable y.2 := fun y hy => hgs y (List.mem_append_left _ hy)
                have hx : Measurable x.2 := hgs x (List.mem_append_right _ (List.mem_singleton.mpr rfl))
                obtain ⟨s, hs⟩ : ∃ s : Ω → (Fin K → ℝ) × (Fin K → ℝ),
                    ∀ ω, s ω = exp3PState K prm (l.map (fun x => (x.1, x.2 ω))) := ⟨_, fun _ => rfl⟩
                obtain ⟨h1, h2⟩ := ih hl s hs
                have e : u = fun ω => exp3PStep K prm (s ω) (x.1, x.2 ω) := by
                  funext ω
                  rw [hu, hs]
                  unfold exp3PState
                  rw [List.map_append, List.foldl_append]
                  rfl
                have k2 : ∀ i, Measurable fun ω => (u ω).2 i := by
                  intro i
                  rw [e]
                  exact sao_meas_add Ω _ _ (h2 i) (sao_meas_div Ω _ _ (sao_meas_add Ω _ _
                    (sao_meas_ite Ω (x.1 = i) _ _ hx measurable_const) measurable_const) (h1 i))
                refine ⟨fun i => ?_, k2⟩
                have hexp := fun j => (sao_meas_smul Ω _ prm.eta (k2 j)).exp
                have k1 := sao_meas_add Ω _ _ (sao_meas_div Ω _ _ (sao_meas_smul Ω _ (1 - prm.gamma) (hexp i))
                  (Finset.measurable_fun_sum Finset.univ (fun j _ => hexp j)))
                  (measurable_const (a := prm.gamma / K))
                rw [e] at k1 ⊢
                exact k1
            have sao_meas_sao (Ω : Type) [MeasurableSpace Ω] (K n : ℕ) (β : ℝ) (gs : List (Fin K × (Ω → ℝ))) (hgs : ∀ x ∈ gs, Measurable x.2) (i : Fin K) (h : Ω → History K) (hh : ∀ ω, h ω = gs.map (fun x => (x.1, x.2 ω))) :
                Measurable fun ω => sao K n β (h ω) i := by
              clear path_est_frozen adv_post_snoc sao_meas_cset sao_meas_pset sao_meas_pfun sao_meas_maxOver sao_meas_add sao_meas_sub sao_meas_mul sao_meas_div sao_meas_smul sao_meas_sq sao_meas_lt sao_meas_width sao_meas_natcast sao_meas_natset sao_meas_dset sao_meas_ite sao_meas_opt sao_meas_arm sao_meas_fold sao_meas_steq
              obtain rfl := funext hh
              obtain ⟨-, -, -, -, k5, -, -, -, k9⟩ := sao_meas_state Ω K n β gs hgs _ rfl
              refine sao_meas_cfun Ω (Option ℕ) ℝ
                (fun ω => (saoState K n β (gs.map (fun x : Fin K × (Ω → ℝ) => (x.1, x.2 ω)))).tau0) k9
                (fun m ω => (match m with
                  | none => (saoState K n β (gs.map (fun x : Fin K × (Ω → ℝ) => (x.1, x.2 ω)))).p
                  | some τ₀ => exp3P K (exp3PTuned K (n - τ₀) (K / β))
                    ((gs.map (fun x : Fin K × (Ω → ℝ) => (x.1, x.2 ω))).drop τ₀)) i) ?_
              intro m
              cases m with
              | none => exact k5 i
              | some τ₀ =>
                have h := (sao_meas_exp3P Ω K (exp3PTuned K (n - τ₀) (K / β)) (gs.drop τ₀)
                  (fun x hx => hgs x (List.mem_of_mem_drop hx)) _ (fun _ => rfl)).1 i
                simp only [List.map_drop] at h
                exact h
            have sao_meas_hist (K n : ℕ) (I : Fin n → Fin K) (r : ℕ) :
                ∃ gs : List (Fin K × ((Fin n → Fin K → ℝ) → ℝ)), (∀ x ∈ gs, Measurable x.2) ∧
                  ∀ ω, (history (tableAdv ω) I).take r = gs.map (fun x => (x.1, x.2 ω)) := by
              clear path_est_frozen adv_post_snoc sao_meas_cset sao_meas_cfun sao_meas_pset sao_meas_pfun sao_meas_maxOver sao_meas_add sao_meas_sub sao_meas_mul sao_meas_div sao_meas_smul sao_meas_sq sao_meas_lt sao_meas_width sao_meas_natcast sao_meas_natset sao_meas_dset sao_meas_ite sao_meas_opt sao_meas_arm sao_meas_fold sao_meas_steq sao_meas_state sao_meas_exp3P sao_meas_sao
              refine ⟨(List.ofFn (fun k : Fin n => (I k, fun ω : Fin n → Fin K → ℝ => ω k (I k)))).take r,
                fun x hx => ?_, fun ω => ?_⟩
              · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take hx)
                exact (measurable_pi_apply (I k)).comp (measurable_pi_apply k)
              · rw [List.map_take, List.map_ofFn]
                refine congrArg (List.take r) (congrArg List.ofFn (funext fun k => congrArg (Prod.mk (I k)) ?_))
                have hlen : ((List.ofFn I).take (k : ℕ)).length = (k : ℕ) := by
                  rw [List.length_take, List.length_ofFn]
                  exact min_eq_left (le_of_lt k.isLt)
                have hlt : ((List.ofFn I).take (k : ℕ)).length < n := lt_of_eq_of_lt hlen k.isLt
                exact (dif_pos hlt).trans (congrArg (fun q => ω q (I k)) (Fin.ext hlen))
            intro K n β I r i
            clear path_est_frozen adv_post_snoc sao_meas_cset sao_meas_cfun sao_meas_pset sao_meas_pfun sao_meas_maxOver sao_meas_add sao_meas_sub sao_meas_mul sao_meas_div sao_meas_smul sao_meas_sq sao_meas_lt sao_meas_width sao_meas_natcast sao_meas_natset sao_meas_ite sao_meas_opt sao_meas_arm sao_meas_fold sao_meas_steq sao_meas_exp3P
            obtain ⟨gs, hgs, hh⟩ := sao_meas_hist K n I r
            obtain ⟨-, k2, k3, k4, k5, k6, k7, k8, k9⟩ := sao_meas_state (Fin n → Fin K → ℝ) K n β gs hgs
              _ (funext fun ω => congrArg (saoState K n β) (hh ω))
            exact ⟨sao_meas_dset (Fin n → Fin K → ℝ) (Finset (Fin K)) _ k2 (fun A => i ∈ A), k9 none,
              k3 i, k8 i, k4 i, k5 i, k6 i, k7 i, sao_meas_sao (Fin n → Fin K → ℝ) K n β gs hgs i _ hh⟩
          have sto_super : ∀ (K n : ℕ) (π : Policy K) (hp : ∀ h i, 0 ≤ π h i) (ν : Fin K → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (hν : ∀ i, ν i (Set.Icc 0 1)ᶜ = 0) (Y : History K → Fin K → ℝ → ℝ) (hY : ∀ h : History K, (∀ x ∈ h, x.2 ∈ Set.Icc (0 : ℝ) 1) →
                ∑ a, ENNReal.ofReal (π h a) * ∫⁻ g, ENNReal.ofReal (Real.exp (Y h a g)) ∂(ν a) ≤ 1) (hmπ : ∀ (I : Fin n → Fin K) (r : Fin n) (a : Fin K),
                Measurable fun ω : Fin n → Fin K → ℝ => probAt π (tableAdv ω) I ((r : ℕ) + 1) a) (hmY : ∀ (I : Fin n → Fin K) (r : Fin n),
                Measurable fun ω : Fin n → Fin K → ℝ =>
                  Y ((history (tableAdv ω) I).take (r : ℕ)) (I r) (ω r (I r))),
              ∫⁻ ω, ∑ I : Fin n → Fin K, ENNReal.ofReal (pathProb π (tableAdv ω) I *
                Real.exp (∑ r : Fin n, Y ((history (tableAdv ω) I).take (r : ℕ)) (I r) (ω r (I r))))
                ∂(rewardTableMeasure n ν) ≤ 1 := by
            clear sao_step sao_inv sao_prob path_step path_est_filter path_est_notmem path_est_sum path_est_card path_est_frozen path_est_step path_est_gen path_est path_prob_reward path_prob_history path_prob_cons path_prob_sum path_prob_total path_prob path_tower adv_mgf exp3P_regret adv_post_filter adv_post_cons adv_post_zero adv_post_empty adv_post_snoc adv_post_frozen adv_post_late adv_post_core adv_post adv_conc adv_path adv_mid adv_final sao_meas
            have sto_super_reward (K n : ℕ) (ω : Fin n → Fin K → ℝ) (I : Fin n → Fin K) (r : Fin n)
                (i : Fin K) : reward (tableAdv ω) I r i = ω r i := by
              have hl : ((List.ofFn I).take (r : ℕ)).length = (r : ℕ) := by
                rw [List.length_take, List.length_ofFn]
                exact min_eq_left r.2.le
              unfold reward tableAdv
              rw [dif_pos (hl.trans_lt r.2)]
              exact congrFun (congrArg ω (Fin.ext hl)) i
            have sto_super_hist (K n : ℕ) (ω0 : Fin K → ℝ) (ω' : Fin n → Fin K → ℝ) (a : Fin K)
                (I' : Fin n → Fin K) :
                history (tableAdv (Fin.cons ω0 ω' : Fin (n + 1) → Fin K → ℝ))
                  (Fin.cons a I' : Fin (n + 1) → Fin K) = (a, ω0 a) :: history (tableAdv ω') I' := by
              unfold history
              rw [List.ofFn_succ]
              refine congrArg₂ List.cons ?_ (congrArg List.ofFn (funext fun r => ?_))
              · rw [sto_super_reward]
                rfl
              · rw [sto_super_reward, sto_super_reward]
                rfl
            have sto_super_consmeas (K n : ℕ) (ω0 : Fin K → ℝ) :
                Measurable fun ω' : Fin n → Fin K → ℝ => (Fin.cons ω0 ω' : Fin (n + 1) → Fin K → ℝ) := by
              clear sto_super_reward sto_super_hist
              refine measurable_pi_iff.2 fun i => ?_
              refine Fin.cases ?_ (fun j => ?_) i
              · exact measurable_const
              · exact measurable_pi_apply j
            have sto_super_peel (n : ℕ) (E : Type) [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ] (F : (Fin (n + 1) → E) → ENNReal) :
                ∫⁻ ω, F ω ∂(Measure.pi fun _ : Fin (n + 1) => μ) ≤
                  ∫⁻ x, ∫⁻ ω', F (Fin.cons x ω') ∂(Measure.pi fun _ : Fin n => μ) ∂μ := by
              clear sto_super_reward sto_super_hist sto_super_consmeas
              have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
              rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) F]
              refine (lintegral_prod_le _).trans (le_of_eq ?_)
              exact lintegral_congr fun x => lintegral_congr fun ω' =>
                congrArg F (funext (Fin.cases rfl fun _ => rfl))
            have sto_super_sum (K n : ℕ) (F : (Fin (n + 1) → Fin K) → ENNReal) :
                ∑ I, F I = ∑ a : Fin K, ∑ I' : Fin n → Fin K, F (Fin.cons a I') := by
              clear sto_super_reward sto_super_hist sto_super_consmeas sto_super_peel
              rw [← Fintype.sum_prod_type' (fun (a : Fin K) (I' : Fin n → Fin K) =>
                F (Fin.cons a I' : Fin (n + 1) → Fin K))]
              exact ((Fin.consEquiv (fun _ : Fin (n + 1) => Fin K)).sum_comp F).symm
            have sto_super_first (K : ℕ) (ν : Fin K → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (c : Fin K → ENNReal) (y : Fin K → ℝ → ENNReal) (hm : ∀ a, Measurable (y a)) :
                ∫⁻ ω0, ∑ a, c a * y a (ω0 a) ∂(Measure.pi ν) = ∑ a, c a * ∫⁻ g, y a g ∂(ν a) := by
              clear sto_super_reward sto_super_hist sto_super_consmeas sto_super_peel sto_super_sum
              have hm' : ∀ a, Measurable fun ω0 : Fin K → ℝ => y a (ω0 a) := fun a =>
                (hm a).comp (measurable_pi_apply a)
              refine (lintegral_finsetSum _ fun a _ => measurable_const.mul (hm' a)).trans
                (Finset.sum_congr rfl fun a _ => (lintegral_const_mul _ (hm' a)).trans ?_)
              rw [(measurePreserving_eval ν a).lintegral_comp (hm a)]
            have sto_super_ae (K : ℕ) (ν : Fin K → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (hν : ∀ i, ν i (Set.Icc 0 1)ᶜ = 0) :
                ∀ᵐ ω0 ∂(Measure.pi ν), ∀ a, ω0 a ∈ Set.Icc (0 : ℝ) 1 := by
              clear sto_super_reward sto_super_hist sto_super_consmeas sto_super_peel sto_super_sum sto_super_first
              exact ae_all_iff.2 fun a =>
                (measurePreserving_eval ν a).quasiMeasurePreserving.ae (ae_iff.2 (hν a))
            have sto_super_split (p q x y : ℝ) (hp : 0 ≤ p) :
                ENNReal.ofReal (p * q * Real.exp (x + y)) =
                  ENNReal.ofReal p * ENNReal.ofReal (Real.exp x) * ENNReal.ofReal (q * Real.exp y) := by
              clear sto_super_reward sto_super_hist sto_super_consmeas sto_super_peel sto_super_sum sto_super_first sto_super_ae
              rw [← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_mul (mul_nonneg hp (Real.exp_nonneg x)),
                Real.exp_add, mul_mul_mul_comm]
            intro K n π hp ν _ hν Y hY hmπ hmY
            clear sto_super_reward
            obtain ⟨Z, hZ⟩ : ∃ Z : (n : ℕ) → Policy K → (History K → Fin K → ℝ → ℝ) →
                (Fin n → Fin K → ℝ) → ENNReal, ∀ n π Y ω, Z n π Y ω = ∑ I : Fin n → Fin K,
                  ENNReal.ofReal (pathProb π (tableAdv ω) I *
                Real.exp (∑ r : Fin n, Y ((history (tableAdv ω) I).take (r : ℕ)) (I r) (ω r (I r)))) :=
              ⟨fun n π Y ω => _, fun _ _ _ _ => rfl⟩
            obtain ⟨Q, hQ⟩ : ∃ Q : (n : ℕ) → Policy K → (History K → Fin K → ℝ → ℝ) → Prop,
                ∀ n π Y, Q n π Y ↔ ∀ (I : Fin n → Fin K) (r : Fin n),
                  (Measurable fun ω : Fin n → Fin K → ℝ => π ((history (tableAdv ω) I).take (r : ℕ)) (I r)) ∧
                  Measurable fun ω : Fin n → Fin K → ℝ =>
                    Y ((history (tableAdv ω) I).take (r : ℕ)) (I r) (ω r (I r)) :=
              ⟨fun n π Y => _, fun _ _ _ => Iff.rfl⟩
            have hZm : ∀ n π Y, Q n π Y → Measurable (Z n π Y) := by
              intro n π Y h
              rw [hQ] at h
              rw [funext (hZ n π Y)]
              exact Finset.measurable_sum _ fun I _ => ENNReal.measurable_ofReal.comp
                (Measurable.mul (Finset.measurable_prod _ fun r _ => (h I r).1)
                  (Real.measurable_exp.comp (Finset.measurable_sum _ fun r _ => (h I r).2)))
            have hQs : ∀ n π Y (ω0 : Fin K → ℝ) a, Q (n + 1) π Y →
                Q n (fun h => π ((a, ω0 a) :: h)) (fun h => Y ((a, ω0 a) :: h)) := by
              intro n π Y ω0 a h
              rw [hQ] at h
              rw [hQ]
              intro I r
              have h' := h (Fin.cons a I) r.succ
              have hc := sto_super_consmeas K n ω0
              have h1 := h'.1.comp hc
              have h2 := h'.2.comp hc
              simp only [Function.comp_def, sto_super_hist] at h1 h2
              exact ⟨h1, h2⟩
            have hZs : ∀ n (π : Policy K) (Y : History K → Fin K → ℝ → ℝ) (ω0 : Fin K → ℝ) ω', (∀ a, 0 ≤ π [] a) →
                Z (n + 1) π Y (Fin.cons ω0 ω') = ∑ a, ENNReal.ofReal (π [] a) *
                  ENNReal.ofReal (Real.exp (Y [] a (ω0 a))) *
                  Z n (fun h => π ((a, ω0 a) :: h)) (fun h => Y ((a, ω0 a) :: h)) ω' := by
              intro n π Y ω0 ω' hp
              rw [hZ, sto_super_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [hZ, Finset.mul_sum]
              refine Finset.sum_congr rfl fun I' _ => ?_
              unfold pathProb probAt
              rw [Fin.prod_univ_succ, Fin.sum_univ_succ, sto_super_hist]
              exact sto_super_split _ _ _ _ (hp a)
            have hq : Q n π Y := (hQ n π Y).2 fun I r => ⟨hmπ I r (I r), hmY I r⟩
            refine (lintegral_congr fun ω => (hZ n π Y ω).symm).trans_le ?_
            clear hmπ hmY
            unfold rewardTableMeasure
            induction n generalizing π Y with
            | zero =>
              have hone : ∀ ω, Z 0 π Y ω = 1 := by
                intro ω
                rw [hZ, Fintype.sum_unique]
                unfold pathProb
                rw [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty, Real.exp_zero, one_mul,
                  ENNReal.ofReal_one]
              rw [lintegral_congr hone]
              rw [lintegral_one, measure_univ]
            | succ n ih =>
              refine (@sto_super_peel n _ _ _ _ _).trans ?_
              have hm0 : ∀ a, Measurable (Y [] a) := fun a =>
                Measurable.comp (g := fun ω : Fin (n + 1) → Fin K → ℝ => Y [] a (ω 0 a))
                  (f := fun g _ _ => g) ((hQ _ _ _).1 hq (fun _ => a) 0).2
                  (measurable_pi_iff.2 fun _ => measurable_pi_iff.2 fun _ => measurable_id)
              refine (lintegral_mono_ae ((sto_super_ae K ν hν).mono fun ω0 hω0 => ?_)).trans
                ((sto_super_first K ν _ (fun a g => ENNReal.ofReal (Real.exp (Y [] a g))) fun a =>
                    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hm0 a))).trans_le
                  (hY [] fun x hx => absurd hx List.not_mem_nil))
              refine (lintegral_congr fun ω' => hZs n π Y ω0 ω' (hp [])).trans_le ?_
              refine (lintegral_finsetSum _ fun a _ => measurable_const.mul (hZm _ _ _ (hQs n π Y ω0 a hq))).trans_le
                (Finset.sum_le_sum fun a _ => ?_)
              refine (lintegral_const_mul _ (hZm _ _ _ (hQs n π Y ω0 a hq))).trans_le
                (mul_le_of_le_one_right' (ih _ (fun h i => hp _ i) _ (fun h hh => hY _ ?_)
                  (hQs n π Y ω0 a hq)))
              intro x hx
              rcases List.mem_cons.1 hx with hx | hx
              · rw [hx]
                exact hω0 a
              · exact hh x hx
          have bernstein_step : ∀ (K : ℕ) (p : Fin K → ℝ) (hp : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1) (ν : Fin K → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (hν : ∀ i, ν i (Set.Icc 0 1)ᶜ = 0) (i : Fin K) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (lam : ℝ) (hl : 0 ≤ lam) (hl3 : lam / p i < 3),
              ∑ a, ENNReal.ofReal (p a) * ∫⁻ g, ENNReal.ofReal (Real.exp
                (lam * (σ * ((if a = i then g / p i else 0) - mean ν i)) -
                  lam ^ 2 / (2 * p i * (1 - lam / p i / 3)))) ∂(ν a) ≤ 1 := by
            clear sao_step sao_inv sao_prob path_step path_est_filter path_est_notmem path_est_sum path_est_card path_est_frozen path_est_step path_est_gen path_est path_prob_reward path_prob_history path_prob_cons path_prob_sum path_prob_total path_prob path_tower adv_mgf exp3P_regret adv_post_filter adv_post_cons adv_post_zero adv_post_empty adv_post_snoc adv_post_frozen adv_post_late adv_post_core adv_post adv_conc adv_path adv_mid adv_final sao_meas sto_super
            have bernstein_step_scalar (x y r : ℝ) (hr : y / 3 = r) (h3 : r < 1) (h1 : 0 < 1 - r)
                (hxy : x ≤ y) (hy : 0 ≤ y) (h4 : 0 ≤ r) :
                Real.exp x ≤ 1 + x + x ^ 2 * (2 * (1 - r))⁻¹ := by
              have t2 : (0 : ℝ) < 2 := Nat.ofNat_pos
              have hx2 := even_two.pow_nonneg x
              rw [mul_inv, ← mul_assoc]
              rcases le_total 0 x with hx | hx
              · have h2 := (hasSum_nat_add_iff' 2).2 (NormedSpace.expSeries_div_hasSum_exp x)
                have h5 := hasSum_le (fun k => ?_) h2
                  ((hasSum_geometric_of_lt_one h4 h3).mul_left (x ^ 2 * 2⁻¹))
                · rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, Nat.factorial_zero,
                    Nat.factorial_one, Nat.cast_one, div_one, div_one, ← Real.exp_eq_exp_ℝ] at h5
                  exact sub_le_iff_le_add'.1 h5
                · have h7 := Nat.cast_le (α := ℝ).2 (Nat.factorial_mul_pow_le_factorial (m := 2) (n := k))
                  rw [Nat.cast_mul, Nat.cast_pow, add_comm 2 k] at h7
                  rw [← hr, div_pow, ← div_eq_mul_inv, div_mul_div_comm, add_comm k 2, pow_add, add_comm 2 k]
                  have h8 := pow_le_pow_left₀ hx hxy k
                  have h9 := mul_pos t2 (pow_pos (Nat.ofNat_pos (n := 3) (α := ℝ)) k)
                  exact div_le_div₀ (mul_nonneg hx2 (pow_nonneg hy k))
                    (mul_le_mul_of_nonneg_left h8 hx2) h9 h7
              · have h0 := mul_nonneg hx2 (inv_pos.2 t2).le
                have h5 := (one_le_inv₀ h1).2 (sub_le_self 1 h4)
                have h6 := Real.quadratic_le_exp_of_nonneg (neg_nonneg.2 hx)
                rw [Real.exp_neg, neg_sq, div_eq_mul_inv] at h6
                have h10 := inv_mul_cancel_right₀ t2.ne' (x ^ 2)
                generalize x ^ 2 * 2⁻¹ = s at h0 h6 h10 ⊢
                have h8 := add_pos_of_pos_of_nonneg
                  (add_pos_of_pos_of_nonneg (zero_lt_one' ℝ) (neg_nonneg.2 hx)) h0
                have h9 := (inv_le_iff_one_le_mul₀ (b := 1 + x + s) h8).2 (by
                  linear_combination mul_self_nonneg s - h10)
                have h11 := (le_inv_comm₀ h8 (Real.exp_pos x)).1 h6
                exact (h11.trans h9).trans (add_le_add_right (le_mul_of_one_le_right h0 h5) _)
            have bernstein_step_affine (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρ : ρ (Set.Icc 0 1)ᶜ = 0) :
                ∫ x, x ∂ρ ∈ Set.Icc (0 : ℝ) 1 ∧
                ∀ (f : ℝ → ℝ) (A B : ℝ), (∀ g, 0 ≤ f g) → (∀ g ∈ Set.Icc (0 : ℝ) 1, f g ≤ A + B * g) →
                ∫⁻ g, ENNReal.ofReal (f g) ∂ρ ≤ ENNReal.ofReal (A + B * ∫ x, x ∂ρ) := by
              clear bernstein_step_scalar
              have hρ' := mem_ae_iff.2 hρ
              have hi := Integrable.of_mem_Icc 0 1 aemeasurable_id hρ'
              refine ⟨(convex_Icc (𝕜 := ℝ) 0 1).integral_mem isClosed_Icc hρ' hi, fun f A B hf0 hf => ?_⟩
              have hi := hi.const_mul B
              have h0 := Filter.mem_of_superset hρ' hf
              have h2 := (integrable_const A).add hi
              have h1 := integral_add (integrable_const A) hi
              rw [integral_const_mul, integral_const, probReal_univ, one_smul] at h1
              refine le_trans (lintegral_mono_ae (Filter.Eventually.mono h0 fun g hg =>
                ENNReal.ofReal_le_ofReal hg)) (((ofReal_integral_eq_lintegral_ofReal h2
                  (Filter.Eventually.mono h0 fun g hg => (hf0 g).trans hg)).symm.trans
                    (congrArg ENNReal.ofReal h1)).le)
            have bernstein_step_sum (K : ℕ) (p : Fin K → ℝ) (hp : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1) (i : Fin K) (c : Fin K → ENNReal) (R S : ℝ) (hR : 0 ≤ R) (hQ : 0 ≤ R + S) (hi : c i ≤ ENNReal.ofReal (R + S)) (hne : ∀ a, a ≠ i → c a ≤ ENNReal.ofReal R) (hQR : R + p i * S ≤ 1) :
                ∑ a, ENNReal.ofReal (p a) * c a ≤ 1 := by
              clear bernstein_step_scalar bernstein_step_affine
              have h1 : ∀ a, 0 ≤ p a * R + (if a = i then p a * S else 0) ∧ ENNReal.ofReal (p a) * c a ≤
                  ENNReal.ofReal (p a * R + if a = i then p a * S else 0) := by
                intro a
                by_cases h : a = i
                · rw [if_pos h, ← mul_add, ENNReal.ofReal_mul (hp a).le, h]
                  exact ⟨mul_nonneg (hp i).le hQ, mul_le_mul_right hi _⟩
                · rw [if_neg h, add_zero, ENNReal.ofReal_mul (hp a).le]
                  exact ⟨mul_nonneg (hp a).le hR, mul_le_mul_right (hne a h) _⟩
              refine (Finset.sum_le_sum fun a _ => (h1 a).2).trans ?_
              rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => (h1 a).1, Finset.sum_add_distrib,
                ← Finset.sum_mul, hp1, one_mul, Finset.sum_ite_eq' Finset.univ i (fun a => p a * S),
                if_pos (Finset.mem_univ i)]
              exact ENNReal.ofReal_le_one.2 hQR
            have bernstein_step_core (a b c μ P D E : ℝ) (hb : P * a * μ = b) (hD : 0 ≤ D) (hc : a * b ≤ c) (hE0 : 0 < E) (hE : c * D + 1 ≤ E) :
                ∃ A B,
                (∀ g ∈ Set.Icc (0 : ℝ) 1, ∀ x, a * g - b = x → ∀ e, e ≤ 1 + x + x ^ 2 * D →
                  e / E ≤ A + B * g) ∧ A + P * (B * μ) ≤ 1 := by
              clear bernstein_step_scalar bernstein_step_affine bernstein_step_sum
              refine ⟨(1 - b + b * b * D) / E, (a + a * D * (a - b - b)) / E, ?_, ?_⟩
              · intro g hg x hx e he
                rw [div_mul_eq_mul_div, ← add_div]
                have h1 := mul_le_mul_of_nonneg_left hg.2
                  (mul_nonneg (mul_nonneg hD (mul_self_nonneg a)) hg.1)
                rw [← hx] at he
                refine div_le_div_of_nonneg_right ?_ hE0.le
                linear_combination he + h1
              · rw [div_mul_eq_mul_div, ← mul_div_assoc, ← add_div, div_le_one hE0]
                have h1 := mul_le_mul_of_nonneg_left hc hD
                have h2 := mul_nonneg hD (mul_self_nonneg b)
                linear_combination hE + h1 + h2 + (1 + D * (a - b - b)) * hb
            intro K p hp hp1 ν _ hν i σ hσ lam hl hl3
            have hP0 := hp i
            have hP1 : p i ≤ 1 := hp1 ▸ Finset.single_le_sum (fun a _ => (hp a).le) (Finset.mem_univ i)
            obtain ⟨hm, haff⟩ := bernstein_step_affine (ν i) (hν i)
            unfold mean
            generalize (∫ x, x ∂(ν i)) = μ at hm haff ⊢
            have hq1 := (one_le_inv₀ hP0).2 hP1
            have hq0 := zero_le_one.trans hq1
            have hy0 := div_nonneg hl hP0.le
            have t2 : (0 : ℝ) < 2 := Nat.ofNat_pos
            have t3 : (0 : ℝ) < 3 := Nat.ofNat_pos
            have hr0 := div_nonneg hy0 t3.le
            have hr1 := (div_lt_one t3).2 hl3
            generalize hr : lam / p i / 3 = r at hr0 hr1 ⊢
            have hr2 : 0 < 1 - r := by linear_combination hr1
            have hX : ∀ g ∈ Set.Icc (0 : ℝ) 1, lam * (σ * (g / p i - μ)) ≤ lam / p i := by
              intro g hg
              rw [div_eq_mul_inv, div_eq_mul_inv]
              refine mul_le_mul_of_nonneg_left ?_ hl
              rcases hσ with h | h
              · rw [h, one_mul]
                exact (sub_le_self _ hm.1).trans (mul_le_of_le_one_left hq0 hg.2)
              · rw [h, neg_one_mul, neg_sub]
                exact (sub_le_self _ (mul_nonneg hg.1 hq0)).trans (hm.2.trans hq1)
            rw [mul_right_comm, ← div_div, div_eq_mul_inv _ (p i), div_eq_mul_inv (_ ^ 2), mul_right_comm]
            obtain ⟨A, B, h1, h2⟩ := bernstein_step_core (lam * σ * (p i)⁻¹) (lam * σ * μ)
              (lam ^ 2 * (p i)⁻¹) μ (p i) _ _ (by rw [mul_left_comm, mul_inv_cancel₀ hP0.ne', mul_one])
              (inv_pos.2 (mul_pos t2 hr2)).le (by
                rw [mul_mul_mul_comm, mul_mul_mul_comm lam, mul_self_eq_one_iff.2 hσ, mul_one, ← sq, ← mul_assoc]
                exact mul_le_of_le_one_right (mul_nonneg (even_two.pow_nonneg lam) hq0) hm.2)
              (Real.exp_pos _) (Real.add_one_le_exp _)
            have hpt := fun g hg => h1 g hg _ (by
                rw [div_eq_mul_inv, ← mul_assoc, mul_sub, mul_comm g, ← mul_assoc]) _
              (bernstein_step_scalar _ _ r hr hr1 hr2 (hX g hg) hy0 hr0)
            have hR := hpt 0 ⟨le_rfl, zero_le_one⟩
            rw [mul_zero, add_zero, zero_div] at hR
            refine bernstein_step_sum K p hp hp1 i _ A (B * μ)
              ((div_pos (Real.exp_pos _) (Real.exp_pos _)).le.trans hR)
              ((div_pos (Real.exp_pos _) (Real.exp_pos _)).le.trans (hpt μ hm)) ?_ ?_ h2
            · refine le_trans (le_of_eq (lintegral_congr fun g => ?_))
                (haff _ A B (fun g => (div_pos (Real.exp_pos _) (Real.exp_pos _)).le) hpt)
              rw [if_pos rfl, Real.exp_sub]
            · intro a ha
              simp only [if_neg ha]
              rw [lintegral_const, measure_univ, mul_one, Real.exp_sub]
              exact ENNReal.ofReal_le_ofReal hR
          have hoeffding_step : ∀ (K : ℕ) (p : Fin K → ℝ) (hp : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1) (ν : Fin K → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (hν : ∀ i, ν i (Set.Icc 0 1)ᶜ = 0) (i : Fin K) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (lam : ℝ),
              ∑ a, ENNReal.ofReal (p a) * ∫⁻ g, ENNReal.ofReal (Real.exp
                (if a = i then lam * (σ * (g - mean ν i)) - lam ^ 2 / 2 else 0)) ∂(ν a) ≤ 1 := by
            clear sao_step sao_inv sao_prob path_step path_est_filter path_est_notmem path_est_sum path_est_card path_est_frozen path_est_step path_est_gen path_est path_prob_reward path_prob_history path_prob_cons path_prob_sum path_prob_total path_prob path_tower adv_mgf exp3P_regret adv_post_filter adv_post_cons adv_post_zero adv_post_empty adv_post_snoc adv_post_frozen adv_post_late adv_post_core adv_post adv_conc adv_path adv_mid adv_final sao_meas sto_super bernstein_step
            have hoeffding_step_arm (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
                (hρ : ρ (Set.Icc 0 1)ᶜ = 0) (s : ℝ) :
                ∫⁻ g, ENNReal.ofReal (Real.exp (s * (g - ∫ x, x ∂ρ) - s ^ 2 / 2)) ∂ρ ≤ 1 := by
              have hsub := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (X := fun g : ℝ => g)
                aemeasurable_id (mem_ae_iff.2 hρ)
              have h1 := fun g : ℝ => Real.exp_sub (s * (g - ∫ x, x ∂ρ)) (s ^ 2 / 2)
              simp only [h1]
              rw [← ofReal_integral_eq_lintegral_ofReal ((hsub.integrable_exp_mul s).div_const _)
                (ae_of_all _ fun g => (div_pos (Real.exp_pos _) (Real.exp_pos _)).le), integral_div]
              refine ENNReal.ofReal_le_one.2 ((div_le_one (Real.exp_pos _)).2
                ((hsub.mgf_le s).trans (Real.exp_le_exp.2 ?_)))
              refine div_le_div_of_nonneg_right (mul_le_of_le_one_left (even_two.pow_nonneg s) ?_) zero_le_two
              rw [sub_zero, nnnorm_one]
              exact pow_le_one₀ (NNReal.coe_nonneg _) (NNReal.coe_le_coe.2 (half_le_self zero_le_one))
            intro K p hp hp1 ν _ hν i σ hσ lam
            rw [← ENNReal.ofReal_one, ← hp1, ENNReal.ofReal_sum_of_nonneg fun a _ => (hp a).le]
            refine Finset.sum_le_sum fun a _ => mul_le_of_le_one_right' ?_
            by_cases h : a = i
            · have hw : (lam * σ) ^ 2 = lam ^ 2 := by
                rcases hσ with h | h
                · rw [h, mul_one]
                · rw [h, mul_neg_one, neg_sq]
              refine le_trans (le_of_eq (lintegral_congr fun g => ?_))
                (hoeffding_step_arm (ν a) (hν a) (lam * σ))
              rw [if_pos h, hw, mul_assoc, h]
              rfl
            · simp only [if_neg h]
              rw [lintegral_const, measure_univ, mul_one, Real.exp_zero, ENNReal.ofReal_one]
          have sto_union : ∀ (K n : ℕ) (J : Type) [Fintype J] (π : Policy K) (hp : ∀ h i, 0 ≤ π h i) (ν : Fin K → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (hν : ∀ i, ν i (Set.Icc 0 1)ᶜ = 0) (Y : J → History K → Fin K → ℝ → ℝ) (hY : ∀ j, ∀ h : History K, (∀ x ∈ h, x.2 ∈ Set.Icc (0 : ℝ) 1) →
                ∑ a, ENNReal.ofReal (π h a) * ∫⁻ g, ENNReal.ofReal (Real.exp (Y j h a g)) ∂(ν a) ≤ 1) (hmπ : ∀ (I : Fin n → Fin K) (r : Fin n) (a : Fin K),
                Measurable fun ω : Fin n → Fin K → ℝ => probAt π (tableAdv ω) I ((r : ℕ) + 1) a) (hmY : ∀ (j : J) (I : Fin n → Fin K) (r : Fin n),
                Measurable fun ω : Fin n → Fin K → ℝ =>
                  Y j ((history (tableAdv ω) I).take (r : ℕ)) (I r) (ω r (I r))) (bad : (Fin n → Fin K → ℝ) → Set (Fin n → Fin K)) (c : ℝ) (hbad : ∀ (ω : Fin n → Fin K → ℝ) (I : Fin n → Fin K), I ∈ bad ω → ∃ j : J,
                c ≤ ∑ r : Fin n, Y j ((history (tableAdv ω) I).take (r : ℕ)) (I r) (ω r (I r))),
              ∫⁻ ω, ∑ I : Fin n → Fin K, ENNReal.ofReal (pathProb π (tableAdv ω) I) *
                Set.indicator (bad ω) (fun _ => (1 : ENNReal)) I ∂(rewardTableMeasure n ν) ≤
                (Fintype.card J : ENNReal) * ENNReal.ofReal (Real.exp (-c)) := by
            clear sao_step sao_inv sao_prob path_step path_est_filter path_est_notmem path_est_sum path_est_card path_est_frozen path_est_step path_est_gen path_est path_prob_reward path_prob_history path_prob_cons path_prob_sum path_prob_total path_prob path_tower adv_mgf exp3P_regret adv_post_filter adv_post_cons adv_post_zero adv_post_empty adv_post_snoc adv_post_frozen adv_post_late adv_post_core adv_post adv_conc adv_path adv_mid adv_final sao_meas bernstein_step hoeffding_step
            have sto_union_gen (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ι J : Type) [Fintype ι] [Fintype J] (P : Ω → ι → ℝ) (E : J → Ω → ι → ℝ) (hP : ∀ ω I, 0 ≤ P ω I) (hPm : ∀ I, Measurable fun ω => P ω I) (hEm : ∀ j I, Measurable fun ω => E j ω I) (h1 : ∀ j, ∫⁻ ω, ∑ I, ENNReal.ofReal (P ω I * Real.exp (E j ω I)) ∂μ ≤ 1) (bad : Ω → Set ι) (c : ℝ) (hbad : ∀ ω I, I ∈ bad ω → ∃ j, c ≤ E j ω I) :
                ∫⁻ ω, ∑ I, ENNReal.ofReal (P ω I) * Set.indicator (bad ω) (fun _ => (1 : ENNReal)) I ∂μ ≤
                  (Fintype.card J : ENNReal) * ENNReal.ofReal (Real.exp (-c)) := by
              clear sto_super
              have hm : ∀ j I, Measurable fun ω => ENNReal.ofReal (P ω I * Real.exp (E j ω I)) := fun j I =>
                ((hPm I).mul (Real.measurable_exp.comp (hEm j I))).ennreal_ofReal
              have hpt : ∀ ω I, ENNReal.ofReal (P ω I) * Set.indicator (bad ω) (fun _ => (1 : ENNReal)) I ≤
                  ENNReal.ofReal (Real.exp (-c)) * ∑ j, ENNReal.ofReal (P ω I * Real.exp (E j ω I)) := by
                intro ω I
                by_cases hI : I ∈ bad ω
                · obtain ⟨j, hj⟩ := hbad ω I hI
                  rw [Set.indicator_of_mem hI, mul_one]
                  refine le_trans ?_ (mul_le_mul_right (Finset.single_le_sum
                    (f := fun j => ENNReal.ofReal (P ω I * Real.exp (E j ω I)))
                    (fun _ _ => bot_le) (Finset.mem_univ j)) _)
                  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_left_comm, ← Real.exp_add, neg_add_eq_sub]
                  exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (hP ω I)
                    (Real.one_le_exp (sub_nonneg.2 hj)))
                · rw [Set.indicator_of_notMem hI, mul_zero]
                  exact bot_le
              refine (lintegral_mono fun ω => (Finset.sum_le_sum fun I _ => hpt ω I).trans
                ((Finset.mul_sum _ _ _).symm.trans (congrArg _ Finset.sum_comm)).le).trans ?_
              rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ =>
                  Finset.measurable_sum _ fun I _ => hm j I), mul_comm,
                lintegral_finsetSum _ fun j _ => Finset.measurable_sum _ fun I _ => hm j I]
              refine mul_le_mul_left ((Finset.sum_le_sum fun j _ => h1 j).trans ?_) _
              rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
            intro K n J _ π hp ν _ hν Y hY hmπ hmY bad c hbad
            exact sto_union_gen _ _ _ _ (fun ω I => pathProb π (tableAdv ω) I)
              (fun j ω I => ∑ r : Fin n, Y j ((history (tableAdv ω) I).take (r : ℕ)) (I r) (ω r (I r)))
              (fun ω I => Finset.prod_nonneg fun r _ => hp _ _)
              (fun I => Finset.measurable_prod _ fun r _ => hmπ I r (I r))
              (fun j I => Finset.measurable_sum _ fun r _ => hmY j I r)
              (fun j => sto_super K n π hp ν hν (Y j) (hY j) hmπ (hmY j)) bad c hbad
          have sto_conc_est : ∀ (K n : ℕ) (hK : 2 ≤ K) (hKn : K ≤ n) (ν : Fin K → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (hν : ∀ i, ν i (Set.Icc 0 1)ᶜ = 0),
              ∫⁻ ω, ∑ I : Fin n → Fin K, ENNReal.ofReal (pathProb (sao K n ((n : ℝ) ^ 4)) (tableAdv ω) I) *
                Set.indicator {I : Fin n → Fin K | ∃ (i : Fin K) (r : ℕ), 1 ≤ r ∧ r ≤ n ∧
                  (saoState K n ((n : ℝ) ^ 4) ((history (tableAdv ω) I).take (r - 1))).tau0 = none ∧
                  ∃ s, s = saoState K n ((n : ℝ) ^ 4) ((history (tableAdv ω) I).take r) ∧
                    Real.sqrt (4 * (K * (min (s.tau i) r : ℕ) / (r : ℝ) ^ 2 +
                      ((r : ℝ) - (min (s.tau i) r : ℕ)) / (s.q i * s.tau i * (r : ℝ))) *
                        Real.log ((n : ℝ) ^ 4) +
                      5 * (K * Real.log ((n : ℝ) ^ 4) / (min (s.tau i) r : ℕ)) ^ 2) <
                    |s.Gtil i / (r : ℝ) - mean ν i|}
                  (fun _ => (1 : ENNReal)) I ∂(rewardTableMeasure n ν) ≤ ENNReal.ofReal (4 / (n : ℝ)) := by
            clear path_est_filter path_est_notmem path_est_sum path_est_card path_est_frozen path_est_step path_est_gen path_prob_reward path_prob_history path_prob_cons path_prob_sum path_prob_total path_prob path_tower adv_mgf exp3P_regret adv_post_filter adv_post_cons adv_post_zero adv_post_empty adv_post_snoc adv_post_frozen adv_post_late adv_post_core adv_post adv_conc adv_path adv_mid adv_final sto_super hoeffding_step
            have sto_conc_est_hd (b w : ℝ) (hb : 0 < b) (hw : 0 < w) :
                0 < b / 3 + w := by
              clear sao_step sao_inv sao_prob path_step path_est sao_meas bernstein_step sto_union
              exact add_pos (div_pos hb three_pos) hw
            have sto_conc_est_lt3 (b w p : ℝ) (hb : 0 < b) (hw : 0 < w) (hp : 0 < p) (h : 1 ≤ b * p) :
                0 ≤ 1 / (b / 3 + w) ∧ 1 / (b / 3 + w) / p < 3 := by
              clear sao_step sao_inv sao_prob path_step path_est sao_meas bernstein_step sto_union sto_conc_est_hd
              have t3 : (0 : ℝ) < 3 := Nat.ofNat_pos
              have hd := add_pos (div_pos hb t3) hw
              refine ⟨(one_div_pos.2 hd).le, ?_⟩
              rw [div_div, div_lt_iff₀ (mul_pos hd hp)]
              have h2 := mul_pos hw hp
              rw [← mul_assoc, mul_add, mul_div_cancel₀ b t3.ne', add_mul, mul_assoc 3 w p]
              exact h.trans_lt (lt_add_of_pos_right _ (mul_pos t3 h2))
            have sto_conc_est_sq (V L : ℝ) (hV : 0 < V) (hL : 0 < L) :
                0 < Real.sqrt (V / (2 * L)) ∧ V = 2 * L * Real.sqrt (V / (2 * L)) ^ 2 := by
              clear sao_step sao_inv sao_prob path_step path_est sao_meas bernstein_step sto_union sto_conc_est_hd sto_conc_est_lt3
              have h2 : 0 < 2 * L := mul_pos two_pos hL
              have h := div_pos hV h2
              exact ⟨Real.sqrt_pos.2 h, by rw [Real.sq_sqrt h.le, mul_div_cancel₀ _ h2.ne']⟩
            have sto_conc_est_psi (p l b w : ℝ) (hl : 0 < l) (hb : 0 < b) (hw : 0 < w) (h1 : l * (b / 3 + w) = 1) (hp : 0 < p) (hbp : 1 ≤ b * p) :
                l ^ 2 / (2 * p * (1 - l / p / 3)) ≤ l * (b / (2 * w)) := by
              clear sao_step sao_inv sao_prob path_step path_est sao_meas bernstein_step sto_union sto_conc_est_hd sto_conc_est_lt3 sto_conc_est_sq
              have h2 : l / p ≤ l * b := by
                rw [div_le_iff₀ hp, mul_assoc]
                exact le_mul_of_one_le_right hl.le hbp
              generalize l / p = m at h2 ⊢
              have h3 : l * w ≤ 1 - m / 3 := by linear_combination h2 / 3 + h1
              have hd := (mul_pos hl hw).trans_le h3
              generalize 1 - m / 3 = d at h3 hd ⊢
              have t2 : (0 : ℝ) < 2 := Nat.ofNat_pos
              rw [sq, mul_div_assoc]
              refine mul_le_mul_of_nonneg_left ((div_le_div_iff₀ (mul_pos (mul_pos t2 hp) hd)
                (mul_pos t2 hw)).2 ?_) hl.le
              rw [mul_left_comm, mul_assoc 2 p d, mul_left_comm b, ← mul_assoc b]
              exact mul_le_mul_of_nonneg_left (h3.trans (le_mul_of_one_le_left hd.le hbp)) t2.le
            have sto_conc_est_piece (n : ℕ) (F : Finset (Fin n)) (p X Y : Fin n → ℝ) (σ l b L w : ℝ) (hb : 0 < b) (hw : 0 < w) (hV : (F.card : ℝ) * b = 2 * L * w ^ 2) (hl : l = 1 / (b / 3 + w)) (hp : ∀ k ∈ F, 0 < p k ∧ 1 ≤ b * p k) (hY : ∀ k ∈ F, Y k = l * (σ * X k) - l ^ 2 / (2 * p k * (1 - l / p k / 3))) (hY0 : ∀ k, k ∉ F → Y k = 0) (hlt : ∑ k, Y k < L) :
                σ * ∑ k ∈ F, X k ≤ L * (b / 3 + w) + L * w := by
              clear sao_step sao_inv sao_prob path_step path_est sao_meas bernstein_step sto_union sto_conc_est_hd sto_conc_est_lt3 sto_conc_est_sq
              have hd := add_pos (div_pos hb (Nat.ofNat_pos (n := 3))) hw
              have hl0 := hl ▸ one_div_pos.2 hd
              have hld := (eq_div_iff hd.ne').1 hl
              rw [← Finset.sum_subset (Finset.subset_univ F) (fun k _ hk => hY0 k hk)] at hlt
              have h2 := (Finset.sum_le_sum fun k hk => (sub_le_sub_left (sto_conc_est_psi (p k) l b w hl0 hb hw
                hld (hp k hk).1 (hp k hk).2) (l * (σ * X k))).trans_eq (hY k hk).symm).trans_lt hlt
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
                nsmul_eq_mul] at h2
              rw [mul_left_comm (F.card : ℝ), ← mul_div_assoc (F.card : ℝ), hV, (div_eq_iff (mul_pos (Nat.ofNat_pos (n := 2) (α := ℝ))
                hw).ne').2 (show 2 * L * w ^ 2 = L * w * (2 * w) by ring)] at h2
              generalize ∑ k ∈ F, X k = x at h2 ⊢
              refine le_of_mul_le_mul_left ?_ hl0
              generalize b / 3 + w = e at hld ⊢
              linear_combination h2 - L * hld
            have sto_conc_est_fin (z a b c R : ℝ) (h : |z| ≤ 9 / 5 * a + 9 / 5 * b + 3 / 5 * c) (hR : R = 36 / 5 * (a ^ 2 + b ^ 2) + 5 * c ^ 2) :
                |z| ≤ Real.sqrt R := by
              clear sao_step sao_inv sao_prob path_step path_est sao_meas bernstein_step sto_union sto_conc_est_hd sto_conc_est_lt3 sto_conc_est_sq sto_conc_est_psi sto_conc_est_piece
              refine Real.abs_le_sqrt ?_
              have h2 := pow_le_pow_left₀ (abs_nonneg z) h 2
              rw [sq_abs] at h2
              have s1 := mul_self_nonneg (a + b - 3 * c)
              have s2 := mul_self_nonneg (a - b)
              have s3 := mul_self_nonneg c
              rw [hR]
              linear_combination h2 + 9 / 25 * s1 + 18 / 5 * s2 + 7 / 5 * s3
            have sto_conc_est_arith (K r u G L x A w1 w2 b2 : ℝ) (hr : 0 < r) (hu : 0 < u) (hur : u ≤ r) (hK : 0 < K) (hG : 0 < G) (hL : L = 9 / 10 * G) (hV1 : u * K = 2 * L * w1 ^ 2) (hA : A * r ^ 2 = 2 * L * w2 ^ 2) (hb : b2 * u ≤ K * r) (hD : |r * x| ≤ (L * (K / 3 + w1) + L * w1) + (L * (b2 / 3 + w2) + L * w2)) :
                |x| ≤ Real.sqrt (4 * (K * u / r ^ 2 + A) * G + 5 * (K * G / u) ^ 2) := by
              clear sao_step sao_inv sao_prob path_step path_est sao_meas bernstein_step sto_union sto_conc_est_hd sto_conc_est_lt3 sto_conc_est_sq sto_conc_est_psi sto_conc_est_piece
              have hr2 := (pow_pos hr 2).ne'
              have hc := div_mul_cancel₀ (K * G) hu.ne'
              have hc0 := div_pos (mul_pos hK hG) hu
              generalize K * G / u = c at hc hc0 ⊢
              rw [mul_comm K u, hV1, eq_div_of_mul_eq hr2 hA, mul_div_assoc, mul_div_assoc, ← div_pow,
                ← div_pow]
              have e1 := div_mul_cancel₀ w1 hr.ne'
              have e2 := div_mul_cancel₀ w2 hr.ne'
              generalize w1 / r = a1 at e1 ⊢
              generalize w2 / r = a2 at e2 ⊢
              refine sto_conc_est_fin x (G * a1) (G * a2) c _ ?_ ?_
              · have e3 := mul_le_mul_of_nonneg_left hur hc0.le
                have e4 := mul_le_mul_of_nonneg_right hb hG.le
                have e5 : b2 * G ≤ c * r := by
                  refine le_of_mul_le_mul_right ?_ hu
                  linear_combination e4 - r * hc
                rw [abs_mul, abs_of_pos hr, hL, ← e1, ← e2] at hD
                refine le_of_mul_le_mul_left ?_ hr
                rw [hc] at e3
                linear_combination hD + 3 / 10 * e3 + 3 / 10 * e5
              · rw [hL]
                ring
            have sto_conc_est_mono (act : ℕ → Prop) (tau : ℕ → ℕ) (q : ℕ → ℝ) (r : ℕ) (h1 : ∀ k < r, act (k + 1) → act k) (h2 : ∀ k < r, ¬ act k → tau (k + 1) = tau k ∧ q (k + 1) = q k) (h3 : ∀ k < r, act k → ¬ act (k + 1) → tau (k + 1) = k + 1) (h0 : act 0) :
                ∀ m ≤ r, ∀ k ≤ m, (act m → act k) ∧ (¬ act m → (act k ∧ k < tau m) ∨
                  (¬ act k ∧ tau m ≤ k ∧ tau k = tau m ∧ q k = q m)) := by
              clear sao_step sao_inv sao_prob path_step path_est sao_meas bernstein_step sto_union sto_conc_est_hd sto_conc_est_lt3 sto_conc_est_sq sto_conc_est_psi sto_conc_est_piece sto_conc_est_fin sto_conc_est_arith
              intro m
              induction m with
              | zero =>
                intro _ k hk
                have e : k = 0 := Nat.le_zero.1 hk
                rw [e]
                exact ⟨fun h => h, fun h => absurd h0 h⟩
              | succ m ih =>
                intro hm k hk
                have ih' := ih (Nat.le_of_lt hm)
                refine (Nat.lt_or_ge k (m + 1)).elim (fun hkm => ?_) (fun hkm => ?_)
                · have hi := ih' k (Nat.le_of_lt_succ hkm)
                  refine ⟨fun h => hi.1 (h1 m hm h), fun h => ?_⟩
                  refine (Classical.em (act m)).elim (fun ham => ?_) (fun ham => ?_)
                  · exact Or.inl ⟨hi.1 ham, hkm.trans_eq (h3 m hm ham h).symm⟩
                  · have e := h2 m hm ham
                    rw [e.1, e.2]
                    exact hi.2 ham
                · rw [Nat.le_antisymm hk hkm]
                  refine ⟨fun h => h, fun h => Or.inr ⟨h, ?_, rfl, rfl⟩⟩
                  refine (Classical.em (act m)).elim (fun ham => ?_) (fun ham => ?_)
                  · exact (h3 m hm ham h).le
                  · exact ((ih' m le_rfl).2 ham).elim (fun h => absurd h.1 ham)
                      (fun h' => (h2 m hm ham).1.le.trans (h'.2.1.trans (Nat.le_succ m)))
            have sto_conc_est_card (n a b : ℕ) (hb : b ≤ n) :
                (Finset.univ.filter (fun k : Fin n => a ≤ (k : ℕ) ∧ (k : ℕ) < b)).card = b - a := by
              clear sao_step sao_inv sao_prob path_step path_est sao_meas bernstein_step sto_union sto_conc_est_hd sto_conc_est_lt3 sto_conc_est_sq sto_conc_est_psi sto_conc_est_piece sto_conc_est_fin sto_conc_est_arith sto_conc_est_mono
              rw [← Finset.card_map Fin.valEmbedding, ← Nat.card_Ico]
              congr 1
              ext x
              simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
                Finset.mem_Ico]
              constructor
              · rintro ⟨k, hk, rfl⟩
                exact hk
              · intro hx
                exact ⟨⟨x, hx.2.trans_le hb⟩, hx, rfl⟩
            have sto_conc_est_reward (K n : ℕ) (ω : Fin n → Fin K → ℝ) (I : Fin n → Fin K) (r : Fin n) (a : Fin K) :
                reward (tableAdv ω) I r a = ω r a := by
              clear sao_step sao_inv sao_prob path_step path_est sao_meas bernstein_step sto_union sto_conc_est_hd sto_conc_est_lt3 sto_conc_est_sq sto_conc_est_psi sto_conc_est_piece sto_conc_est_fin sto_conc_est_arith sto_conc_est_mono sto_conc_est_card
              have h : ((List.ofFn I).take (r : ℕ)).length = (r : ℕ) := by
                rw [List.length_take, List.length_ofFn]
                exact min_eq_left r.2.le
              unfold reward tableAdv
              have hl : ((List.ofFn I).take (r : ℕ)).length < n := h.trans_lt r.2
              have e : (⟨((List.ofFn I).take (r : ℕ)).length, hl⟩ : Fin n) = r := Fin.ext h
              exact (dif_pos hl).trans (congrArg (fun x => ω x a) e)
            have sto_conc_est_len (K n : ℕ) (adv : Adversary K) (I : Fin n → Fin K) (r : ℕ) (hr : r ≤ n) :
                ((history adv I).take r).length = r := by
              clear sao_step sao_inv sao_prob path_step path_est sao_meas bernstein_step sto_union sto_conc_est_hd sto_conc_est_lt3 sto_conc_est_sq sto_conc_est_psi sto_conc_est_piece sto_conc_est_fin sto_conc_est_arith sto_conc_est_mono sto_conc_est_card sto_conc_est_reward
              unfold history
              rw [List.length_take, List.length_ofFn]
              exact min_eq_left hr
            have sto_conc_est_saop (K n : ℕ) (β : ℝ) (h : History K) (h0 : (saoState K n β h).tau0 = none) :
                sao K n β h = (saoState K n β h).p := by
              clear sao_step sao_inv sao_prob path_step path_est sao_meas bernstein_step sto_union sto_conc_est_hd sto_conc_est_lt3 sto_conc_est_sq sto_conc_est_psi sto_conc_est_piece sto_conc_est_fin sto_conc_est_arith sto_conc_est_mono sto_conc_est_card sto_conc_est_reward sto_conc_est_len
              unfold sao
              rw [h0]
            have sto_conc_est_lam1 (K n : ℕ) (hK : 2 ≤ K) (β : ℝ) (i : Fin K) (u : ℕ) (L : ℝ) (hL : 0 < L) :
                ∃ lam : History K → ℝ,
                (∀ h, 0 ≤ lam h ∧ lam h / sao K n β h i < 3) ∧
                (∀ (I : Fin n → Fin K) (r : Fin n), Measurable fun ω : Fin n → Fin K → ℝ =>
                  lam ((history (tableAdv ω) I).take (r : ℕ))) ∧
                (∀ h, h.length < u → (saoState K n β h).tau0 = none → i ∈ (saoState K n β h).active →
                  lam h = 1 / ((K : ℝ) / 3 + Real.sqrt (((u : ℝ) * K) / (2 * L)))) ∧
                (∀ h, (u ≤ h.length ∨ i ∉ (saoState K n β h).active) → lam h = 0) := by
              clear sao_step sao_prob path_step path_est bernstein_step sto_union sto_conc_est_hd sto_conc_est_psi sto_conc_est_piece sto_conc_est_fin sto_conc_est_arith sto_conc_est_mono sto_conc_est_card sto_conc_est_reward
              classical
              obtain ⟨w, hw⟩ : ∃ w, w = Real.sqrt (((u : ℝ) * K) / (2 * L)) := ⟨_, rfl⟩
              have hK0 : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_two hK)
              rw [← hw]
              refine ⟨fun h => if h.length < u ∧ (saoState K n β h).tau0 = none ∧
                i ∈ (saoState K n β h).active then 1 / ((K : ℝ) / 3 + w) else 0, ?_, ?_, ?_, ?_⟩
              · intro h
                by_cases hc : h.length < u ∧ (saoState K n β h).tau0 = none ∧ i ∈ (saoState K n β h).active
                · have hv := sao_inv K n hK β h _ rfl
                  have hp := (hv.2.2.2.2.1 i hc.2.2).2.1
                  have hw0 : 0 < w := by
                    rw [hw]
                    exact (sto_conc_est_sq _ L (mul_pos (Nat.cast_pos.2 (Nat.zero_lt_of_lt hc.1)) hK0) hL).1
                  beta_reduce
                  rw [if_pos hc, sto_conc_est_saop K n β h hc.2.1]
                  exact sto_conc_est_lt3 _ _ _ hK0 hw0 (hv.2.2.2.2.2.2.2.1 i) ((div_le_iff₀' hK0).1 hp)
                · beta_reduce
                  rw [if_neg hc, zero_div]
                  exact ⟨le_rfl, three_pos⟩
              · intro I r
                have hlen : ∀ ω : Fin n → Fin K → ℝ, ((history (tableAdv ω) I).take (r : ℕ)).length = r :=
                  fun ω => sto_conc_est_len K n _ I r r.2.le
                obtain ⟨m1, m2, -⟩ := sao_meas K n β I r i
                refine Measurable.ite ?_ measurable_const measurable_const
                simp only [hlen]
                exact (MeasurableSet.const _).inter (m2.inter m1)
              · intro h a b c
                exact if_pos ⟨a, b, c⟩
              · intro h hc
                refine if_neg ?_
                rintro ⟨a, b, c⟩
                exact hc.elim (fun hc => absurd a (not_lt.2 hc)) (fun hc => hc c)
            have sto_conc_est_kb (r k : ℕ) (c : ℝ) (hc : 0 < c) (h : k < r) :
                1 ≤ (r : ℝ) / c * (c / ((k : ℝ) + 1)) := by
              clear sao_step sao_inv sao_prob path_step path_est sao_meas bernstein_step sto_union sto_conc_est_hd sto_conc_est_lt3 sto_conc_est_sq sto_conc_est_psi sto_conc_est_piece sto_conc_est_fin sto_conc_est_arith sto_conc_est_mono sto_conc_est_card sto_conc_est_reward sto_conc_est_len sto_conc_est_saop sto_conc_est_lam1
              have h0 : 0 < (k : ℝ) + 1 := Nat.cast_add_one_pos k
              have h1 : (k : ℝ) + 1 ≤ r := (Nat.cast_add_one k).symm.le.trans (Nat.cast_le.2 h)
              rw [div_mul_div_cancel₀ hc.ne']
              exact (one_le_div h0).2 h1
            have sto_conc_est_gen2 (K r τ t : ℕ) (q L : ℝ) (hK : (0 : ℝ) < K) (h1 : 1 ≤ τ) (h2 : τ ≤ t) (h3 : t < r) (h4 : 1 / (K : ℝ) ≤ q) (hL : 0 < L) (h8 : 0 < q * τ / ((t : ℝ) + 1)) :
                0 ≤ 1 / ((r : ℝ) / (q * τ) / 3 +
                    Real.sqrt ((((r : ℝ) - τ) * ((r : ℝ) / (q * τ))) / (2 * L))) ∧
                1 / ((r : ℝ) / (q * τ) / 3 +
                    Real.sqrt ((((r : ℝ) - τ) * ((r : ℝ) / (q * τ))) / (2 * L))) /
                    (q * τ / ((t : ℝ) + 1)) < 3 := by
              clear sao_step sao_inv sao_prob path_step path_est sao_meas bernstein_step sto_union sto_conc_est_hd sto_conc_est_psi sto_conc_est_piece sto_conc_est_fin sto_conc_est_arith sto_conc_est_mono sto_conc_est_card sto_conc_est_reward sto_conc_est_len sto_conc_est_saop sto_conc_est_lam1
              have hq : 0 < q * τ := mul_pos (lt_of_lt_of_le (one_div_pos.2 hK) h4) (Nat.cast_pos.2 h1)
              have hr : (0 : ℝ) < r := Nat.cast_pos.2 (Nat.zero_lt_of_lt h3)
              have hb := div_pos hr hq
              refine sto_conc_est_lt3 _ _ _ hb (sto_conc_est_sq _ L
                (mul_pos (sub_pos.2 (Nat.cast_lt.2 (h2.trans_lt h3))) hb) hL).1 h8 (sto_conc_est_kb r t _ hq h3)
            have sto_conc_est_lam2 (K n : ℕ) (hK : 2 ≤ K) (β : ℝ) (i : Fin K) (r : ℕ) (L : ℝ) (hL : 0 < L) :
                ∃ lam : History K → ℝ,
                (∀ h, 0 ≤ lam h ∧ lam h / sao K n β h i < 3) ∧
                (∀ (I : Fin n → Fin K) (k : Fin n), Measurable fun ω : Fin n → Fin K → ℝ =>
                  lam ((history (tableAdv ω) I).take (k : ℕ))) ∧
                (∀ h, h.length < r → (saoState K n β h).tau0 = none → i ∉ (saoState K n β h).active →
                  lam h = 1 / ((r : ℝ) / ((saoState K n β h).q i * (saoState K n β h).tau i) / 3 +
                    Real.sqrt ((((r : ℝ) - (saoState K n β h).tau i) *
                      ((r : ℝ) / ((saoState K n β h).q i * (saoState K n β h).tau i))) / (2 * L)))) ∧
                (∀ h, (r ≤ h.length ∨ i ∈ (saoState K n β h).active) → lam h = 0) := by
              clear sao_step sao_prob path_step path_est bernstein_step sto_union sto_conc_est_hd sto_conc_est_lt3 sto_conc_est_sq sto_conc_est_psi sto_conc_est_piece sto_conc_est_fin sto_conc_est_arith sto_conc_est_mono sto_conc_est_card sto_conc_est_reward sto_conc_est_lam1 sto_conc_est_kb
              classical
              have hK0 : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_two hK)
              refine ⟨fun h => if h.length < r ∧ (saoState K n β h).tau0 = none ∧
                i ∉ (saoState K n β h).active then
                  1 / ((r : ℝ) / ((saoState K n β h).q i * (saoState K n β h).tau i) / 3 +
                    Real.sqrt ((((r : ℝ) - (saoState K n β h).tau i) *
                      ((r : ℝ) / ((saoState K n β h).q i * (saoState K n β h).tau i))) / (2 * L)))
                else 0, ?_, ?_, ?_, ?_⟩
              · intro h
                by_cases hc : h.length < r ∧ (saoState K n β h).tau0 = none ∧ i ∉ (saoState K n β h).active
                · obtain ⟨-, i2, i3, -, -, i6, -, i8, -⟩ := sao_inv K n hK β h _ rfl
                  obtain ⟨j1, j2, j3, -, j5⟩ := i6 i hc.2.2
                  have j8 := i8 i
                  beta_reduce
                  rw [if_pos hc, sto_conc_est_saop K n β h hc.2.1]
                  rw [j5] at j8 ⊢
                  rw [i3 hc.2.1] at j2 j8 ⊢
                  exact sto_conc_est_gen2 K r _ _ _ L hK0 j1 j2 hc.1 j3 hL j8
                · beta_reduce
                  rw [if_neg hc, zero_div]
                  exact ⟨le_rfl, three_pos⟩
              · intro I k
                have hlen : ∀ ω : Fin n → Fin K → ℝ, ((history (tableAdv ω) I).take (k : ℕ)).length = k :=
                  fun ω => sto_conc_est_len K n _ I k k.2.le
                obtain ⟨m1, m2, m3, -, m5, -⟩ := sao_meas K n β I k i
                have m3' : Measurable fun ω : Fin n → Fin K → ℝ =>
                  (((saoState K n β ((history (tableAdv ω) I).take (k : ℕ))).tau i : ℕ) : ℝ) :=
                  measurable_from_top.comp m3
                have mb := (measurable_const (a := (r : ℝ))).div (m5.mul m3')
                refine Measurable.ite ?_ ?_ measurable_const
                · simp only [hlen]
                  exact (MeasurableSet.const _).inter (m2.inter m1.compl)
                · exact measurable_const.div ((mb.div_const 3).add
                    ((((measurable_const.sub m3').mul mb).div_const (2 * L)).sqrt))
              · intro h a b c
                exact if_pos ⟨a, b, c⟩
              · intro h hc
                refine if_neg ?_
                rintro ⟨a, b, c⟩
                exact hc.elim (fun hc => absurd a (not_lt.2 hc)) (fun hc => c hc)
            have sto_conc_est_path (K n : ℕ) (hK : 2 ≤ K) (β : ℝ) (adv : Adversary K) (I : Fin n → Fin K) (i : Fin K) (r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ n) (h0 : (saoState K n β ((history adv I).take (r - 1))).tau0 = none) (S : ℕ → SAOState K) (hS : S = fun k => saoState K n β ((history adv I).take k)) (u : ℕ) (hu : u = min ((S r).tau i) r) :
                1 ≤ u ∧ (∀ k < r, (S k).tau0 = none) ∧
                ((S r).Gtil i = ∑ k ∈ Finset.univ.filter (fun k : Fin n => 0 ≤ (k : ℕ) ∧ (k : ℕ) < r),
                  (if I k = i then reward adv I k (I k) / (S (k : ℕ)).p i else 0)) ∧
                (∀ k < u, i ∈ (S k).active) ∧
                (∀ k, u ≤ k → k < r → i ∉ (S k).active ∧ (S k).tau i = u ∧ (S k).q i = (S r).q i) ∧
                (u < r → (S r).tau i = u ∧ 1 / (K : ℝ) ≤ (S r).q i) := by
              clear sao_prob sao_meas bernstein_step sto_union sto_conc_est_hd sto_conc_est_lt3 sto_conc_est_sq sto_conc_est_psi sto_conc_est_piece sto_conc_est_fin sto_conc_est_arith sto_conc_est_card sto_conc_est_reward sto_conc_est_saop sto_conc_est_lam1 sto_conc_est_kb sto_conc_est_gen2 sto_conc_est_lam2
              classical
              have hlen : ∀ k ≤ n, ((history adv I).take k).length = k := fun k hk =>
                sto_conc_est_len K n adv I k hk
              have hpe := (path_est K n hK β adv I (r - 1) ((Nat.sub_le r 1).trans hrn) h0).1
              have hn : ∀ k < r, (S k).tau0 = none := by
                exact fun k hk => (congrArg SAOState.tau0 (congrFun hS k)).trans
                  (hpe k (Nat.le_sub_one_of_lt hk)).1
              have hinv := fun k => sao_inv K n hK β ((history adv I).take k) (S k) (congrFun hS k)
              have hstep : ∀ (k : ℕ) (hk : k < r), S (k + 1) = saoStep K β (S k)
                  (I ⟨k, hk.trans_le hrn⟩, reward adv I ⟨k, hk.trans_le hrn⟩ (I ⟨k, hk.trans_le hrn⟩)) := by
                intro k hk
                rw [hS]
                exact path_step K n β adv I ⟨k, hk.trans_le hrn⟩
              have hst := fun (k : ℕ) (hk : k < r) => sao_step K β (S k) _ _ (hn k hk) (hinv k).1 _ (hstep k hk)
              have ht : ∀ k < r, (S k).t = k := by
                exact fun k hk => ((hinv k).2.2.1 (hn k hk)).trans (hlen k (hk.le.trans hrn))
              have hS0 : S 0 = SAOState.init K n := (congrFun hS 0).trans rfl
              have hmono := sto_conc_est_mono (fun k => i ∈ (S k).active) (fun k => (S k).tau i)
                (fun k => (S k).q i) r
                (fun k hk h => (hst k hk).2.2.2.2.1 h)
                (fun k hk h => (hst k hk).2.2.2.2.2.2.1 i (Or.inl h))
                (fun k hk h h' => ((hst k hk).2.2.2.2.2.2.2.1 i h h').1.trans (congrArg Nat.succ (ht k hk)))
                ((Finset.ext_iff.1 (congrArg SAOState.active hS0) i).2 (Finset.mem_univ i)) r le_rfl
              have hG : ∀ m ≤ r, (S m).Gtil i =
                  ∑ k ∈ Finset.univ.filter (fun k : Fin n => 0 ≤ (k : ℕ) ∧ (k : ℕ) < m),
                  (if I k = i then reward adv I k (I k) / (S (k : ℕ)).p i else 0) := by
                intro m
                induction m with
                | zero =>
                  intro _
                  rw [hS0, Finset.sum_eq_zero]
                  · rfl
                  · intro k hk
                    exact absurd (Finset.mem_filter.1 hk).2.2 (Nat.not_lt_zero _)
                | succ m ih =>
                  intro hm
                  have hmn : m < n := Nat.lt_of_lt_of_le hm hrn
                  have hins : Finset.univ.filter (fun k : Fin n => 0 ≤ (k : ℕ) ∧ (k : ℕ) < m + 1) =
                      insert (⟨m, hmn⟩ : Fin n)
                        (Finset.univ.filter (fun k : Fin n => 0 ≤ (k : ℕ) ∧ (k : ℕ) < m)) := by
                    ext k
                    rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter, Fin.ext_iff]
                    constructor
                    · exact fun h => (Nat.lt_succ_iff_lt_or_eq.1 h.2.2).symm.imp id (fun h' => ⟨h.1, h.2.1, h'⟩)
                    · exact fun h => h.elim (fun h => ⟨Finset.mem_univ k, Nat.zero_le _, Nat.lt_succ_of_le h.le⟩)
                        (fun h => ⟨h.1, h.2.1, Nat.lt_succ_of_lt h.2.2⟩)
                  have e := (hst m hm).2.1 i
                  rw [ih (Nat.le_of_succ_le hm)] at e
                  rw [hins, Finset.sum_insert (fun h => lt_irrefl m (Finset.mem_filter.1 h).2.2), e, add_comm]
              by_cases hi : i ∈ (S r).active
              · have hτ : (S r).tau i = n := ((hinv r).2.2.2.2.1 i hi).1
                have hur : u = r := by rw [hu, hτ]; exact min_eq_right hrn
                refine ⟨hr1.trans_eq hur.symm, hn, hG r le_rfl, ?_, ?_, ?_⟩
                · exact fun k hk => (hmono k (hk.le.trans hur.le)).1 hi
                · exact fun k h1 h2 => absurd h2 (not_lt.2 (hur.symm.le.trans h1))
                · exact fun h => absurd hur h.ne
              · have j := (hinv r).2.2.2.2.2.1 i hi
                have j2 : (S r).tau i ≤ r := j.2.1.trans ((hinv r).2.1.trans (hlen r hrn).le)
                have huτ : u = (S r).tau i := by rw [hu]; exact min_eq_left j2
                refine ⟨j.1.trans_eq huτ.symm, hn, hG r le_rfl, ?_, ?_, ?_⟩
                · exact fun k hk => ((hmono k (hk.le.trans (huτ.le.trans j2))).2 hi).elim (fun h => h.1)
                    (fun h => absurd (hk.trans_eq huτ) (not_lt.2 h.2.1))
                · exact fun k h1 h2 => ((hmono k h2.le).2 hi).elim
                    (fun h => absurd h.2 (not_lt.2 (huτ.symm.le.trans h1)))
                    (fun h => ⟨h.1, h.2.2.1.trans huτ.symm, h.2.2.2⟩)
                · exact fun _ => ⟨huτ.symm, j.2.2.1⟩
            have sto_conc_est_abs (x B : ℝ) (h : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → σ * x ≤ B) :
                |x| ≤ B := by
              clear sao_step sao_inv sao_prob path_step path_est sao_meas bernstein_step sto_union sto_conc_est_hd sto_conc_est_lt3 sto_conc_est_sq sto_conc_est_psi sto_conc_est_piece sto_conc_est_fin sto_conc_est_arith sto_conc_est_mono sto_conc_est_card sto_conc_est_reward sto_conc_est_len sto_conc_est_saop sto_conc_est_lam1 sto_conc_est_kb sto_conc_est_gen2 sto_conc_est_lam2 sto_conc_est_path
              have h1 := h 1 (Or.inl rfl)
              have h2 := h (-1) (Or.inr rfl)
              rw [one_mul] at h1
              rw [neg_one_mul] at h2
              exact abs_le'.2 ⟨h1, h2⟩
            have sto_conc_est_b2 (K r u q : ℝ) (hr : 0 < r) (hu : 0 < u) (hq : 0 < q) (h : 1 ≤ K * q) :
                r / (q * u) * u ≤ K * r := by
              clear sao_step sao_inv sao_prob path_step path_est sao_meas bernstein_step sto_union sto_conc_est_hd sto_conc_est_lt3 sto_conc_est_sq sto_conc_est_psi sto_conc_est_piece sto_conc_est_fin sto_conc_est_arith sto_conc_est_mono sto_conc_est_card sto_conc_est_reward sto_conc_est_len sto_conc_est_saop sto_conc_est_lam1 sto_conc_est_kb sto_conc_est_gen2 sto_conc_est_lam2 sto_conc_est_path sto_conc_est_abs
              rw [← div_div, div_mul_cancel₀ _ hu.ne', div_le_iff₀ hq, mul_right_comm]
              exact le_mul_of_one_le_left hr.le h
            have sto_conc_est_A (d c r : ℝ) (hr : 0 < r) :
                d / (c * r) * r ^ 2 = d * (r / c) := by
              clear sao_step sao_inv sao_prob path_step path_est sao_meas bernstein_step sto_union sto_conc_est_hd sto_conc_est_lt3 sto_conc_est_sq sto_conc_est_psi sto_conc_est_piece sto_conc_est_fin sto_conc_est_arith sto_conc_est_mono sto_conc_est_card sto_conc_est_reward sto_conc_est_len sto_conc_est_saop sto_conc_est_lam1 sto_conc_est_kb sto_conc_est_gen2 sto_conc_est_lam2 sto_conc_est_path sto_conc_est_abs sto_conc_est_b2
              rw [← div_div, pow_two, ← mul_assoc, div_mul_cancel₀ _ hr.ne', div_mul_eq_mul_div, mul_div_assoc]
            have sto_conc_est_det (K n : ℕ) (hK : 2 ≤ K) (β : ℝ) (hβ : 0 < Real.log β) (adv : Adversary K) (I : Fin n → Fin K) (i : Fin K) (r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ n) (h0 : (saoState K n β ((history adv I).take (r - 1))).tau0 = none) (μ L : ℝ) (hL : L = 9 / 10 * Real.log β) (lam1 : ℕ → History K → ℝ) (lam2 : History K → ℝ) (h11 : ∀ u, 1 ≤ u → u ≤ n → ∀ h : History K, h.length < u → (saoState K n β h).tau0 = none →
                  i ∈ (saoState K n β h).active →
                  lam1 u h = 1 / ((K : ℝ) / 3 + Real.sqrt (((u : ℝ) * K) / (2 * L)))) (h12 : ∀ u, 1 ≤ u → u ≤ n → ∀ h : History K,
                  (u ≤ h.length ∨ i ∉ (saoState K n β h).active) → lam1 u h = 0) (h21 : ∀ h : History K, h.length < r → (saoState K n β h).tau0 = none →
                  i ∉ (saoState K n β h).active →
                  lam2 h = 1 / ((r : ℝ) / ((saoState K n β h).q i * (saoState K n β h).tau i) / 3 +
                    Real.sqrt ((((r : ℝ) - (saoState K n β h).tau i) *
                      ((r : ℝ) / ((saoState K n β h).q i * (saoState K n β h).tau i))) / (2 * L)))) (h22 : ∀ h : History K, (r ≤ h.length ∨ i ∈ (saoState K n β h).active) → lam2 h = 0) (Y : (History K → ℝ) → ℝ → Fin n → ℝ) (hY : Y = fun lam σ k => lam ((history adv I).take (k : ℕ)) *
                  (σ * ((if I k = i then reward adv I k (I k) / sao K n β ((history adv I).take (k : ℕ)) i
                    else 0) - μ)) -
                  lam ((history adv I).take (k : ℕ)) ^ 2 /
                    (2 * sao K n β ((history adv I).take (k : ℕ)) i *
                      (1 - lam ((history adv I).take (k : ℕ)) /
                        sao K n β ((history adv I).take (k : ℕ)) i / 3))) (hb1 : ∀ u, 1 ≤ u → u ≤ n → ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∑ k, Y (lam1 u) σ k < L) (hb2 : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∑ k, Y lam2 σ k < L) (s : SAOState K) (hs : s = saoState K n β ((history adv I).take r)) :
                |s.Gtil i / (r : ℝ) - μ| ≤
                  Real.sqrt (4 * (K * (min (s.tau i) r : ℕ) / (r : ℝ) ^ 2 +
                    ((r : ℝ) - (min (s.tau i) r : ℕ)) / (s.q i * s.tau i * (r : ℝ))) * Real.log β +
                    5 * (K * Real.log β / (min (s.tau i) r : ℕ)) ^ 2) := by
              clear sao_step sao_prob path_step path_est sao_meas bernstein_step sto_union sto_conc_est_hd sto_conc_est_lt3 sto_conc_est_psi sto_conc_est_fin sto_conc_est_mono sto_conc_est_reward sto_conc_est_lam1 sto_conc_est_gen2 sto_conc_est_lam2
              obtain ⟨S, hS⟩ : ∃ S, S = fun k => saoState K n β ((history adv I).take k) := ⟨_, rfl⟩
              have hSk : ∀ k, saoState K n β ((history adv I).take k) = S k := fun k => by rw [hS]
              have hsr : s = S r := by rw [hs, hS]
              obtain ⟨u, hu⟩ : ∃ u, u = min ((S r).tau i) r := ⟨_, rfl⟩
              obtain ⟨p1, p2, p3, p4, p5, p6⟩ := sto_conc_est_path K n hK β adv I i r hr1 hrn h0 S hS u hu
              have hur : u ≤ r := by rw [hu]; exact min_le_right _ _
              have hun := hur.trans hrn
              have hK0 : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_two hK)
              have hu0 : (0 : ℝ) < u := Nat.cast_pos.2 p1
              have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 hr1
              have hurR : (u : ℝ) ≤ r := Nat.cast_le.2 hur
              have hL0 : 0 < L := by rw [hL]; exact mul_pos (by norm_num) hβ
              have hlen : ∀ k : Fin n, ((history adv I).take (k : ℕ)).length = k := fun k =>
                sto_conc_est_len K n adv I k k.2.le
              have hsao : ∀ k < r, sao K n β ((history adv I).take k) = (S k).p := by
                intro k hk
                rw [sto_conc_est_saop K n β _ (by rw [hSk]; exact p2 k hk), hSk]
              have hinv := fun k => sao_inv K n hK β ((history adv I).take k) (S k) (by rw [hS])
              obtain ⟨X, hX⟩ : ∃ X : Fin n → ℝ, X = fun k =>
                (if I k = i then reward adv I k (I k) / (S (k : ℕ)).p i else 0) - μ := ⟨_, rfl⟩
              have hY0 : ∀ lam σ k, lam ((history adv I).take (k : ℕ)) = 0 → Y lam σ k = 0 := by
                intro lam σ k h
                rw [hY]
                beta_reduce
                rw [h, zero_mul, zero_pow two_ne_zero, zero_div, sub_zero]
              have hY1 : ∀ lam σ (k : Fin n), (k : ℕ) < r → ∀ l, lam ((history adv I).take (k : ℕ)) = l →
                  Y lam σ k = l * (σ * X k) - l ^ 2 / (2 * (S (k : ℕ)).p i * (1 - l / (S (k : ℕ)).p i / 3)) := by
                intro lam σ k hk l h
                rw [hY, hX]
                beta_reduce
                rw [h, hsao k hk]
              obtain ⟨F1, hF1⟩ : ∃ F1, F1 = Finset.univ.filter (fun k : Fin n => 0 ≤ (k : ℕ) ∧ (k : ℕ) < u) :=
                ⟨_, rfl⟩
              obtain ⟨F2, hF2⟩ : ∃ F2, F2 = Finset.univ.filter (fun k : Fin n => u ≤ (k : ℕ) ∧ (k : ℕ) < r) :=
                ⟨_, rfl⟩
              have hc1 : F1.card = u := by rw [hF1, sto_conc_est_card n 0 u hun]; rfl
              have hc2 : F2.card = r - u := by rw [hF2, sto_conc_est_card n u r hrn]
              have m1 : ∀ k, k ∈ F1 ↔ (k : ℕ) < u := fun k => by
                rw [hF1]
                exact Finset.mem_filter.trans ⟨fun h => h.2.2, fun h => ⟨Finset.mem_univ k, Nat.zero_le _, h⟩⟩
              have m2 : ∀ k, k ∈ F2 ↔ u ≤ (k : ℕ) ∧ (k : ℕ) < r := fun k => by
                rw [hF2]
                exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ k))
              obtain ⟨w1, hw1⟩ : ∃ w, w = Real.sqrt (((u : ℝ) * K) / (2 * L)) := ⟨_, rfl⟩
              obtain ⟨hw10, hV1⟩ := sto_conc_est_sq ((u : ℝ) * K) L (mul_pos hu0 hK0) hL0
              rw [← hw1] at hw10 hV1
              have hP1 : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
                  σ * ∑ k ∈ F1, X k ≤ L * ((K : ℝ) / 3 + w1) + L * w1 := by
                intro σ hσ
                refine sto_conc_est_piece n F1 (fun k => (S (k : ℕ)).p i) X (Y (lam1 u) σ) σ
                  (1 / ((K : ℝ) / 3 + w1)) K L w1 hK0 hw10 (by rw [hc1]; exact hV1) rfl ?_ ?_ ?_
                  (hb1 u p1 (hur.trans hrn) σ hσ)
                · intro k hk
                  have hp := ((hinv k).2.2.2.2.1 i (p4 k ((m1 k).1 hk))).2.1
                  exact ⟨(hinv k).2.2.2.2.2.2.2.1 i, (div_le_iff₀' hK0).1 hp⟩
                · intro k hk
                  have hk := (m1 k).1 hk
                  refine hY1 (lam1 u) σ k (hk.trans_le hur) _ ?_
                  rw [hw1]
                  exact h11 u p1 hun _ ((hlen k).trans_lt hk) ((congrArg _ (hSk k)).trans (p2 k (hk.trans_le hur)))
                    ((hSk k).symm ▸ p4 k hk)
                · intro k hk
                  exact hY0 (lam1 u) σ k (h12 u p1 hun _ (Or.inl
                    ((Nat.le_of_not_lt fun h => hk ((m1 k).2 h)).trans_eq (hlen k).symm)))
              have hP2 : ∃ w2 b2 : ℝ, b2 * u ≤ K * r ∧
                  ((r : ℝ) - u) / ((S r).q i * (S r).tau i * (r : ℝ)) * (r : ℝ) ^ 2 = 2 * L * w2 ^ 2 ∧
                  ∀ σ : ℝ, σ = 1 ∨ σ = -1 → σ * ∑ k ∈ F2, X k ≤ L * (b2 / 3 + w2) + L * w2 := by
                rcases Nat.lt_or_ge u r with hlt | hge
                · obtain ⟨hτ, hq⟩ := p6 hlt
                  obtain ⟨q, hqe⟩ : ∃ q, q = (S r).q i := ⟨_, rfl⟩
                  rw [← hqe] at hq
                  have hq0 : 0 < q := lt_of_lt_of_le (one_div_pos.2 hK0) hq
                  have hqu : 0 < q * u := mul_pos hq0 hu0
                  obtain ⟨b2, hb2e⟩ : ∃ b2, b2 = (r : ℝ) / (q * u) := ⟨_, rfl⟩
                  have hb20 : 0 < b2 := by rw [hb2e]; exact div_pos hr0 hqu
                  obtain ⟨w2, hw2⟩ : ∃ w, w = Real.sqrt ((((r : ℝ) - u) * b2) / (2 * L)) := ⟨_, rfl⟩
                  obtain ⟨hw20, hV2⟩ := sto_conc_est_sq (((r : ℝ) - u) * b2) L
                    (mul_pos (sub_pos.2 (Nat.cast_lt.2 hlt)) hb20) hL0
                  rw [← hw2] at hw20 hV2
                  refine ⟨w2, b2, ?_, ?_, ?_⟩
                  · rw [hb2e]
                    exact sto_conc_est_b2 K r u q hr0 hu0 hq0 ((div_le_iff₀' hK0).1 hq)
                  · rw [← hV2, hb2e, hτ, ← hqe]
                    exact sto_conc_est_A _ _ _ hr0
                  · intro σ hσ
                    refine sto_conc_est_piece n F2 (fun k => (S (k : ℕ)).p i) X (Y lam2 σ) σ
                      (1 / (b2 / 3 + w2)) b2 L w2 hb20 hw20
                      (by rw [hc2, Nat.cast_sub hur]; exact hV2) rfl ?_ ?_ ?_ (hb2 σ hσ)
                    · intro k hk
                      have hk := (m2 k).1 hk
                      have a := p5 k hk.1 hk.2
                      have hp := ((hinv k).2.2.2.2.2.1 i a.1).2.2.2.2
                      have hpos := (hinv k).2.2.2.2.2.2.2.1 i
                      have htk : (S (k : ℕ)).t = k := by
                        rw [(hinv k).2.2.1 (p2 k hk.2), hlen]
                      refine ⟨hpos, ?_⟩
                      rw [hp, a.2.1, a.2.2, ← hqe, htk, hb2e]
                      exact sto_conc_est_kb r k _ hqu hk.2
                    · intro k hk
                      have hk := (m2 k).1 hk
                      have a := p5 k hk.1 hk.2
                      refine hY1 lam2 σ k hk.2 _ ?_
                      have h := h21 _ ((hlen k).trans_lt hk.2) ((congrArg _ (hSk k)).trans (p2 k hk.2))
                        ((hSk k).symm ▸ a.1)
                      rw [hSk, a.2.1, a.2.2, ← hqe, ← hb2e, ← hw2] at h
                      exact h
                    · intro k hk
                      refine hY0 lam2 σ k (h22 _ ?_)
                      rw [hlen, hSk]
                      exact (Nat.lt_or_ge (k : ℕ) u).elim (fun h => Or.inr (p4 k h)) fun h =>
                        Or.inl (Nat.le_of_not_lt fun h' => hk ((m2 k).2 ⟨h, h'⟩))
                · have hue : u = r := le_antisymm hur hge
                  refine ⟨0, 0, ?_, ?_, ?_⟩
                  · rw [zero_mul]
                    exact mul_nonneg hK0.le hr0.le
                  · rw [hue, sub_self, zero_div, zero_mul, zero_pow two_ne_zero, mul_zero]
                  · intro σ _
                    have : F2 = ∅ := by rw [← Finset.card_eq_zero, hc2, hue, Nat.sub_self]
                    rw [this, Finset.sum_empty, mul_zero, zero_div, add_zero, mul_zero, add_zero]
              obtain ⟨w2, b2, hb2r, hV2, hP2'⟩ := hP2
              have hsum : (S r).Gtil i - r * μ = ∑ k ∈ F1, X k + ∑ k ∈ F2, X k := by
                have hdisj : Disjoint F1 F2 := Finset.disjoint_left.2 fun k h1 h2 =>
                  absurd ((m1 k).1 h1) (not_lt.2 ((m2 k).1 h2).1)
                have hun : Finset.univ.filter (fun k : Fin n => 0 ≤ (k : ℕ) ∧ (k : ℕ) < r) = F1 ∪ F2 :=
                  Finset.ext fun k => Finset.mem_filter.trans (Iff.trans ⟨fun h => (Nat.lt_or_ge (k : ℕ) u).imp
                    (m1 k).2 (fun h' => (m2 k).2 ⟨h', h.2.2⟩), fun h => ⟨Finset.mem_univ k, Nat.zero_le _,
                      h.elim (fun h => ((m1 k).1 h).trans_le hur) fun h => ((m2 k).1 h).2⟩⟩
                    Finset.mem_union.symm)
                rw [← Finset.sum_union hdisj, ← hun, hX, Finset.sum_sub_distrib, ← p3, Finset.sum_const,
                  sto_conc_est_card n 0 r hrn, nsmul_eq_mul]
                rfl
              have hSabs := (abs_add_le (∑ k ∈ F1, X k) (∑ k ∈ F2, X k)).trans
                (add_le_add (sto_conc_est_abs _ _ hP1) (sto_conc_est_abs _ _ hP2'))
              rw [hsr, ← hu]
              refine sto_conc_est_arith K r u (Real.log β) L _ _ w1 w2 b2 hr0 hu0 hurR hK0 hβ hL hV1 hV2 hb2r ?_
              rw [mul_sub, mul_div_cancel₀ _ hr0.ne', hsum]
              exact hSabs
            have sto_conc_est_exp (K n : ℝ) (hK : K ≤ n) (hn : 1 ≤ n) (c : ℝ) (hc : 3 * Real.log n ≤ c) :
                4 * K * n * Real.exp (-c) ≤ 4 / n := by
              clear sao_step sao_inv sao_prob path_step path_est sao_meas bernstein_step sto_union sto_conc_est_hd sto_conc_est_lt3 sto_conc_est_sq sto_conc_est_psi sto_conc_est_piece sto_conc_est_fin sto_conc_est_arith sto_conc_est_mono sto_conc_est_card sto_conc_est_reward sto_conc_est_len sto_conc_est_saop sto_conc_est_lam1 sto_conc_est_kb sto_conc_est_gen2 sto_conc_est_lam2 sto_conc_est_path sto_conc_est_abs sto_conc_est_b2 sto_conc_est_A sto_conc_est_det
              have hn0 : 0 < n := one_pos.trans_le hn
              have h1 : n * n * n * Real.exp (-c) ≤ 1 := by
                have e : n * n * n * Real.exp (-c) =
                    Real.exp (Real.log n + Real.log n + Real.log n + -c) := by
                  rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hn0]
                rw [e, Real.exp_le_one_iff]
                linarith only [hc]
              have h2 := mul_le_mul_of_nonneg_right hK (mul_nonneg (mul_nonneg hn0.le hn0.le) (Real.exp_pos (-c)).le)
              rw [le_div_iff₀ hn0]
              linarith only [h1, h2]
            have sto_conc_est_count (K n : ℕ) (hK : 2 ≤ K) (hKn : K ≤ n) :
                ((Fintype.card (Bool × Fin K × Fin n × Bool) : ℕ) : ENNReal) *
                  ENNReal.ofReal (Real.exp (-(9 / 10 * Real.log ((n : ℝ) ^ 4)))) ≤
                  ENNReal.ofReal (4 / (n : ℝ)) := by
              clear sao_step sao_inv sao_prob path_step path_est sao_meas bernstein_step sto_union sto_conc_est_hd sto_conc_est_lt3 sto_conc_est_sq sto_conc_est_psi sto_conc_est_piece sto_conc_est_fin sto_conc_est_arith sto_conc_est_mono sto_conc_est_card sto_conc_est_reward sto_conc_est_len sto_conc_est_saop sto_conc_est_lam1 sto_conc_est_kb sto_conc_est_gen2 sto_conc_est_lam2 sto_conc_est_path sto_conc_est_abs sto_conc_est_b2 sto_conc_est_A sto_conc_est_det
              have hc : ((Fintype.card (Bool × Fin K × Fin n × Bool) : ℕ) : ℝ) = 4 * (K : ℝ) * n := by
                rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
                  Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
                ring
              have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (one_le_two.trans (hK.trans hKn))
              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hc]
              refine ENNReal.ofReal_le_ofReal
                (sto_conc_est_exp K n (Nat.cast_le.2 hKn) hn1 _ ?_)
              have hlog := Real.log_nonneg hn1
              rw [Real.log_pow, Nat.cast_ofNat]
              linarith only [hlog]
            intro K n hK hKn ν _ hν
            clear sao_step sao_inv path_step path_est sto_conc_est_hd sto_conc_est_lt3 sto_conc_est_sq sto_conc_est_psi sto_conc_est_piece sto_conc_est_fin sto_conc_est_arith sto_conc_est_mono sto_conc_est_card sto_conc_est_len sto_conc_est_saop sto_conc_est_kb sto_conc_est_gen2 sto_conc_est_path sto_conc_est_abs sto_conc_est_b2 sto_conc_est_A sto_conc_est_exp
            classical
            obtain ⟨β, hβe⟩ : ∃ β, β = (n : ℝ) ^ 4 := ⟨_, rfl⟩
            have hβ : 0 < Real.log β := by
              rw [hβe]
              have hn : (1 : ℝ) < n := Nat.one_lt_cast.2 (hK.trans hKn)
              exact Real.log_pos (one_lt_pow₀ hn (Nat.succ_ne_zero 3))
            have hcnt := sto_conc_est_count K n hK hKn
            rw [← hβe] at hcnt ⊢
            obtain ⟨L, hL⟩ : ∃ L, L = 9 / 10 * Real.log β := ⟨_, rfl⟩
            have hL0 : 0 < L := by rw [hL]; exact mul_pos (div_pos Nat.ofNat_pos Nat.ofNat_pos) hβ
            rw [← hL] at hcnt
            have hl1 := fun (i : Fin K) (u : ℕ) => sto_conc_est_lam1 K n hK β i u L hL0
            have hl2 := fun (i : Fin K) (u : ℕ) => sto_conc_est_lam2 K n hK β i u L hL0
            choose lam1 h1a h1m h11 h12 using hl1
            choose lam2 h2a h2m h21 h22 using hl2
            obtain ⟨lam, hlam⟩ : ∃ lam : Bool × Fin K × Fin n × Bool → History K → ℝ,
              lam = fun j => bif j.1 then lam1 j.2.1 ((j.2.2.1 : ℕ) + 1) else lam2 j.2.1 ((j.2.2.1 : ℕ) + 1) := ⟨_, rfl⟩
            obtain ⟨sg, hsg⟩ : ∃ sg : Bool → ℝ, sg = fun b => bif b then 1 else -1 := ⟨_, rfl⟩
            have hsg1 : ∀ b, sg b = 1 ∨ sg b = -1 := by
              intro b
              rw [hsg]
              cases b
              · exact Or.inr rfl
              · exact Or.inl rfl
            have hlama : ∀ j h, 0 ≤ lam j h ∧ lam j h / sao K n β h j.2.1 < 3 := by
              rintro ⟨b, i, u, σ⟩ h
              rw [hlam]
              cases b
              · exact h2a i _ h
              · exact h1a i _ h
            have hlamm : ∀ j (I : Fin n → Fin K) (r : Fin n), Measurable fun ω : Fin n → Fin K → ℝ =>
                lam j ((history (tableAdv ω) I).take (r : ℕ)) := by
              rintro ⟨b, i, u, σ⟩ I r
              rw [hlam]
              cases b
              · exact h2m i _ I r
              · exact h1m i _ I r
            obtain ⟨Y, hY⟩ : ∃ Y : Bool × Fin K × Fin n × Bool → History K → Fin K → ℝ → ℝ,
              Y = fun j h a g => lam j h * (sg j.2.2.2 * ((if a = j.2.1 then g / sao K n β h j.2.1 else 0) -
                mean ν j.2.1)) - lam j h ^ 2 / (2 * sao K n β h j.2.1 *
                  (1 - lam j h / sao K n β h j.2.1 / 3)) := ⟨_, rfl⟩
            refine le_trans (sto_union K n (Bool × Fin K × Fin n × Bool) (sao K n β)
              (fun h i => ((sao_prob K n hK β h).1 i).le) ν hν Y ?_ ?_ ?_ _ L ?_) hcnt
            · intro j h _
              rw [hY]
              exact bernstein_step K (sao K n β h) (sao_prob K n hK β h).1 (sao_prob K n hK β h).2 ν hν j.2.1
                (sg j.2.2.2) (hsg1 _) (lam j h) (hlama j h).1 (hlama j h).2
            · intro I r a
              exact (sao_meas K n β I r a).2.2.2.2.2.2.2.2
            · intro j I r
              rw [hY]
              have mp : Measurable fun ω : Fin n → Fin K → ℝ =>
                  sao K n β ((history (tableAdv ω) I).take (r : ℕ)) j.2.1 :=
                (sao_meas K n β I r j.2.1).2.2.2.2.2.2.2.2
              have ml := hlamm j I r
              have mw : Measurable fun ω : Fin n → Fin K → ℝ => ω r (I r) :=
                (measurable_pi_apply (I r)).comp (measurable_pi_apply r)
              have mi : Measurable fun ω : Fin n → Fin K → ℝ =>
                  (if I r = j.2.1 then ω r (I r) / sao K n β ((history (tableAdv ω) I).take (r : ℕ)) j.2.1
                    else 0) :=
                Measurable.ite (MeasurableSet.const _) (mw.div mp) measurable_const
              exact (ml.mul ((mi.sub_const _).const_mul _)).sub ((ml.pow_const 2).div
                ((mp.const_mul 2).mul (((ml.div mp).div_const 3).const_sub 1)))
            · intro ω I hbad
              obtain ⟨i, r, hr1, hrn, h0, s, hs, hlt⟩ := hbad
              by_contra hno
              have hno' : ∀ j, ∑ k : Fin n, Y j ((history (tableAdv ω) I).take (k : ℕ)) (I k) (ω k (I k)) < L :=
                fun j => lt_of_not_ge (fun h => hno ⟨j, h⟩)
              refine absurd hlt (not_lt.2 ?_)
              rw [hY, hlam, hsg] at hno'
              refine sto_conc_est_det K n hK β hβ (tableAdv ω) I i r hr1 hrn h0 (mean ν i) L hL
                (lam1 i) (lam2 i r) (fun u _ _ => h11 i u) (fun u _ _ => h12 i u) (h21 i r) (h22 i r)
                _ rfl ?_ ?_ s hs
              · intro u hu1 hun σ hσ
                obtain ⟨v, hv⟩ : ∃ v, u = v + 1 := ⟨u - 1, (Nat.sub_add_cancel hu1).symm⟩
                rw [hv] at hun ⊢
                simp only [sto_conc_est_reward]
                refine hσ.elim (fun e => ?_) (fun e => ?_)
                · rw [e]
                  exact hno' (true, i, ⟨v, hun⟩, true)
                · rw [e]
                  exact hno' (true, i, ⟨v, hun⟩, false)
              · intro σ hσ
                obtain ⟨v, hv⟩ : ∃ v, r = v + 1 := ⟨r - 1, (Nat.sub_add_cancel hr1).symm⟩
                have hvn : v < n := hv.symm.le.trans hrn
                rw [hv]
                simp only [sto_conc_est_reward]
                refine hσ.elim (fun e => ?_) (fun e => ?_)
                · rw [e]
                  exact hno' (false, i, ⟨v, hvn⟩, true)
                · rw [e]
                  exact hno' (false, i, ⟨v, hvn⟩, false)
          have sto_conc_hat : ∀ (K n : ℕ) (hK : 2 ≤ K) (hKn : K ≤ n) (ν : Fin K → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (hν : ∀ i, ν i (Set.Icc 0 1)ᶜ = 0),
              ∫⁻ ω, ∑ I : Fin n → Fin K, ENNReal.ofReal (pathProb (sao K n ((n : ℝ) ^ 4)) (tableAdv ω) I) *
                Set.indicator {I : Fin n → Fin K | ∃ (i : Fin K) (r : ℕ), 1 ≤ r ∧ r ≤ n ∧
                  (saoState K n ((n : ℝ) ^ 4) ((history (tableAdv ω) I).take (r - 1))).tau0 = none ∧
                  ∃ s, s = saoState K n ((n : ℝ) ^ 4) ((history (tableAdv ω) I).take r) ∧ 1 ≤ s.T i ∧
                    Real.sqrt (2 * Real.log ((n : ℝ) ^ 4) / s.T i) < |s.Ghat i / s.T i - mean ν i|}
                  (fun _ => (1 : ENNReal)) I ∂(rewardTableMeasure n ν) ≤ ENNReal.ofReal (4 / (n : ℝ)) := by
            clear sao_step sao_inv path_est_filter path_est_notmem path_est_sum path_est_card path_est_frozen path_est_step path_est_gen path_prob_reward path_prob_history path_prob_cons path_prob_sum path_prob_total path_prob path_tower adv_mgf exp3P_regret adv_post_filter adv_post_cons adv_post_zero adv_post_empty adv_post_snoc adv_post_frozen adv_post_late adv_post_core adv_post adv_conc adv_path adv_mid adv_final sto_super bernstein_step sto_conc_est
            have sto_conc_hat_filt (n : ℕ) (r : Fin n) (P : Fin n → Prop) [DecidablePred P] :
                Finset.univ.filter (fun k : Fin n => (k : ℕ) < (r : ℕ) + 1 ∧ P k) =
                  if P r then insert r (Finset.univ.filter (fun k : Fin n => (k : ℕ) < (r : ℕ) ∧ P k))
                  else Finset.univ.filter (fun k : Fin n => (k : ℕ) < (r : ℕ) ∧ P k) := by
              clear sao_prob path_step path_est sao_meas hoeffding_step sto_union
              by_cases hP : P r
              · rw [if_pos hP]
                refine Finset.ext fun k => ?_
                rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter]
                exact ⟨fun h => (Nat.lt_succ_iff_lt_or_eq.1 h.2.1).elim (fun hl => Or.inr ⟨h.1, hl, h.2.2⟩)
                    (fun he => Or.inl (Fin.ext he)),
                  fun h => h.elim (fun he => ⟨Finset.mem_univ k, he ▸ Nat.lt_succ_self _, he ▸ hP⟩)
                    (fun h => ⟨h.1, Nat.lt_succ_of_lt h.2.1, h.2.2⟩)⟩
              · rw [if_neg hP]
                exact Finset.filter_congr fun k _ =>
                  ⟨fun h => ⟨(Nat.lt_succ_iff_lt_or_eq.1 h.1).resolve_right
                    (fun he => hP ((Fin.ext he : k = r) ▸ h.2)), h.2⟩,
                  fun h => ⟨Nat.lt_succ_of_lt h.1, h.2⟩⟩
            have sto_conc_hat_reward (K n : ℕ) (ω : Fin n → Fin K → ℝ) (I : Fin n → Fin K) (r : Fin n) (i : Fin K) :
                reward (tableAdv ω) I r i = ω r i := by
              clear sao_prob path_step path_est sao_meas hoeffding_step sto_union sto_conc_hat_filt
              have hl : ((List.ofFn I).take (r : ℕ)).length = (r : ℕ) := by
                rw [List.length_take, List.length_ofFn]
                exact min_eq_left r.2.le
              unfold reward tableAdv
              rw [dif_pos (hl.trans_lt r.2)]
              exact congrFun (congrArg ω (Fin.ext hl)) i
            have sto_conc_hat_len (K n : ℕ) (adv : Adversary K) (I : Fin n → Fin K) (r : Fin n) :
                ((history adv I).take (r : ℕ)).length = (r : ℕ) := by
              clear sao_prob path_step path_est sao_meas hoeffding_step sto_union sto_conc_hat_filt sto_conc_hat_reward
              unfold history
              rw [List.length_take, List.length_ofFn]
              exact min_eq_left r.2.le
            have sto_conc_hat_step1 (K : ℕ) (β : ℝ) (s : SAOState K) (a : Fin K) (g : ℝ) (h0 : s.tau0 = none) (i : Fin K) :
                (saoStep K β s (a, g)).T i = s.T i + (if a = i then 1 else 0) ∧
                (saoStep K β s (a, g)).Ghat i = s.Ghat i + (if a = i then g else 0) := by
              clear sao_prob path_step path_est sao_meas hoeffding_step sto_union sto_conc_hat_filt sto_conc_hat_reward sto_conc_hat_len
              cases s
              cases h0
              exact ⟨rfl, rfl⟩
            have sto_conc_hat_vals (K n : ℕ) (hK : 2 ≤ K) (β : ℝ) (adv : Adversary K) (I : Fin n → Fin K) (r : Fin n) (h0 : (saoState K n β ((history adv I).take (r : ℕ))).tau0 = none) (i : Fin K) (s : SAOState K) (hs : s = saoState K n β ((history adv I).take ((r : ℕ) + 1))) :
                s.T i = (Finset.univ.filter (fun k : Fin n => (k : ℕ) < (r : ℕ) + 1 ∧ I k = i)).card ∧
                s.Ghat i = ∑ k ∈ Finset.univ.filter (fun k : Fin n => (k : ℕ) < (r : ℕ) + 1 ∧ I k = i),
                    reward adv I k i := by
              clear sao_prob sao_meas hoeffding_step sto_union sto_conc_hat_reward sto_conc_hat_len
              have hE := (path_est K n hK β adv I (r : ℕ) r.2.le h0).2 i
              rw [path_step] at hs
              have hst := sto_conc_hat_step1 K β _ (I r) (reward adv I r (I r)) h0 i
              rw [← hs, hE.2.1, hE.2.2] at hst
              rw [hst.1, hst.2, sto_conc_hat_filt n r fun k => I k = i]
              by_cases hi : I r = i
              · rw [if_pos hi, if_pos hi, if_pos hi, Finset.card_insert_of_notMem, Finset.sum_insert, hi,
                  add_comm (reward adv I r i)]
                · exact ⟨rfl, rfl⟩
                · exact fun h => lt_irrefl _ (Finset.mem_filter.1 h).2.1
                · exact fun h => lt_irrefl _ (Finset.mem_filter.1 h).2.1
              · rw [if_neg hi, if_neg hi, if_neg hi]
                exact ⟨rfl, add_zero _⟩
            have sto_conc_hat_real (L m s x : ℝ) (hm : 0 ≤ m) (h : s < x) (hs : 0 ≤ s) (e : m * (s * s) = L + L) :
                L ≤ s * (m * x) - m * (s ^ 2 / 2) := by
              clear sao_prob path_step path_est sao_meas hoeffding_step sto_union sto_conc_hat_filt sto_conc_hat_reward sto_conc_hat_len sto_conc_hat_step1 sto_conc_hat_vals
              have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.le hs) hm
              rw [e] at h2
              rw [← mul_div_assoc, sq, e, add_self_div_two, mul_left_comm]
              exact le_sub_iff_add_le.2 h2
            have sto_conc_hat_sign (L D M g μ : ℝ) (l : Bool → ℝ) (hM : 0 < M) (hL : 0 ≤ L) (hD : D = L + L) (h : Real.sqrt (D / M) < |g / M - μ|) (hl : l true = Real.sqrt (D / M) ∧ l false = -l true) :
                ∃ b, L ≤ l b * (g - M * μ) - M * (l b ^ 2 / 2) := by
              clear sao_prob path_step path_est sao_meas hoeffding_step sto_union sto_conc_hat_filt sto_conc_hat_reward sto_conc_hat_len sto_conc_hat_step1 sto_conc_hat_vals
              have hs0 := Real.sqrt_nonneg (D / M)
              have e := Real.mul_self_sqrt (div_nonneg (hD ▸ add_nonneg hL hL) hM.le)
              rw [← hl.1] at h hs0 e
              rw [eq_div_iff hM.ne', mul_comm, hD] at e
              rw [← mul_div_cancel₀ g hM.ne', ← mul_sub]
              rcases lt_abs.1 h with h | h
              · exact ⟨true, sto_conc_hat_real L M _ _ hM.le h hs0 e⟩
              · refine ⟨false, ?_⟩
                rw [hl.2, neg_sq, neg_mul_comm, ← mul_neg]
                exact sto_conc_hat_real L M _ _ hM.le h hs0 e
            have sto_conc_hat_pick (n : ℕ) (c : Fin n → Prop) [DecidablePred c] (v : Fin n → ℝ) (L μ g : ℝ) (t : ℕ) (hL : 0 ≤ L) (ht : t = (Finset.univ.filter c).card) (hg : g = ∑ k ∈ Finset.univ.filter c, v k) (ht1 : 1 ≤ t) (h : Real.sqrt (2 * L / t) < |g / t - μ|) (l : ℕ → Bool → ℝ) (hl : ∀ m : ℕ, l m true = Real.sqrt (2 * L / m) ∧ l m false = -l m true) :
                ∃ (m : Fin n) (b : Bool), L ≤ ∑ k : Fin n, if c k then
                  l ((m : ℕ) + 1) b * (1 * (v k - μ)) - l ((m : ℕ) + 1) b ^ 2 / 2 else 0 := by
              clear sao_prob path_step path_est sao_meas hoeffding_step sto_union sto_conc_hat_filt sto_conc_hat_reward sto_conc_hat_len sto_conc_hat_step1 sto_conc_hat_vals sto_conc_hat_real
              have htn : t ≤ n := by
                rw [ht]
                exact (Finset.card_le_univ _).trans (Fintype.card_fin n).le
              obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := Nat.exists_eq_add_of_le' ht1
              obtain ⟨b, hb⟩ := sto_conc_hat_sign L _ _ g μ (l (m + 1)) (Nat.cast_pos.2 (Nat.succ_pos m)) hL
                (two_mul L) h (hl _)
              refine ⟨⟨m, htn⟩, b, ?_⟩
              rw [← Finset.sum_filter, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
                ← ht, ← hg, one_mul]
              exact hb
            have sto_conc_hat_step (K : ℕ) (p : Fin K → ℝ) (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) (ν : Fin K → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (hν : ∀ i, ν i (Set.Icc 0 1)ᶜ = 0) (i : Fin K) (q : Prop) [Decidable q] (lam : ℝ) :
                ∑ a, ENNReal.ofReal (p a) * ∫⁻ g, ENNReal.ofReal (Real.exp
                  (if q ∧ a = i then lam * (1 * (g - mean ν i)) - lam ^ 2 / 2 else 0)) ∂(ν a) ≤ 1 := by
              clear sao_prob path_step path_est sao_meas sto_union sto_conc_hat_filt sto_conc_hat_reward sto_conc_hat_len sto_conc_hat_step1 sto_conc_hat_vals sto_conc_hat_real sto_conc_hat_sign sto_conc_hat_pick
              by_cases hl : q
              · simp only [hl, true_and]
                exact hoeffding_step K p hp hp1 ν hν i 1 (Or.inl rfl) lam
              · simp only [hl, false_and, if_false, Real.exp_zero, ENNReal.ofReal_one, lintegral_one,
                  measure_univ, mul_one]
                rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => (hp a).le), hp1, ENNReal.ofReal_one]
            have sto_conc_hat_meas (K n : ℕ) (I : Fin n → Fin K) (k : Fin n) (i : Fin K) (r : ℕ) (lam μ : ℝ) :
                Measurable fun ω : Fin n → Fin K → ℝ =>
                  if ((history (tableAdv ω) I).take (k : ℕ)).length < r ∧ I k = i then
                    lam * (1 * (ω k (I k) - μ)) - lam ^ 2 / 2 else 0 := by
              clear sao_prob path_step path_est sao_meas hoeffding_step sto_union sto_conc_hat_filt sto_conc_hat_reward sto_conc_hat_step1 sto_conc_hat_vals sto_conc_hat_real sto_conc_hat_sign sto_conc_hat_pick sto_conc_hat_step
              have hm : Measurable fun ω : Fin n → Fin K → ℝ => ω k (I k) :=
                (measurable_pi_apply (I k)).comp (measurable_pi_apply k)
              refine Measurable.ite ?_ ((((hm.sub_const _).const_mul _).const_mul _).sub_const _)
                measurable_const
              simp only [sto_conc_hat_len]
              exact MeasurableSet.const _
            have sto_conc_hat_card (K n : ℕ) (hK : 2 ≤ K) (hKn : K ≤ n) :
                (Fintype.card (Fin K × Fin n × Fin n × Bool) : ENNReal) *
                  ENNReal.ofReal (Real.exp (-Real.log ((n : ℝ) ^ 4))) ≤ ENNReal.ofReal (4 / (n : ℝ)) := by
              clear sao_prob path_step path_est sao_meas hoeffding_step sto_union sto_conc_hat_filt sto_conc_hat_reward sto_conc_hat_len sto_conc_hat_step1 sto_conc_hat_vals sto_conc_hat_real sto_conc_hat_sign sto_conc_hat_pick sto_conc_hat_step sto_conc_hat_meas
              have hn := (Nat.cast_pos (α := ℝ)).2 (Nat.lt_of_lt_of_le Nat.zero_lt_two (hK.trans hKn))
              have e : n * (n * (n * 2)) * n = 2 * n ^ 4 := by ring
              have hN := (Nat.mul_le_mul_right n (Nat.mul_le_mul_right (n * (n * 2)) hKn)).trans
                (e.trans_le (Nat.mul_le_mul_right (n ^ 4) (Nat.le_add_left 2 2)))
              rw [Real.exp_neg, Real.exp_log (pow_pos hn 4), Fintype.card_prod, Fintype.card_prod,
                Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool,
                ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hn 4) hn]
              exact_mod_cast hN
            intro K n hK hKn ν _ hν
            clear path_step path_est hoeffding_step sto_conc_hat_filt sto_conc_hat_step1 sto_conc_hat_real sto_conc_hat_sign
            refine le_trans ?_ (sto_conc_hat_card K n hK hKn)
            have hL := Real.log_natCast_nonneg (n ^ 4)
            rw [Nat.cast_pow] at hL
            generalize (n : ℝ) ^ 4 = β at hL ⊢
            have hprob := sao_prob K n hK β
            obtain ⟨l, hl⟩ : ∃ l : ℕ → Bool → ℝ,
                ∀ m : ℕ, l m true = Real.sqrt (2 * Real.log β / m) ∧ l m false = -l m true :=
              ⟨fun _ b => cond b _ (-_), fun _ => ⟨rfl, rfl⟩⟩
            refine sto_union K n (Fin K × Fin n × Fin n × Bool) (sao K n β)
              (fun h i => ((hprob h).1 i).le) ν hν
              (fun j h a g => if h.length < (j.2.1 : ℕ) + 1 ∧ a = j.1 then
                  l ((j.2.2.1 : ℕ) + 1) j.2.2.2 * (1 * (g - mean ν j.1)) -
                    l ((j.2.2.1 : ℕ) + 1) j.2.2.2 ^ 2 / 2 else 0)
              (fun j h _ => sto_conc_hat_step K _ (hprob h).1 (hprob h).2 ν hν j.1 _ _)
              (fun I r a => (sao_meas K n β I (r : ℕ) a).2.2.2.2.2.2.2.2)
              (fun j I r => sto_conc_hat_meas K n I r j.1 _ _ _) _ _ ?_
            rintro ω I ⟨i, r, hr1, hrn, h0, s, hs, hT1, hlt⟩
            obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := Nat.exists_eq_add_of_le' hr1
            have hv := sto_conc_hat_vals K n hK β (tableAdv ω) I ⟨r, hrn⟩ h0 i s hs
            obtain ⟨m, b, hb⟩ := sto_conc_hat_pick n _ _ _ (mean ν i) _ _ hL hv.1 hv.2 hT1 hlt l hl
            refine ⟨(i, ⟨r, hrn⟩, m, b), hb.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))⟩
            rw [sto_conc_hat_len, sto_conc_hat_reward]
            by_cases hk : I k = i
            · rw [hk]
            · rw [if_neg (fun h => hk h.2), if_neg (fun h => hk h.2)]
          have sto_path : ∀ (K n : ℕ) (hK : 2 ≤ K) (hKn : K ≤ n) (adv : Adversary K) (I : Fin n → Fin K) (μ : Fin K → ℝ) (hμ : ∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) (hest : ∀ (i : Fin K) (r : ℕ), 1 ≤ r → r ≤ n →
                  (saoState K n ((n : ℝ) ^ 4) ((history adv I).take (r - 1))).tau0 = none →
                  ∀ s, s = saoState K n ((n : ℝ) ^ 4) ((history adv I).take r) →
                    |s.Gtil i / (r : ℝ) - μ i| ≤
                    Real.sqrt (4 * (K * (min (s.tau i) r : ℕ) / (r : ℝ) ^ 2 +
                      ((r : ℝ) - (min (s.tau i) r : ℕ)) / (s.q i * s.tau i * (r : ℝ))) *
                        Real.log ((n : ℝ) ^ 4) +
                      5 * (K * Real.log ((n : ℝ) ^ 4) / (min (s.tau i) r : ℕ)) ^ 2)) (hhat : ∀ (i : Fin K) (r : ℕ), 1 ≤ r → r ≤ n →
                  (saoState K n ((n : ℝ) ^ 4) ((history adv I).take (r - 1))).tau0 = none →
                  ∀ s, s = saoState K n ((n : ℝ) ^ 4) ((history adv I).take r) → 1 ≤ s.T i →
                    |s.Ghat i / s.T i - μ i| ≤ Real.sqrt (2 * Real.log ((n : ℝ) ^ 4) / s.T i)) (r : ℕ) (hr : r ≤ n),
              (saoState K n ((n : ℝ) ^ 4) ((history adv I).take r)).tau0 = none ∧
              ∀ i, gap μ i ^ 2 * (min ((saoState K n ((n : ℝ) ^ 4) ((history adv I).take r)).tau i) r : ℕ) ≤
                2000 * (K * Real.log ((n : ℝ) ^ 4)) := by
            clear sao_prob path_est_filter path_est_notmem path_est_sum path_est_card path_est_frozen path_est_step path_est_gen path_est path_prob_reward path_prob_history path_prob_cons path_prob_sum path_prob_total path_prob path_tower adv_mgf exp3P_regret adv_post_filter adv_post_cons adv_post_zero adv_post_empty adv_post_snoc adv_post_frozen adv_post_late adv_post_core adv_post adv_conc adv_path adv_mid adv_final sao_meas sto_super bernstein_step hoeffding_step sto_union sto_conc_est sto_conc_hat
            have sto_path_anti (K : ℕ) (β : ℝ) (x y : ℕ) (hL : 0 ≤ Real.log β) (hx0 : 1 ≤ x) (hxy : x ≤ y) :
                width K β y ≤ width K β x := by
              clear sao_step sao_inv path_step
              have hK := mul_nonneg (Nat.cast_nonneg (α := ℝ) K) hL
              have hx := Nat.cast_pos (α := ℝ).mpr hx0
              have hxy := Nat.cast_le (α := ℝ).mpr hxy
              have h1 := div_le_div_of_nonneg_left hK hx hxy
              refine Real.sqrt_le_sqrt (add_le_add ?_ (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (div_nonneg hK (hx.le.trans hxy)) h1 2) (Nat.ofNat_nonneg 5)))
              rw [mul_assoc]
              exact div_le_div_of_nonneg_left (mul_nonneg zero_le_four hK) hx hxy
            have sto_path_rad (K : ℕ) (β q : ℝ) (T t u : ℕ) (hL : 0 ≤ Real.log β) (hK0 : 1 ≤ K) (hu0 : 1 ≤ u) (hm : min T t = u) (h : u = t ∨ (u = T ∧ 1 / (K : ℝ) ≤ q)) :
                Real.sqrt (4 * (K * (min T t : ℕ) / (t : ℝ) ^ 2 + (t - (min T t : ℕ)) / (q * T * t)) *
                  Real.log β + 5 * (K * Real.log β / (min T t : ℕ)) ^ 2) ≤ width K β u := by
              clear sao_step sao_inv path_step sto_path_anti
              have hut := Nat.cast_le (α := ℝ).mpr (hm.symm.trans_le (min_le_right T t))
              have hu := Nat.cast_pos (α := ℝ).mpr hu0
              have hK := Nat.cast_pos (α := ℝ).mpr hK0
              rw [hm]
              have ht := hu.trans_le hut
              have key := add_le_add (a := (K : ℝ) * u / t ^ 2) (b := K / t) (c := (t - u) / (q * T * t))
                  (d := K / u - K / t) (by
                rw [pow_two, ← div_div]
                exact div_le_div_of_nonneg_right ((div_le_iff₀ ht).mpr
                  (mul_le_mul_of_nonneg_left hut hK.le)) ht.le) (by
                rcases h with h | ⟨h, hq⟩
                · rw [h, sub_self, sub_self, zero_div]
                · rw [← h, mul_assoc, ← div_div, div_sub_div _ _ hu.ne' ht.ne', mul_comm (u : ℝ) K, ← mul_sub]
                  refine div_le_div_of_nonneg_right
                    ((div_le_iff₀ ((one_div_pos.mpr hK).trans_le hq)).mpr ?_) (mul_pos hu ht).le
                  rw [mul_right_comm]
                  exact le_mul_of_one_le_left (sub_nonneg.mpr hut) ((div_le_iff₀' hK).mp hq))
              rw [add_sub_cancel] at key
              refine Real.sqrt_le_sqrt (add_le_add ?_ le_rfl)
              refine (le_of_eq_of_le (mul_assoc _ _ _) (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right key hL) zero_le_four)).trans_eq ?_
              rw [div_mul_eq_mul_div, ← mul_div_assoc, mul_assoc]
            have sto_path_fin (K : ℕ) (β g : ℝ) (u : ℕ) (hK : 1 ≤ K) (hL1 : 1 ≤ Real.log β) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hg : ∀ m : ℕ, m + 1 = u → 1 ≤ m → g ≤ 8 * width K β m) :
                g ^ 2 * (u : ℝ) ≤ 2000 * (K * Real.log β) := by
              clear sao_step sao_inv path_step sto_path_anti sto_path_rad
              have hL := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast (α := ℝ).mpr hK) hL1
              have hx0 := zero_le_one.trans hL
              cases u with
              | zero =>
                rw [Nat.cast_zero, mul_zero]
                exact mul_nonneg (Nat.ofNat_nonneg 2000) hx0
              | succ m =>
                have hw := hg m rfl
                unfold width at hw
                rw [mul_assoc, mul_div_assoc] at hw
                rw [Nat.cast_succ]
                generalize (K : ℝ) * Real.log β = x at hL hw hx0 ⊢
                have hg2 := pow_le_one₀ (n := 2) hg0 hg1
                have e : 576 * x + x ≤ 2000 * x := by linarith only [hx0]
                suffices h : g ^ 2 * m ≤ 576 * x from
                  (mul_add_one _ _).trans_le ((add_le_add h (hg2.trans hL)).trans e)
                rcases le_or_gt (m : ℝ) x with h | h
                · have h1 := mul_le_mul_of_nonneg_right hg2 (Nat.cast_nonneg (α := ℝ) m)
                  exact h1.trans (mul_le_mul Nat.one_le_ofNat h (Nat.cast_nonneg m) (Nat.ofNat_nonneg 576))
                · have hw := hw (Nat.one_le_cast.mp (hL.trans h.le))
                  generalize (m : ℝ) = v at h hw ⊢
                  have hv := hx0.trans_lt h
                  have hy0 := div_nonneg hx0 hv.le
                  have h1 := mul_le_of_le_one_left hy0 ((div_lt_one hv).mpr h).le
                  have hyv := div_mul_cancel₀ x hv.ne'
                  generalize x / v = y at hy0 h1 hyv hw
                  rw [← pow_two] at h1
                  have h2 := pow_le_pow_left₀ hg0 hw 2
                  rw [mul_pow, Real.sq_sqrt (add_nonneg (mul_nonneg zero_le_four hy0)
                    (mul_nonneg (Nat.ofNat_nonneg 5) (pow_nonneg hy0 2)))] at h2
                  have h3 : g ^ 2 ≤ 576 * y := by linarith only [h1, h2]
                  refine (mul_le_mul_of_nonneg_right h3 hv.le).trans_eq ?_
                  rw [mul_assoc, hyv]
            have sto_path_ar (x y a b u v w c : ℝ) (hx : |x - a| ≤ u) (hy : |y - b| ≤ v) :
                (6 * v < y - x → b ≤ c → u ≤ v → 4 * v < c - a) ∧
                (v ≤ u → u ≤ w → b ≤ c → c - a ≤ 8 * w → y - x ≤ 10 * w) ∧
                (v ≤ u → 4 * u < b - a → 2 * u < y - x) ∧ (y - x ≤ 6 * v → u ≤ v → b - a ≤ 8 * v) := by
              clear sao_step sao_inv path_step sto_path_anti sto_path_rad sto_path_fin
              have hx := abs_le.mp hx
              have hy := abs_le.mp hy
              have h1 := sub_le_sub hy.2 hx.1
              have h2 := sub_le_sub hx.2 hy.1
              refine ⟨fun h3 h4 hc => ?_, fun h3 h4 h5 hc => ?_, fun h3 h4 => ?_, fun h3 h4 => ?_⟩
              · linarith only [h1, h3, h4, hc]
              · linarith only [h1, h3, h4, h5, hc]
              · linarith only [h2, h3, h4]
              · linarith only [h2, h3, h4]
            intro K n hK hKn adv I μ hμ hest hhat r hr
            have hn := hK.trans hKn
            have hK0 := Nat.le_of_succ_le hK
            have hL1 : 1 ≤ Real.log ((n : ℝ) ^ 4) := by
              have h3 := (Nat.ofNat_le_cast (α := ℝ) (m := 3)).mpr
                ((Nat.le_of_ble_eq_true rfl : 3 ≤ 2 ^ 4).trans (Nat.pow_le_pow_left hn 4))
              rw [Nat.cast_pow] at h3
              exact (Real.le_log_iff_exp_le (three_pos.trans_le h3)).mpr (Real.exp_one_lt_three.le.trans h3)
            revert hest hhat hL1
            generalize (n : ℝ) ^ 4 = β
            intro hest hhat hL1
            have hL := zero_le_one.trans hL1
            have : Nonempty (Fin K) := ⟨⟨0, hK0⟩⟩
            obtain ⟨b, hb⟩ := Finite.exists_max μ
            have hgap : ∀ i, gap μ i = μ b - μ i := fun i => congrArg (· - μ i)
              (le_antisymm (ciSup_le hb) (le_ciSup (Set.finite_range μ).bddAbove b))
            have hlen : (history adv I).length = n := List.length_ofFn
            have key : ∀ (r : ℕ), r ≤ n → ∀ s, s = saoState K n β ((history adv I).take r) →
                b ∈ s.active ∧ (∀ i ∈ s.active, 1 ≤ r → μ b - μ i ≤ 8 * width K β r) ∧
                (∀ i, i ∉ s.active → 4 * width K β (s.tau i) < μ b - μ i ∧
                  ∀ m : ℕ, m + 1 = s.tau i → 1 ≤ m → μ b - μ i ≤ 8 * width K β m) ∧ s.tau0 = none := by
              intro r
              induction r with
              | zero =>
                rintro - s rfl
                exact ⟨Finset.mem_univ b, fun i _ h => absurd h (Nat.not_succ_le_zero 0),
                  fun i hi => absurd (Finset.mem_univ i) hi, rfl⟩
              | succ k ih =>
                intro hr s' hs'
                obtain ⟨s, hs⟩ : ∃ s, s = saoState K n β ((history adv I).take k) := ⟨_, rfl⟩
                obtain ⟨c1, c3, c2, c0⟩ := ih (Nat.le_of_succ_le hr) s hs
                have d := sao_inv K n hK _ _ s hs
                have f := sao_inv K n hK _ _ s' hs'
                have f2 := f.2.1
                have f5 := f.2.2.2.2.1
                have f6 := f.2.2.2.2.2.1
                have hst : s.t = k := by
                  rw [d.2.2.1 c0, List.length_take, hlen, Nat.min_eq_left (Nat.le_of_succ_le hr)]
                rw [List.length_take, hlen, Nat.min_eq_left hr] at f2
                have hstep := sao_step K _ s _ _ c0 d.1 s'
                  (hs'.trans ((path_step K n _ adv I ⟨k, hr⟩).trans (by rw [hs])))
                rw [hst] at hstep
                have hsub := hstep.2.2.2.2.1
                have hstep := hstep.2.2.2.2.2.2
                have hdeact := hstep.2.1
                have hest' := fun i => hest i (k + 1) (Nat.succ_pos k) hr (hs ▸ c0) s' hs'
                have hhat' := fun i => hhat i (k + 1) (Nat.succ_pos k) hr (hs ▸ c0) s' hs'
                have hWa := fun i (hi : i ∈ s.active) => (hest' i).trans (sto_path_rad K β _ _ (k + 1) (k + 1)
                  hL hK0 (Nat.succ_pos k) (Nat.min_eq_right (by
                    by_cases hi' : i ∈ s'.active
                    · exact hr.trans_eq (f5 i hi').1.symm
                    · exact (hdeact i hi hi').1.ge)) (Or.inl rfl))
                have hWi := fun i (hi : i ∉ s'.active) => (hest' i).trans (sto_path_rad K β _ _ (k + 1) (s'.tau i)
                  hL hK0 (f6 i hi).1 (Nat.min_eq_left ((f6 i hi).2.1.trans f2))
                  (Or.inr ⟨rfl, (f6 i hi).2.2.1⟩))
                have hnew := fun i (hi : i ∈ s.active) (hi' : i ∉ s'.active) => (hdeact i hi hi').2.2.elim
                  fun j h => (sto_path_ar _ _ _ _ _ _ 0 _ (hWa i hi) (hWa j h.1)).1 h.2 (hb j) le_rfl
                have hbA : b ∈ s'.active := by_contra fun hbn => (hnew b c1 hbn).not_ge
                  ((sub_self _).trans_le (mul_nonneg zero_le_four (Real.sqrt_nonneg _)))
                refine ⟨hbA, fun i hi _ => (sto_path_ar _ _ _ _ _ _ 0 0 (hWa i (hsub hi)) (hWa b c1)).2.2.2
                    (hstep.2.2.1 i hi b hbA) le_rfl,
                  (and_iff_left_of_imp fun hin => hstep.2.2.2.2.2.2.mpr fun i => ⟨fun hT => ?_, fun hi => ?_⟩).mpr
                    fun i hi' => ?_⟩
                · exact (dist_triangle_right _ _ (μ i)).trans ((add_le_add (hest' i) (hhat' i hT)).trans_eq
                    (add_comm _ _))
                · obtain ⟨g1, g2⟩ := hin i hi
                  obtain ⟨q1, q2, -⟩ := f6 i hi
                  have hwt := sto_path_anti K β _ _ hL q1 (q2.trans f2)
                  refine ⟨fun h2 j hj => ?_, b, hbA,
                    (sto_path_ar _ _ _ _ _ _ 0 0 (hWi i hi) (hWa b c1)).2.2.1 hwt g1⟩
                  have hm := Nat.sub_add_cancel q1
                  have hm1 := Nat.le_of_succ_le_succ (h2.trans_eq hm.symm)
                  have h := (sto_path_ar _ _ _ _ _ _ _ _ (hWi i hi) (hWa j (hsub hj))).2.1 hwt
                    (sto_path_anti K β _ _ hL hm1 (Nat.sub_le _ _))
                    (hb j) (g2 _ hm hm1)
                  rw [Nat.cast_pred q1] at h
                  exact h
                · by_cases hi : i ∈ s.active
                  · rw [(hdeact i hi hi').1]
                    exact ⟨hnew i hi hi', fun m hm h1 => Nat.succ.inj hm ▸ c3 i hi (Nat.succ.inj hm ▸ h1)⟩
                  · rw [(hstep.1 i (Or.inl hi)).1]
                    exact c2 i hi
            obtain ⟨s, hs⟩ : ∃ s, s = saoState K n β ((history adv I).take r) := ⟨_, rfl⟩
            obtain ⟨c1, c3, c2, c0⟩ := key r hr s hs
            have d := sao_inv K n hK _ _ s hs
            have d2 := d.2.1
            rw [List.length_take, hlen, Nat.min_eq_left hr] at d2
            rw [← hs]
            refine ⟨c0, fun i => ?_⟩
            rw [hgap i]
            refine sto_path_fin K _ _ _ hK0 hL1 (sub_nonneg.mpr (hb i))
              ((sub_le_self _ (hμ i).1).trans (hμ b).2) fun m hm h1 => ?_
            by_cases hi : i ∈ s.active
            · rw [Nat.min_eq_right (hr.trans_eq (d.2.2.2.2.1 i hi).1.symm)] at hm
              subst hm
              exact (c3 i hi (Nat.succ_pos m)).trans (mul_le_mul_of_nonneg_left
                (sto_path_anti K β _ _ hL h1 (Nat.le_succ m)) (Nat.ofNat_nonneg 8))
            · rw [Nat.min_eq_left ((d.2.2.2.2.2.1 i hi).2.1.trans d2)] at hm
              exact (c2 i hi).2 m hm h1
          have sto_mid_gap (K : ℕ) (hK : 2 ≤ K)
              (μ : Fin K → ℝ) (hμ : ∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) (hpos : ∃ i, 0 < gap μ i) :
              (∀ i, 0 ≤ gap μ i) ∧ (∀ i, gap μ i ≤ 1) ∧ (∀ i, 0 < gap μ i → minGap μ ≤ gap μ i) ∧
                0 < minGap μ ∧ minGap μ ≤ 1 := by
            have hne : Nonempty (Fin K) := ⟨⟨0, two_pos.trans_le hK⟩⟩
            have h2 : ∀ i, gap μ i ≤ 1 := fun i =>
              sub_le_iff_le_add.2 ((ciSup_le (fun j => (hμ j).2)).trans (le_add_of_nonneg_right (hμ i).1))
            have h5 : ∀ i, 0 < gap μ i → minGap μ ≤ gap μ i := fun i hi =>
              ciInf_le (Set.finite_range fun i : {i // 0 < gap μ i} => gap μ i.1).bddBelow ⟨i, hi⟩
            obtain ⟨i0, hi0⟩ := hpos
            have hne2 : Nonempty {i // 0 < gap μ i} := ⟨⟨i0, hi0⟩⟩
            obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun i : {i // 0 < gap μ i} => gap μ i.1)
            exact ⟨fun i => sub_nonneg.2 (le_ciSup (Set.finite_range μ).bddAbove i), h2, h5,
              j.2.trans_eq hj, (h5 i0 hi0).trans (h2 i0)⟩
          have sto_mid_round (K n : ℕ) (hK : 2 ≤ K) (β : ℝ) (g : Fin K → ℝ)
              (g0 : ∀ i, 0 ≤ g i) (C : ℝ) (hC : 0 ≤ C) (h : History K) (k : ℕ) (hkn : k ≤ n)
              (hk : h.length = k) (s : SAOState K) (hs : s = saoState K n β h) (h0 : s.tau0 = none)
              (hu : ∀ i, g i * (min (s.tau i) k : ℕ) + g i ≤ C) :
              ∑ i, s.p i * g i ≤ (1 + Real.log K + 1) * C * (1 / ((k : ℝ) + 1)) := by
            obtain ⟨_, _, ht, _, hact, hin, hsum, hp, hq⟩ := sao_inv K n hK β h s hs
            have ht' : s.t = k := (ht h0).trans hk
            have hk2 := Nat.cast_add_one_pos (α := ℝ) k
            have hE := div_nonneg hC hk2.le
            rw [← Finset.sum_sdiff (Finset.subset_univ s.active), mul_assoc, mul_one_div]
            refine (add_le_add ?_ ?_).trans_eq (add_mul _ _ _).symm
            · refine le_trans ?_ (mul_le_mul_of_nonneg_right hq hE)
              rw [Finset.sum_mul]
              refine Finset.sum_le_sum (fun i hi => ?_)
              obtain ⟨_, h1, hq1, _, h2⟩ := hin i (Finset.mem_sdiff.1 hi).2
              have h3 := (le_add_of_nonneg_right (g0 i)).trans (hu i)
              rw [min_eq_left (h1.trans_eq ht'), mul_comm] at h3
              rw [h2, ht', mul_div_assoc, mul_assoc, div_mul_eq_mul_div]
              have hq0 := (Nat.one_div_cast_nonneg K).trans hq1
              exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 hk2.le) hq0
            · refine le_trans ?_ (mul_le_mul_of_nonneg_right ((Finset.sum_le_univ_sum_of_nonneg
                (s := s.active) (fun i => (hp i).le)).trans_eq hsum) hE)
              rw [Finset.sum_mul]
              refine Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left ?_ (hp i).le)
              have h2 := hu i
              rw [(hact i hi).1, min_eq_right hkn] at h2
              rw [le_div_iff₀ hk2, mul_add, mul_one]
              exact h2
          have sto_mid_hist (K n : ℕ) (adv : Adversary K) (I : Fin n → Fin K) (k : ℕ) :
              (history adv I).take k =
                ((List.ofFn I).take k).mapIdx (fun m a => (a, adv (((List.ofFn I).take k).take m) a)) := by
            unfold history
            refine List.ext_getElem ?_ (fun m h1 h2 => ?_)
            · rw [List.length_mapIdx, List.length_take, List.length_take, List.length_ofFn, List.length_ofFn]
            · have h3 : m < k := h1.trans_le (List.length_take_le k _)
              rw [List.getElem_take, List.getElem_mapIdx, List.getElem_take, List.getElem_ofFn,
                List.getElem_ofFn, List.take_take, min_eq_left h3.le]
              rfl
          have sto_mid_tower (K n : ℕ) (π : Policy K) (hp0 : ∀ h i, 0 ≤ π h i) (h1 : ∀ h, ∑ i, π h i = 1)
              (adv : Adversary K) (k : Fin n) (Q : History K → Prop) (g : Fin K → ℝ) (b : ℝ) (hb : 0 ≤ b)
              (hQ : ∀ I : Fin n → Fin K, Q ((history adv I).take (k : ℕ)) →
                ∑ a, probAt π adv I ((k : ℕ) + 1) a * g a ≤ b) :
              ∑ I : Fin n → Fin K, pathProb π adv I *
                Set.indicator {I : Fin n → Fin K | Q ((history adv I).take (k : ℕ))}
                  (fun I => g (I k)) I ≤ b := by
            classical
            obtain ⟨hP0, hP1⟩ := path_prob K n π hp0 h1 adv
            have h2 := path_tower K n π h1 adv k
              (fun l a => if Q (l.mapIdx (fun m a => (a, adv (l.take m) a))) then g a else 0)
            simp only [← sto_mid_hist K n adv _ (k : ℕ)] at h2
            simp only [Set.indicator_apply, Set.mem_ofPred_eq]
            rw [h2]
            refine (Finset.sum_le_sum (fun I _ => mul_le_mul_of_nonneg_left ?_ (hP0 I))).trans_eq
              ((Finset.sum_mul _ _ b).symm.trans ((congrArg (· * b) hP1).trans (one_mul b)))
            by_cases hc : Q ((history adv I).take (k : ℕ))
            · simp only [if_pos hc]
              exact hQ I hc
            · simp only [if_neg hc, mul_zero, Finset.sum_const_zero]
              exact hb
          have sto_mid_harm (n : ℕ) : ∑ k : Fin n, 1 / (((k : ℕ) : ℝ) + 1) ≤ 1 + Real.log n := by
            refine le_trans (le_of_eq ?_) (harmonic_le_one_add_log n)
            rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => 1 / ((k : ℝ) + 1)) n, harmonic, Rat.cast_sum]
            exact Finset.sum_congr rfl (fun i _ => by rw [Rat.cast_inv, Rat.cast_natCast, Nat.cast_succ, one_div])
          have sto_mid_log (x : ℝ) (hx : 2 ≤ x) : 1 ≤ 2 * Real.log x := by
            have h1 := (Real.one_sub_inv_le_log_of_pos two_pos).trans (Real.log_le_log two_pos hx)
            rw [inv_eq_one_div, sub_half] at h1
            have h2 := mul_le_mul_of_nonneg_left h1 zero_le_two
            rwa [mul_one_div_cancel two_ne_zero] at h2
          have sto_mid_X (K n : ℕ) (hK : 2 ≤ K) (hKn : K ≤ n) :
              1 ≤ (K : ℝ) * Real.log ((n : ℝ) ^ 4) := by
            have h1 : (2 : ℝ) ≤ K := Nat.ofNat_le_cast.2 hK
            have h2 := h1.trans (Nat.cast_le.2 hKn)
            have h3 := h2.trans (le_self_pow₀ (one_le_two.trans h2) four_ne_zero)
            exact (sto_mid_log _ h3).trans
              (mul_le_mul_of_nonneg_right h1 (Real.log_nonneg (one_le_two.trans h3)))
          have sto_mid_sq (g u d X : ℝ) (g0 : 0 ≤ g) (g1 : g ≤ 1) (d0 : 0 < d) (d1 : d ≤ 1)
              (hg : 0 < g → d ≤ g) (hu : 0 ≤ u) (hX : 1 ≤ X) (hD : 0 ≤ 4000 * X / d)
              (h : g ^ 2 * u ≤ 2000 * X) : g * u + g ≤ 4000 * X / d := by
            rcases g0.eq_or_lt with h1 | h1
            · rwa [← h1, zero_mul, add_zero]
            · rw [le_div_iff₀ d0]
              have h2 := mul_le_mul_of_nonneg_left (hg h1) (mul_nonneg g0 hu)
              have h3 := mul_le_mul_of_nonneg_left d1 g0
              linarith only [h, h2, h3, g1, hX]
          have sto_mid_D (X d : ℝ) (hX : 1 ≤ X) (d0 : 0 < d) : 0 ≤ 4000 * X / d := by
            exact div_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hX)) d0.le
          have sto_mid_alg (a b X d : ℝ) : (1 + a + 1) * (4000 * X / d) * (1 + b) =
              4000 * (2 + a) * X * (1 + b) / d := by
            ring
          have sto_mid (K n : ℕ) (hK : 2 ≤ K) (hKn : K ≤ n) (adv : Adversary K)
              (μ : Fin K → ℝ) (hμ : ∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) (hpos : ∃ i, 0 < gap μ i) :
              ∑ I : Fin n → Fin K, pathProb (sao K n ((n : ℝ) ^ 4)) adv I *
                ∑ k : Fin n, Set.indicator {I : Fin n → Fin K |
                    (saoState K n ((n : ℝ) ^ 4) ((history adv I).take (k : ℕ))).tau0 = none ∧
                    ∀ i, gap μ i ^ 2 *
                      (min ((saoState K n ((n : ℝ) ^ 4) ((history adv I).take (k : ℕ))).tau i) (k : ℕ) : ℕ) ≤
                      2000 * (K * Real.log ((n : ℝ) ^ 4))}
                  (fun I => gap μ (I k)) I ≤
                4000 * (2 + Real.log K) * (K * Real.log ((n : ℝ) ^ 4)) * (1 + Real.log n) / minGap μ := by
            obtain ⟨g0, g1, gm, d0, d1⟩ := sto_mid_gap K hK μ hμ hpos
            have hX := sto_mid_X K n hK hKn
            have hlog := Real.log_natCast_nonneg K
            have hsao := sao_prob K n hK ((n : ℝ) ^ 4)
            refine le_trans ?_ (sto_mid_alg _ _ _ _).le
            revert hX
            generalize (K : ℝ) * Real.log ((n : ℝ) ^ 4) = X
            intro hX
            have hC := sto_mid_D X _ hX d0
            have hCL := mul_nonneg (add_nonneg (add_nonneg zero_le_one hlog) zero_le_one) hC
            refine le_trans ?_ (mul_le_mul_of_nonneg_left (sto_mid_harm n) hCL)
            rw [Finset.sum_congr rfl (fun I _ => Finset.mul_sum _ _ _), Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_le_sum (fun k _ => sto_mid_tower K n _ (fun h i => ((hsao h).1 i).le)
              (fun h => (hsao h).2) adv k (fun h => (saoState K n ((n : ℝ) ^ 4) h).tau0 = none ∧
                ∀ i, gap μ i ^ 2 * (min ((saoState K n ((n : ℝ) ^ 4) h).tau i) (k : ℕ) : ℕ) ≤ 2000 * X)
              (gap μ) _ (mul_nonneg hCL (one_div_nonneg.2 (Nat.cast_add_one_pos _).le)) (fun I hc => ?_))
            rw [((path_est K n hK ((n : ℝ) ^ 4) adv I k k.2.le hc.1).1 k le_rfl).2.2]
            refine sto_mid_round K n hK _ (gap μ) g0 _ hC _ k k.2.le ?_ _ rfl hc.1 (fun i =>
              sto_mid_sq _ _ _ _ (g0 i) (g1 i) d0 d1 (gm i) (Nat.cast_nonneg _) hX hC (hc.2 i))
            rw [List.length_take, history, List.length_ofFn]
            exact min_eq_left k.2.le
          have sto_final : ∀ (K n : ℕ) (hK : 2 ≤ K) (hKn : K ≤ n) (ν : Fin K → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (hν : ∀ i, ν i (Set.Icc 0 1)ᶜ = 0) (hpos : ∃ i, 0 < gap (mean ν) i),
              (∫ ω, (∑ I : Fin n → Fin K, pathProb (sao K n ((n : ℝ) ^ 4)) (tableAdv ω) I *
                pseudoRegret (mean ν) I) ∂(rewardTableMeasure n ν)) ≤
                1000000 * (K : ℝ) / minGap (mean ν) * Real.log (n : ℝ) ^ 2 * Real.log (K : ℝ) := by
            clear sao_step sao_inv path_step path_est_filter path_est_notmem path_est_sum path_est_card path_est_frozen path_est_step path_est_gen path_est path_prob_reward path_prob_history path_prob_cons path_prob_sum path_prob_total path_tower adv_mgf exp3P_regret adv_post_filter adv_post_cons adv_post_zero adv_post_empty adv_post_snoc adv_post_frozen adv_post_late adv_post_core adv_post adv_conc adv_path adv_mid adv_final sto_super bernstein_step hoeffding_step sto_union sto_mid_round sto_mid_hist sto_mid_tower sto_mid_harm sto_mid_X sto_mid_sq sto_mid_D sto_mid_alg
            have sto_final_mean (K : ℕ) (ν : Fin K → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (hν : ∀ i, ν i (Set.Icc 0 1)ᶜ = 0) (i : Fin K) :
                mean ν i ∈ Set.Icc (0 : ℝ) 1 := by
              clear sao_prob path_prob sao_meas sto_conc_est sto_conc_hat sto_path sto_mid_gap sto_mid_log sto_mid
              have h1 : ∀ᵐ x ∂(ν i), x ∈ Set.Icc (0 : ℝ) 1 := hν i
              have h2 := integral_mono_of_nonneg (h1.mono fun x hx => hx.1) (integrable_const (1 : ℝ))
                (h1.mono fun x hx => hx.2)
              rw [integral_const, probReal_univ, one_smul] at h2
              exact ⟨integral_nonneg_of_ae (h1.mono fun x hx => hx.1), h2⟩
            have sto_final_num (x k l d : ℝ) (hx : 2 ≤ x) (k0 : 0 ≤ k) (l0 : 0 ≤ l) (hk : 1 ≤ 2 * k) (hl : 1 ≤ 2 * l) (d0 : 0 < d) (d1 : d ≤ 1) :
                4 + 4000 * (2 + k) * (x * (4 * l)) * (1 + l) / d + 4 ≤ 1000000 * x / d * l ^ 2 * k := by
              clear sao_prob path_prob sao_meas sto_conc_est sto_conc_hat sto_path sto_mid_gap sto_mid_log sto_mid sto_final_mean
              have hQ := hx.trans (le_div_self (zero_le_two.trans hx) d0 d1)
              rw [mul_div_right_comm _ (1 + l) d, mul_div_assoc _ (x * (4 * l)) d,
                mul_div_right_comm x (4 * l) d, mul_div_assoc _ x d]
              generalize x / d = Y at hQ
              have Y0 := zero_le_two.trans hQ
              have h3 := mul_le_mul_of_nonneg_left
                (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk hl) hl) Y0
              have b1 := add_le_add (mul_le_mul_of_nonneg_left hk zero_le_two) (le_refl k)
              have b2 := add_le_add hl (le_refl l)
              have h4 := mul_le_mul b1 b2 (add_nonneg zero_le_one l0)
                (add_nonneg (mul_nonneg zero_le_two (zero_le_one.trans hk)) k0)
              have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg Y0 l0)
              linarith only [h3, h5, hQ]
            have sto_final_pt (ι : Type) [Fintype ι] (P S R : ι → ℝ) (EA EB : Set ι) (N M : ℝ) (hP : ∀ I, 0 ≤ P I) (hR0 : ∀ I, 0 ≤ R I) (hRN : ∀ I, R I ≤ N) (hmid : ∑ I, P I * S I ≤ M) (hS : ∀ I, 0 ≤ S I) (hR : ∀ I, I ∉ EA → I ∉ EB → R I ≤ S I) :
                ENNReal.ofReal (∑ I, P I * R I) ≤
                  (ENNReal.ofReal N * ∑ I, ENNReal.ofReal (P I) * EA.indicator (fun _ => (1 : ENNReal)) I) +
                  ENNReal.ofReal M +
                  ENNReal.ofReal N * ∑ I, ENNReal.ofReal (P I) * EB.indicator (fun _ => (1 : ENNReal)) I := by
              clear sao_prob path_prob sao_meas sto_conc_est sto_conc_hat sto_path sto_mid_gap sto_mid_log sto_mid sto_final_mean sto_final_num
              rw [ENNReal.ofReal_sum_of_nonneg (fun I _ => mul_nonneg (hP I) (hR0 I))]
              refine le_trans ?_ (add_le_add_left (add_le_add_right (ENNReal.ofReal_le_ofReal hmid) _) _)
              rw [ENNReal.ofReal_sum_of_nonneg (fun I _ => mul_nonneg (hP I) (hS I)), Finset.mul_sum,
                Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_le_sum (fun I _ => ?_)
              have hN := (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hRN I) (hP I))).trans_eq
                ((ENNReal.ofReal_mul (hP I)).trans (mul_comm _ _))
              by_cases hA : I ∈ EA
              · rw [Set.indicator_of_mem hA, mul_one]
                exact hN.trans (le_self_add.trans le_self_add)
              · by_cases hB : I ∈ EB
                · rw [Set.indicator_of_mem hB, mul_one]
                  exact hN.trans le_add_self
                · exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hR I hA hB) (hP I))).trans
                    (le_add_self.trans le_self_add)
            have sto_final_int (Ω : Type) [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m] (f : Ω → ℝ) (A B : Ω → ENNReal) (N M e : ℝ) (hN : 0 ≤ N) (hM : 0 ≤ M) (he : 0 ≤ e) (hf : ∀ ω, 0 ≤ f ω) (hB : Measurable B) (hA' : ∫⁻ ω, A ω ∂m ≤ ENNReal.ofReal e) (hB' : ∫⁻ ω, B ω ∂m ≤ ENNReal.ofReal e) (h : ∀ ω, ENNReal.ofReal (f ω) ≤ ENNReal.ofReal N * A ω + ENNReal.ofReal M +
                  ENNReal.ofReal N * B ω) :
                ∫ ω, f ω ∂m ≤ N * e + M + N * e := by
              clear sao_prob path_prob sao_meas sto_conc_est sto_conc_hat sto_path sto_mid_gap sto_mid_log sto_mid sto_final_mean sto_final_num sto_final_pt
              have hNe := mul_nonneg hN he
              by_cases hint : Integrable f m
              · rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg hNe hM) hNe),
                  ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hf),
                  ENNReal.ofReal_add (add_nonneg hNe hM) hNe, ENNReal.ofReal_add hNe hM, ENNReal.ofReal_mul hN]
                refine (lintegral_mono h).trans ?_
                rw [lintegral_add_right _ (hB.const_mul _), lintegral_add_right _ measurable_const,
                  lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                  lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, measure_univ, mul_one]
                exact add_le_add (add_le_add (mul_le_mul' le_rfl hA') le_rfl) (mul_le_mul' le_rfl hB')
              · rw [integral_undef hint]
                exact add_nonneg (add_nonneg hNe hM) hNe
            intro K n hK hKn ν _ hν hpos
            have hμ := sto_final_mean K ν hν
            obtain ⟨g0, g1, _, d0, d1⟩ := sto_mid_gap K hK (mean ν) hμ hpos
            have hsao := sao_prob K n hK ((n : ℝ) ^ 4)
            have hP := fun adv => (path_prob K n _ (fun h i => ((hsao h).1 i).le)
              (fun h => (hsao h).2) adv).1
            have hx : (2 : ℝ) ≤ K := Nat.ofNat_le_cast.2 hK
            have hn := hx.trans (Nat.cast_le.2 hKn)
            have hn0 := two_pos.trans_le hn
            have hmid := fun adv => sto_mid K n hK hKn adv (mean ν) hμ hpos
            have hprob : IsProbabilityMeasure (rewardTableMeasure n ν) := by
              unfold rewardTableMeasure
              infer_instance
            refine (sto_final_int _ _ _ _ _ n _ _ hn0.le (le_trans ?_ (hmid (fun _ _ => 0)))
              (div_nonneg zero_le_four hn0.le)
              (fun ω => Finset.sum_nonneg fun I _ => mul_nonneg (hP _ I)
                (Finset.sum_nonneg fun r _ => g0 (I r))) ?_ (sto_conc_est K n hK hKn ν hν)
              (sto_conc_hat K n hK hKn ν hν) (fun ω => sto_final_pt _ _ _ _ _ _ _ _ (hP _)
                (fun I => Finset.sum_nonneg fun r _ => g0 (I r)) (fun I => ?_) (hmid (tableAdv ω))
                (fun I => Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun J _ => g0 (J k)) I)
                (fun I hA hB => ?_))).trans ?_
            · exact Finset.sum_nonneg fun I _ => mul_nonneg (hP _ I) 
                (Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun J _ => g0 (J k)) I)
            · refine Finset.measurable_sum _ (fun I _ => Measurable.mul (ENNReal.measurable_ofReal.comp
                (Finset.measurable_prod _ (fun r _ =>
                  (sao_meas K n ((n : ℝ) ^ 4) I (r : ℕ) (I r)).2.2.2.2.2.2.2.2))) ?_)
              simp only [exists_eq_left]
              refine Measurable.ite (measurableSet_setOfPred.2 (Measurable.exists fun i => Measurable.exists
                fun r => ?_)) measurable_const measurable_const
              obtain ⟨_, _, _, mT, _, _, _, mG, _⟩ := sao_meas K n ((n : ℝ) ^ 4) I r i
              have mT' := (measurable_from_top (f := ((↑) : ℕ → ℝ))).comp mT
              refine measurable_const.and (measurable_const.and
                ((measurableSet_setOfPred.1 (sao_meas K n ((n : ℝ) ^ 4) I (r - 1) i).2.1).and
                ((measurableSet_setOfPred.1 (measurableSet_le measurable_const mT)).and ?_)))
              refine measurableSet_setOfPred.1 (measurableSet_lt ?_ ?_)
              · exact (measurable_const.div mT').sqrt
              · exact ((mG.div mT').sub measurable_const).abs
            · exact (Finset.sum_le_sum fun r _ => g1 (I r)).trans_eq
                ((Finset.sum_const _).trans (by rw [Finset.card_univ, Fintype.card_fin, nsmul_one]))
            · refine Finset.sum_le_sum fun k _ => ?_
              rw [Set.indicator_of_mem]
              exact sto_path K n hK hKn (tableAdv ω) I (mean ν) hμ
                  (fun i r hr1 hr2 h0 s hs => not_lt.mp (fun hlt => hA ⟨i, r, hr1, hr2, h0, s, hs, hlt⟩))
                  (fun i r hr1 hr2 h0 s hs hT =>
                    not_lt.mp (fun hlt => hB ⟨i, r, hr1, hr2, h0, s, hs, hT, hlt⟩))
                  (k : ℕ) k.2.le
            · rw [mul_div_cancel₀ _ hn0.ne', Real.log_pow, Nat.cast_ofNat]
              exact sto_final_num _ _ _ _ hx (Real.log_natCast_nonneg K)
                (Real.log_natCast_nonneg n) (sto_mid_log _ hx) (sto_mid_log _ hn) d0 d1
          have hA : (0:ℝ) < 1000000 := by norm_num
          refine ⟨1000000, 1000000, hA, hA, ?_⟩
          intro K n hK hKn
          refine ⟨fun adv hadv => adv_final K n hK hKn adv hadv, ?_⟩
          intro ν _ hν E
          refine ⟨fun hpos => sto_final K n hK hKn ν hν hpos, ?_⟩
          intro hzero
          have hpr : ∀ I : Fin n → Fin K, pseudoRegret (mean ν) I = 0 := by
            intro I
            unfold pseudoRegret
            refine Finset.sum_eq_zero (fun r _ => ?_)
            exact hzero (I r)
          simp only [E, hpr, mul_zero, Finset.sum_const_zero, integral_zero]
