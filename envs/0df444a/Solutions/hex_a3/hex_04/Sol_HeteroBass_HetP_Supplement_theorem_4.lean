-- Prove2me | solution 1 for HeteroBass.HetP.Supplement.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:17:04.136996+00:00
-- url     : https://prove2.me/submissions/d0d35e7d-bfdf-47a1-b021-57e354e5c2c4

import Mathlib
import Definitions.hex_a7.hex_7b.Def_HeteroBass_HetP_Model

open HeteroBass
open HeteroBass.HetP

theorem solution {M : ℕ} (hM : 2 ≤ M) (p : ℝ) (q : Fin M → ℝ)
    (hp : 0 < p) (hq : ∀ i, 0 < q i) (hhet : ∃ i j, q i ≠ q j)
    (t : ℝ) (ht : 0 < t) :
    expectedFraction (fun _ : Fin M => p) (completeQ q) t <
      expectedFraction (fun _ : Fin M => p)
        (completeQ (fun _ : Fin M => mean q)) t := by
          classical
          -- ODE comparison lemmas
          have ode : ∀ (f f' : ℝ → ℝ) (r : ℝ), (∀ s, HasDerivAt f (f' s) s) → 0 ≤ f 0 →
              (∀ s, 0 ≤ s → 0 ≤ f' s + r * f s) → ∀ s, 0 ≤ s → 0 ≤ f s := by
            intro f f' r hf h0 hd s hs
            have hg : ∀ s, HasDerivAt (fun s => Real.exp (r * s) * f s)
                (Real.exp (r * s) * (f' s + r * f s)) s := by
              intro s
              have h1 : HasDerivAt (fun s => Real.exp (r * s)) (Real.exp (r * s) * (r * 1)) s :=
                ((hasDerivAt_id s).const_mul r).exp
              exact (h1.fun_mul (hf s)).congr_deriv (by ring)
            have hm : MonotoneOn (fun s => Real.exp (r * s) * f s) (Set.Ici 0) := by
              apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
              · exact fun y _ => (hg y).continuousAt.continuousWithinAt
              · exact fun y _ => (hg y).differentiableAt.differentiableWithinAt
              · intro y hy
                rw [interior_Ici] at hy
                rw [(hg y).deriv]
                exact mul_nonneg (Real.exp_pos _).le (hd y (le_of_lt hy))
            have h2 := hm (Set.self_mem_Ici) (Set.mem_Ici.2 hs) hs
            simp only [mul_zero, Real.exp_zero, one_mul] at h2
            exact nonneg_of_mul_nonneg_right (h0.trans h2) (Real.exp_pos _)
          have odes : ∀ (f f' : ℝ → ℝ) (r : ℝ), (∀ s, HasDerivAt f (f' s) s) → 0 ≤ f 0 →
              (∀ s, 0 < s → 0 < f' s + r * f s) → ∀ s, 0 < s → 0 < f s := by
            intro f f' r hf h0 hd s hs
            have hg : ∀ s, HasDerivAt (fun s => Real.exp (r * s) * f s)
                (Real.exp (r * s) * (f' s + r * f s)) s := by
              intro s
              have h1 : HasDerivAt (fun s => Real.exp (r * s)) (Real.exp (r * s) * (r * 1)) s :=
                ((hasDerivAt_id s).const_mul r).exp
              exact (h1.fun_mul (hf s)).congr_deriv (by ring)
            have hm : StrictMonoOn (fun s => Real.exp (r * s) * f s) (Set.Ici 0) := by
              apply strictMonoOn_of_deriv_pos (convex_Ici 0)
              · exact fun y _ => (hg y).continuousAt.continuousWithinAt
              · intro y hy
                rw [interior_Ici] at hy
                rw [(hg y).deriv]
                exact mul_pos (Real.exp_pos _) (hd y hy)
            have h2 := hm (Set.self_mem_Ici) (Set.mem_Ici.2 hs.le) hs
            simp only [mul_zero, Real.exp_zero, one_mul] at h2
            exact pos_of_mul_pos_right (h0.trans_lt h2) (Real.exp_pos _).le
          have hMR : (2:ℝ) ≤ M := by exact_mod_cast hM
          obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / ((M:ℝ) - 1) := ⟨_, rfl⟩
          have hcpos : 0 < c := by rw [hc]; apply one_div_pos.2; linarith
          -- weak forward equation
          have hwf : ∀ (x : Fin M → ℝ) (f : Finset (Fin M) → ℝ) (s : ℝ),
              HasDerivAt (fun s => ∑ S, f S * transition (fun _ => p) (completeQ x) s ∅ S)
                (∑ T, transition (fun _ => p) (completeQ x) s ∅ T *
                  ∑ j ∈ Tᶜ, (p + (T.card:ℝ) * c * x j) * (f (insert j T) - f T)) s := by
            intro x f s
            have hG : ∀ T, ∑ S, generator (fun _ => p) (completeQ x) T S * f S =
                ∑ j ∈ Tᶜ, (p + (T.card:ℝ) * c * x j) * (f (insert j T) - f T) := by
              intro T
              have hr : ∀ j ∈ Tᶜ, adoptRate (fun _ => p) (completeQ x) T j = p + (T.card:ℝ) * c * x j := by
                intro j hj
                have hj' : j ∉ T := Finset.mem_compl.1 hj
                unfold adoptRate completeQ
                rw [Finset.sum_congr rfl (g := fun _ => c * x j)]
                · rw [Finset.sum_const, nsmul_eq_mul]; ring
                · intro k hk
                  have : k ≠ j := fun h => hj' (h ▸ hk)
                  rw [if_neg this, hc]; ring
              have e1 : ∀ S, generator (fun _ => p) (completeQ x) T S * f S =
                  adopterJumpRate (fun _ => p) (completeQ x) T S * f S -
                  if T = S then (∑ U, adopterJumpRate (fun _ => p) (completeQ x) T U) * f T else 0 := by
                intro S
                unfold generator finiteJumpGenerator
                by_cases h : T = S
                · subst h
                  simp only [if_true]
                  have : (∑ U, if U = T then 0 else adopterJumpRate (fun _ => p) (completeQ x) T U)
                    = (∑ U, adopterJumpRate (fun _ => p) (completeQ x) T U) -
                      adopterJumpRate (fun _ => p) (completeQ x) T T := by
                    rw [← Finset.sum_erase_eq_sub (Finset.mem_univ T), ← Finset.filter_ne',
                      Finset.sum_filter]
                    apply Finset.sum_congr rfl
                    intro U _
                    by_cases hU : U = T <;> simp [hU]
                  rw [this]; ring
                · simp [h]
              rw [Finset.sum_congr rfl (fun S _ => e1 S), Finset.sum_sub_distrib,
                Finset.sum_ite_eq, if_pos (Finset.mem_univ _), Finset.sum_mul, ← Finset.sum_sub_distrib]
              unfold adopterJumpRate
              simp_rw [← mul_sub, Finset.sum_mul]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro j hj
              rw [← hr j hj]
              simp [ite_mul]
            have hE : HasDerivAt (fun s => transition (fun _ => p) (completeQ x) s)
                (transition (fun _ => p) (completeQ x) s * generator (fun _ => p) (completeQ x)) s := by
              let _ : NormedRing (Matrix (Finset (Fin M)) (Finset (Fin M)) ℝ) := Matrix.linftyOpNormedRing
              let _ : NormedAlgebra ℝ (Matrix (Finset (Fin M)) (Finset (Fin M)) ℝ) :=
                Matrix.linftyOpNormedAlgebra
              have _ : CompleteSpace (Matrix (Finset (Fin M)) (Finset (Fin M)) ℝ) :=
                FiniteDimensional.complete ℝ _
              exact hasDerivAt_exp_smul_const (𝕂 := ℝ) (generator (fun _ => p) (completeQ x)) s
            have hE' : ∀ S, HasDerivAt (fun s => transition (fun _ => p) (completeQ x) s ∅ S)
                ((transition (fun _ => p) (completeQ x) s * generator (fun _ => p) (completeQ x)) ∅ S) s := by
              intro S
              exact (hasDerivAt_pi.1 (hasDerivAt_pi.1 hE ∅) S)
            have h1 := HasDerivAt.fun_sum (u := Finset.univ) (fun S _ => (hE' S).const_mul (f S))
            refine h1.congr_deriv ?_
            symm
            rw [Finset.sum_congr rfl (fun T _ => by rw [← hG T, Finset.mul_sum]), Finset.sum_comm]
            apply Finset.sum_congr rfl; intro S _
            have e2 : (transition (fun _ => p) (completeQ x) s * generator (fun _ => p) (completeQ x)) ∅ S
              = ∑ T, transition (fun _ => p) (completeQ x) s ∅ T *
                  generator (fun _ => p) (completeQ x) T S := Matrix.mul_apply
            rw [e2, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro T _
            ring
          have hu0 : ∀ (x : Fin M → ℝ) S, transition (fun _ => p) (completeQ x) 0 ∅ S =
              if S = ∅ then 1 else 0 := by
            intro x S
            unfold transition
            rw [zero_smul, NormedSpace.exp_zero, Matrix.one_apply]
            simp [eq_comm]
          unfold expectedFraction
          obtain ⟨u, hu⟩ : ∃ u : (Fin M → ℝ) → ℝ → Finset (Fin M) → ℝ,
              ∀ x s S, transition (fun _ => p) (completeQ x) s ∅ S = u x s S := ⟨_, fun _ _ _ => rfl⟩
          simp only [hu] at hwf hu0 ⊢
          clear hu
          -- strong forward equation
          have hfw : ∀ x S s, HasDerivAt (fun s => u x s S)
              ((∑ j ∈ S, (p + ((S.erase j).card : ℝ) * c * x j) * u x s (S.erase j)) -
                (∑ j ∈ Sᶜ, (p + (S.card : ℝ) * c * x j)) * u x s S) s := by
            intro x S s
            have h := hwf x (fun T => if T = S then 1 else 0) s
            simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
            refine h.congr_deriv ?_
            simp only [mul_sub, Finset.sum_sub_distrib]
            congr 1
            · have e1 : ∀ T, u x s T * ∑ j ∈ Tᶜ, (p + (T.card:ℝ) * c * x j) * (if insert j T = S then (1:ℝ) else 0)
                  = ∑ j, if j ∈ T then 0 else
                      u x s T * ((p + (T.card:ℝ) * c * x j) * (if insert j T = S then (1:ℝ) else 0)) := by
                intro T
                rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ T)]
                rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun j => j ∈ T)), zero_add]
                · apply Finset.sum_congr
                  · ext j; simp
                  · intro j hj
                    rw [if_neg (Finset.mem_filter.1 hj).2]
                · intro j hj
                  rw [if_pos (Finset.mem_filter.1 hj).2]
              rw [Finset.sum_congr rfl (fun T _ => e1 T), Finset.sum_comm]
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ S)]
              rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun j => ¬ j ∈ S)), add_zero]
              · apply Finset.sum_congr
                · ext j; simp
                · intro j hj
                  rw [Finset.sum_eq_single (S.erase j)]
                  · rw [if_neg (Finset.notMem_erase j S), Finset.insert_erase hj, if_pos rfl]; ring
                  · intro T _ hT
                    by_cases hjT : j ∈ T
                    · rw [if_pos hjT]
                    · rw [if_neg hjT, if_neg]
                      · ring
                      · rintro rfl
                        exact hT (Finset.erase_insert hjT).symm
                  · intro h; exact absurd (Finset.mem_univ _) h
              · intro j hj
                have hj' := (Finset.mem_filter.1 hj).2
                apply Finset.sum_eq_zero
                intro T _
                by_cases hjT : j ∈ T
                · rw [if_pos hjT]
                · rw [if_neg hjT, if_neg]
                  · ring
                  · rintro rfl
                    exact hj' (Finset.mem_insert_self _ _)
            · rw [Finset.sum_eq_single S]
              · simp; ring
              · intro T _ hT
                simp [hT]
              · intro h; exact absurd (Finset.mem_univ _) h
          have hrate : ∀ (x : Fin M → ℝ), (∀ i, 0 < x i) → ∀ (n : ℕ) j, 0 < p + (n:ℝ) * c * x j := by
            intro x hx n j
            have := hx j
            positivity
          -- nonnegativity
          have hnn : ∀ (x : Fin M → ℝ), (∀ i, 0 < x i) → ∀ (n : ℕ) (S : Finset (Fin M)), S.card = n →
              ∀ s, 0 ≤ s → 0 ≤ u x s S := by
            intro x hx n
            induction n with
            | zero =>
              intro S hS
              refine ode _ _ (∑ j ∈ Sᶜ, (p + (S.card : ℝ) * c * x j)) (hfw x S) ?_ ?_
              · rw [hu0]; split_ifs <;> norm_num
              · intro s hs
                rw [Finset.card_eq_zero.1 hS]
                simp
            | succ n ih =>
              intro S hS
              refine ode _ _ (∑ j ∈ Sᶜ, (p + (S.card : ℝ) * c * x j)) (hfw x S) ?_ ?_
              · rw [hu0]; split_ifs <;> norm_num
              · intro s hs
                rw [sub_add_cancel]
                apply Finset.sum_nonneg
                intro j hj
                refine mul_nonneg (hrate x hx _ j).le (ih _ ?_ s hs)
                rw [Finset.card_erase_of_mem hj, hS]; rfl
          have hpos0 : ∀ s, 0 < s → 0 < u q s ∅ := by
            intro s hs
            have h := hfw q ∅
            have h3 := ode (fun s => u q s ∅ - Real.exp (-(M * p) * s)) _ (M * p)
              (fun s => (h s).sub (((hasDerivAt_id s).const_mul (-(M * p))).exp)) (by simp [hu0]) (by
                intro s hs
                simp
                apply le_of_eq
                ring) s hs.le
            have := Real.exp_pos (-(M * p) * s)
            linarith
          have hpos1 : ∀ j s, 0 < s → 0 < u q s {j} := by
            intro j
            refine odes _ _ (∑ k ∈ ({j} : Finset (Fin M))ᶜ, (p + (({j} : Finset (Fin M)).card : ℝ) * c * q k)) (hfw q {j}) ?_ ?_
            · rw [hu0]; split_ifs <;> norm_num
            · intro s hs
              rw [sub_add_cancel]
              simp
              exact mul_pos hp (hpos0 s hs)
          -- derivative of the swap difference
          have hD : ∀ (A : Finset (Fin M)) i j, i ∉ A → j ∉ A → ∀ s, 
              (((∑ k ∈ insert i A, (p + (((insert i A).erase k).card : ℝ) * c * q k) * u q s ((insert i A).erase k)) -
                (∑ k ∈ (insert i A)ᶜ, (p + ((insert i A).card : ℝ) * c * q k)) * u q s (insert i A)) -
               ((∑ k ∈ insert j A, (p + (((insert j A).erase k).card : ℝ) * c * q k) * u q s ((insert j A).erase k)) -
                (∑ k ∈ (insert j A)ᶜ, (p + ((insert j A).card : ℝ) * c * q k)) * u q s (insert j A))) +
               (∑ k ∈ (insert i A)ᶜ, (p + ((insert i A).card : ℝ) * c * q k)) * (u q s (insert i A) - u q s (insert j A)) =
              (A.card : ℝ) * c * (q i - q j) * u q s A +
               ∑ k ∈ A, (p + (A.card : ℝ) * c * q k) * 
                (u q s (insert i (A.erase k)) - u q s (insert j (A.erase k))) +
               ((A.card : ℝ) + 1) * c * (q i - q j) * u q s (insert j A) := by
            have e1 : ∀ (A : Finset (Fin M)) i, i ∉ A → ∀ s,
                (∑ k ∈ insert i A, (p + (((insert i A).erase k).card : ℝ) * c * q k) * u q s ((insert i A).erase k))
                = (p + (A.card : ℝ) * c * q i) * u q s A + 
                  ∑ k ∈ A, (p + (A.card : ℝ) * c * q k) * u q s (insert i (A.erase k)) := by
              intro A i hi s
              rw [Finset.sum_insert hi, Finset.erase_insert hi]
              congr 1
              apply Finset.sum_congr rfl
              intro k hk
              rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hk), Finset.card_insert_of_notMem hi,
                Nat.add_sub_cancel, Finset.erase_insert_of_ne (by rintro rfl; exact hi hk)]
            have e2 : ∀ (A : Finset (Fin M)) i, i ∉ A → 
                (∑ k ∈ (insert i A)ᶜ, (p + ((insert i A).card : ℝ) * c * q k)) =
                (∑ k ∈ Aᶜ, (p + ((A.card : ℝ) + 1) * c * q k)) - (p + ((A.card : ℝ) + 1) * c * q i) := by
              intro A i hi
              rw [Finset.card_insert_of_notMem hi, Finset.compl_insert, 
                Finset.sum_erase_eq_sub (Finset.mem_compl.2 hi)]
              push_cast; rfl
            intro A i j hi hj s
            rw [e1 A i hi, e1 A j hj, e2 A i hi, e2 A j hj]
            simp only [mul_sub, Finset.sum_sub_distrib]
            ring
          have hcmp : ∀ (n : ℕ) (A : Finset (Fin M)), A.card = n → ∀ i j, i ∉ A → j ∉ A → q j ≤ q i →
              ∀ s, 0 ≤ s → u q s (insert j A) ≤ u q s (insert i A) := by
            intro n
            induction n with
            | zero =>
              intro A hA i j hi hj hij s hs
              rw [← sub_nonneg]
              refine ode _ _ (∑ k ∈ (insert i A)ᶜ, (p + ((insert i A).card : ℝ) * c * q k)) (fun s => (hfw q (insert i A) s).sub (hfw q (insert j A) s)) ?_ ?_ s hs
              · simp [hu0]
              · intro s hs
                have h := hD A i j hi hj s
                refine le_of_le_of_eq ?_ h.symm
                rw [Finset.card_eq_zero.1 hA]
                have h1 := hnn q hq _ (insert j ∅) rfl s hs
                have := sub_nonneg.2 hij
                simp only [Finset.card_empty, Finset.sum_empty, Nat.cast_zero]
                simp only [zero_mul, zero_add, add_zero]
                positivity
            | succ n ih =>
              intro A hA i j hi hj hij s hs
              rw [← sub_nonneg]
              refine ode _ _ (∑ k ∈ (insert i A)ᶜ, (p + ((insert i A).card : ℝ) * c * q k)) (fun s => (hfw q (insert i A) s).sub (hfw q (insert j A) s)) ?_ ?_ s hs
              · simp [hu0]
              · intro s hs
                have h := hD A i j hi hj s
                refine le_of_le_of_eq ?_ h.symm
                have h1 := hnn q hq _ (insert j A) rfl s hs
                have h2 := hnn q hq _ A rfl s hs
                have h3 := sub_nonneg.2 hij
                refine add_nonneg (add_nonneg (by positivity) (Finset.sum_nonneg ?_)) (by positivity)
                intro k hk
                refine mul_nonneg (hrate q hq _ k).le (sub_nonneg.2 ?_)
                refine ih _ ?_ i j (fun h => hi (Finset.mem_of_mem_erase h)) 
                  (fun h => hj (Finset.mem_of_mem_erase h)) hij s hs
                rw [Finset.card_erase_of_mem hk, hA]; rfl
          have hcmps : ∀ i j, q j < q i → ∀ s, 0 < s → u q s {j} < u q s {i} := by
            intro i j hij s hs
            rw [← sub_pos]
            have h0 : ∀ i : Fin M, ({i} : Finset (Fin M)) = insert i ∅ := fun i => rfl
            rw [h0 i, h0 j]
            refine odes _ _ (∑ k ∈ (insert i ∅)ᶜ, (p + ((insert i (∅ : Finset (Fin M))).card : ℝ) * c * q k)) (fun s => (hfw q (insert i ∅) s).sub (hfw q (insert j ∅) s)) ?_ ?_ s hs
            · simp [hu0]
            · intro s hs
              have h := hD ∅ i j (by simp) (by simp) s
              refine lt_of_lt_of_eq ?_ h.symm
              have h1 := hpos1 j s hs
              rw [h0 j] at h1
              have := sub_pos.2 hij
              simp only [Finset.card_empty, Finset.sum_empty, Nat.cast_zero]
              simp only [zero_mul, zero_add, add_zero]
              positivity
          -- W comparison
          have hWle : ∀ (m : ℕ) i j, q j ≤ q i → ∀ s, 0 ≤ s →
              (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin M) => T.card = m ∧ j ∈ T ∧ i ∉ T), u q s T) ≤
              (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin M) => T.card = m ∧ i ∈ T ∧ j ∉ T), u q s T) := by
            intro m i j hij s hs
            have hre : ∀ i j : Fin M, i ≠ j →
              (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin M) => T.card = m ∧ i ∈ T ∧ j ∉ T), u q s T) =
              ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin M) => A.card + 1 = m ∧ i ∉ A ∧ j ∉ A),
                u q s (insert i A) := by
              intro i j hne
              refine Finset.sum_nbij' (fun T => T.erase i) (fun A => insert i A) ?_ ?_ ?_ ?_ ?_
              · intro T hT
                obtain ⟨_, h1, h2, h3⟩ := Finset.mem_filter.1 hT
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨by rw [Finset.card_erase_add_one h2, h1], Finset.notMem_erase i T,
                  fun h => h3 (Finset.mem_of_mem_erase h)⟩
              · intro A hA
                obtain ⟨_, h1, h2, h3⟩ := Finset.mem_filter.1 hA
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨by rw [Finset.card_insert_of_notMem h2, h1], Finset.mem_insert_self i A, ?_⟩
                simp [h3, hne.symm]
              · intro T hT
                obtain ⟨_, h1, h2, h3⟩ := Finset.mem_filter.1 hT
                exact Finset.insert_erase h2
              · intro A hA
                obtain ⟨_, h1, h2, h3⟩ := Finset.mem_filter.1 hA
                exact Finset.erase_insert h2
              · intro T hT
                obtain ⟨_, h1, h2, h3⟩ := Finset.mem_filter.1 hT
                simp only [Finset.insert_erase h2]
            by_cases hne : i = j
            · subst hne; exact le_rfl
            · rw [hre i j hne, hre j i (Ne.symm hne)]
              have e : (Finset.univ.filter (fun A : Finset (Fin M) => A.card + 1 = m ∧ j ∉ A ∧ i ∉ A)) =
                  (Finset.univ.filter (fun A : Finset (Fin M) => A.card + 1 = m ∧ i ∉ A ∧ j ∉ A)) := by
                ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
              rw [e]
              apply Finset.sum_le_sum
              intro A hA
              obtain ⟨_, h1, h2, h3⟩ := Finset.mem_filter.1 hA
              exact hcmp _ A rfl i j h2 h3 hij s hs
          have hW1 : ∀ i j, i ≠ j → ∀ s, 
              (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin M) => T.card = 1 ∧ i ∈ T ∧ j ∉ T), u q s T) =
                u q s {i} := by
            intro i j hne s
            rw [← Finset.sum_singleton (fun T => u q s T) {i}]
            apply Finset.sum_congr _ (fun _ _ => rfl)
            ext T
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨h1, h2, h3⟩
              obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
              rw [Finset.mem_singleton.1 h2]
            · rintro rfl
              simp [hne.symm]
          -- the flux functional
          have hX : ∀ (m : ℕ) s,
              2 * ((M:ℝ) * ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin M) => T.card = m),
                u q s T * ∑ j ∈ Tᶜ, (q j - mean q)) =
              ∑ i, ∑ j, (q j - q i) * 
                ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin M) => T.card = m ∧ i ∈ T ∧ j ∉ T), u q s T) -
                 (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin M) => T.card = m ∧ j ∈ T ∧ i ∉ T), u q s T)) := by
            intro m s
            have hM0 : (M:ℝ) ≠ 0 := by linarith
            have e1 : ∀ T : Finset (Fin M), (M:ℝ) * ∑ j ∈ Tᶜ, (q j - mean q) = 
                ∑ i, ∑ j, if i ∈ T ∧ j ∉ T then (q j - q i) else 0 := by
              intro T
              have a1 : (M:ℝ) * ∑ j ∈ Tᶜ, (q j - mean q) = ∑ j ∈ Tᶜ, ∑ i, (q j - q i) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro j _
                rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, 
                  nsmul_eq_mul, mul_sub]
                unfold mean
                rw [mul_div_cancel₀ _ hM0]
              have a2 : ∑ j ∈ Tᶜ, ∑ i, (q j - q i) = ∑ j ∈ Tᶜ, ∑ i ∈ T, (q j - q i) + 
                  ∑ j ∈ Tᶜ, ∑ i ∈ Tᶜ, (q j - q i) := by
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl; intro j _
                rw [Finset.sum_add_sum_compl]
              have a3 : ∑ j ∈ Tᶜ, ∑ i ∈ Tᶜ, (q j - q i) = 0 := by
                simp only [Finset.sum_sub_distrib]
                rw [sub_eq_zero, Finset.sum_comm]
              have a4 : ∑ i, ∑ j, (if i ∈ T ∧ j ∉ T then (q j - q i) else 0) = 
                  ∑ i ∈ T, ∑ j ∈ Tᶜ, (q j - q i) := by
                rw [← Finset.sum_add_sum_compl T]
                rw [Finset.sum_eq_zero (s := Tᶜ), add_zero]
                · apply Finset.sum_congr rfl; intro i hi
                  rw [← Finset.sum_add_sum_compl T]
                  rw [Finset.sum_eq_zero (s := T), zero_add]
                  · apply Finset.sum_congr rfl; intro j hj
                    rw [if_pos ⟨hi, Finset.mem_compl.1 hj⟩]
                  · intro j hj
                    rw [if_neg (fun h => h.2 hj)]
                · intro i hi
                  apply Finset.sum_eq_zero; intro j _
                  rw [if_neg (fun h => (Finset.mem_compl.1 hi) h.1)]
              rw [a1, a2, a3, add_zero, a4, Finset.sum_comm]
            have e2 : (M:ℝ) * ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin M) => T.card = m),
                u q s T * ∑ j ∈ Tᶜ, (q j - mean q) = 
                ∑ i, ∑ j, (q j - q i) * 
                (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin M) => T.card = m ∧ i ∈ T ∧ j ∉ T), u q s T) := by
              have b1 : (M:ℝ) * ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin M) => T.card = m),
                u q s T * ∑ j ∈ Tᶜ, (q j - mean q) = 
                ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin M) => T.card = m),
                  ∑ i, ∑ j, if i ∈ T ∧ j ∉ T then u q s T * (q j - q i) else 0 := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro T _
                rw [mul_left_comm, e1, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro i _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro j _
                rw [mul_ite, mul_zero]
              rw [b1, Finset.sum_comm]
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro j _
              rw [← Finset.sum_filter, Finset.filter_filter, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro T _
              ring
            rw [two_mul]
            nth_rewrite 2 [e2]
            rw [e2]
            nth_rewrite 2 [Finset.sum_comm]
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro i _
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro j _
            ring
          have hterm : ∀ (m : ℕ) s, 0 ≤ s → ∀ i j, (q j - q i) * 
                ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin M) => T.card = m ∧ i ∈ T ∧ j ∉ T), u q s T) -
                 (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin M) => T.card = m ∧ j ∈ T ∧ i ∉ T), u q s T)) ≤ 0 := by
            intro m s hs i j
            rcases le_total (q j) (q i) with h | h
            · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (sub_nonneg.2 (hWle m i j h s hs))
            · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h) (sub_nonpos.2 (hWle m j i h s hs))
          have hXle : ∀ (m : ℕ) s, 0 ≤ s → ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin M) => T.card = m),
                u q s T * ∑ j ∈ Tᶜ, (q j - mean q) ≤ 0 := by
            intro m s hs
            have h := hX m s
            have h1 : ∑ i, ∑ j, (q j - q i) * 
                ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin M) => T.card = m ∧ i ∈ T ∧ j ∉ T), u q s T) -
                 (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin M) => T.card = m ∧ j ∈ T ∧ i ∉ T), u q s T)) ≤ 0 :=
              Finset.sum_nonpos (fun i _ => Finset.sum_nonpos (fun j _ => hterm m s hs i j))
            by_contra hcon
            have := mul_pos (show (0:ℝ) < M by linarith) (not_le.1 hcon)
            linarith
          have hXlt : ∀ s, 0 < s → ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin M) => T.card = 1),
                u q s T * ∑ j ∈ Tᶜ, (q j - mean q) < 0 := by
            intro s hs
            have h := hX 1 s
            have h1 : ∑ i, ∑ j, (q j - q i) * 
                ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin M) => T.card = 1 ∧ i ∈ T ∧ j ∉ T), u q s T) -
                 (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin M) => T.card = 1 ∧ j ∈ T ∧ i ∉ T), u q s T)) < 0 := by
              obtain ⟨a, b, hab⟩ : ∃ a b, q b < q a := by
                obtain ⟨i, j, hij⟩ := hhet
                rcases lt_or_gt_of_ne hij with h | h
                · exact ⟨j, i, h⟩
                · exact ⟨i, j, h⟩
              have hne : a ≠ b := by rintro rfl; exact lt_irrefl _ hab
              refine Finset.sum_neg' (fun i _ => Finset.sum_nonpos (fun j _ => hterm 1 s hs.le i j)) 
                ⟨a, Finset.mem_univ _, ?_⟩
              refine Finset.sum_neg' (fun j _ => hterm 1 s hs.le a j) ⟨b, Finset.mem_univ _, ?_⟩
              rw [hW1 a b hne, hW1 b a hne.symm]
              exact mul_neg_of_neg_of_pos (sub_neg.2 hab) (sub_pos.2 (hcmps a b hab s hs))
            by_contra hcon
            have := mul_nonneg (show (0:ℝ) ≤ M by linarith) (not_lt.1 hcon)
            linarith
          -- tails
          obtain ⟨F, hF⟩ : ∃ F : (Fin M → ℝ) → ℕ → ℝ → ℝ, ∀ x n s, F x n s = 
              ∑ S : Finset (Fin M), (if n ≤ S.card then (1:ℝ) else 0) * u x s S := ⟨_, fun _ _ _ => rfl⟩
          obtain ⟨mu, hmu⟩ : ∃ mu : ℕ → ℝ, ∀ n, mu n = ((M:ℝ) - n) * (p + n * c * mean q) := 
            ⟨_, fun _ => rfl⟩
          obtain ⟨X, hXd⟩ : ∃ X : (Fin M → ℝ) → ℕ → ℝ → ℝ, ∀ x m s, X x m s =
              ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin M) => T.card = m),
                u x s T * ∑ j ∈ Tᶜ, (x j - mean q) := ⟨_, fun _ _ _ => rfl⟩
          have hFd : ∀ x n s, HasDerivAt (F x (n+1)) 
              (mu n * (F x n s - F x (n+1) s) + n * c * X x n s) s := by
            intro x n s
            have h := hwf x (fun S => if n + 1 ≤ S.card then (1:ℝ) else 0) s
            have e0 : F x (n+1) = fun s => ∑ S : Finset (Fin M), (if n+1 ≤ S.card then (1:ℝ) else 0) * u x s S := by
              funext s; exact hF x (n+1) s
            rw [e0]
            refine h.congr_deriv ?_
            have e1 : F x n s - F x (n+1) s = ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin M) => T.card = n), u x s T := by
              rw [hF, hF, ← Finset.sum_sub_distrib, Finset.sum_filter]
              apply Finset.sum_congr rfl; intro T _
              by_cases h1 : T.card = n
              · simp [h1]
              · by_cases h2 : n ≤ T.card
                · have h3 : n + 1 ≤ T.card := by omega
                  simp [h1, h2, h3]
                · have h3 : ¬ n + 1 ≤ T.card := by omega
                  simp [h1, h2, h3]
            have e1' : F x n s - (∑ S : Finset (Fin M), (if n+1 ≤ S.card then (1:ℝ) else 0) * u x s S) = ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin M) => T.card = n), u x s T := by
              rw [← e1, hF x (n+1) s]
            rw [e1']
            rw [hXd, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_filter]
            apply Finset.sum_congr rfl; intro T _
            by_cases h1 : T.card = n
            · rw [if_pos h1]
              have e2 : ∀ j ∈ Tᶜ, (p + (T.card:ℝ) * c * x j) * ((if n + 1 ≤ (insert j T).card then (1:ℝ) else 0) - 
                  (if n + 1 ≤ T.card then (1:ℝ) else 0)) = (p + n * c * mean q) + n * c * (x j - mean q) := by
                intro j hj
                rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hj), h1, if_pos le_rfl, if_neg (by omega)]
                ring
              rw [Finset.sum_congr rfl e2, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, 
                Finset.card_compl, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by 
                  simpa using Finset.card_le_univ T), h1, hmu]
              ring
            · rw [if_neg h1]
              rw [Finset.sum_eq_zero, mul_zero]
              intro j hj
              rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hj)]
              by_cases h2 : n + 1 ≤ T.card
              · rw [if_pos h2, if_pos (by omega)]; ring
              · rw [if_neg h2, if_neg (by omega)]; ring
          have hX0 : ∀ n s, X (fun _ => mean q) n s = 0 := by
            intro n s
            rw [hXd]; simp
          have hF0 : ∀ n, F (fun _ => mean q) n 0 = F q n 0 := by
            intro n
            rw [hF, hF]
            simp only [hu0]
          have hFz : ∀ x s, HasDerivAt (F x 0) 0 s := by
            intro x s
            have h := hwf x (fun S => 1) s
            have e0 : F x 0 = fun s => ∑ S : Finset (Fin M), (1:ℝ) * u x s S := by
              funext s; rw [hF]; simp
            rw [e0]
            refine h.congr_deriv (by simp)
          have hFz' : ∀ s, F (fun _ => mean q) 0 s = F q 0 s := by
            intro s
            have hc : ∀ x, F x 0 s = F x 0 0 := fun x =>
              is_const_of_deriv_eq_zero (fun s => (hFz x s).differentiableAt) (fun s => (hFz x s).deriv) s 0
            rw [hc, hc, hF0]
          have hmean : 0 < mean q := by
            unfold mean
            refine div_pos (Finset.sum_pos (fun i _ => hq i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) (by linarith)
          have hmuge : ∀ n, n ≤ M → 0 ≤ mu n := by
            intro n hn
            have : (n:ℝ) ≤ M := by exact_mod_cast hn
            rw [hmu]
            exact mul_nonneg (by linarith) (by positivity)
          have hE : ∀ n, n ≤ M → ∀ s, 0 ≤ s → 0 ≤ F (fun _ => mean q) n s - F q n s := by
            intro n
            induction n with
            | zero => intro _ s _; rw [hFz', sub_self]
            | succ n ih =>
              intro hn s hs
              refine ode _ _ (mu n) (fun s => (hFd (fun _ => mean q) n s).sub (hFd q n s)) ?_ ?_ s hs
              · simp [hF0]
              · intro s hs
                have h1 := mul_nonneg (hmuge n (by omega)) (ih (by omega) s hs)
                have h2 := hXle n s hs
                rw [← hXd] at h2
                have h3 : 0 ≤ (n:ℝ) * c * (- X q n s) := mul_nonneg (by positivity) (by linarith)
                rw [hX0]
                simp only [Pi.sub_apply]
                nlinarith
          have hE2 : ∀ s, 0 < s → 0 < F (fun _ => mean q) (1+1) s - F q (1+1) s := by
            intro s hs
            refine odes _ _ (mu 1) (fun s => (hFd (fun _ => mean q) 1 s).sub (hFd q 1 s)) ?_ ?_ s hs
            · simp [hF0]
            · intro s hs
              have h1 := mul_nonneg (hmuge 1 (by omega)) (hE 1 (by omega) s hs.le)
              have h2 := hXlt s hs
              rw [← hXd] at h2
              have h3 : 0 < ((1:ℕ):ℝ) * c * (- X q 1 s) := mul_pos (by simpa using hcpos) (by linarith)
              rw [hX0]
              simp only [Pi.sub_apply]
              nlinarith
          have hsum : ∀ x, ∑ S : Finset (Fin M), (S.card : ℝ) * u x t S = ∑ n ∈ Finset.range M, F x (n+1) t := by
            intro x
            simp only [hF]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro S _
            rw [← Finset.sum_mul]
            congr 1
            rw [Finset.sum_boole]
            have : (Finset.range M).filter (fun n => n + 1 ≤ S.card) = Finset.range S.card := by
              ext n
              have : S.card ≤ M := by simpa using Finset.card_le_univ S
              simp only [Finset.mem_filter, Finset.mem_range]
              omega
            rw [this, Finset.card_range]
          rw [hsum, hsum]
          apply mul_lt_mul_of_pos_left _ (one_div_pos.2 (by linarith))
          apply Finset.sum_lt_sum
          · intro n hn
            have := hE (n+1) (by have := Finset.mem_range.1 hn; omega) t ht.le
            linarith
          · refine ⟨1, Finset.mem_range.2 (by omega), ?_⟩
            have := hE2 t ht
            linarith
