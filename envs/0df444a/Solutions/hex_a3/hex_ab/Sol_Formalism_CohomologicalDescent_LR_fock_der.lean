-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LR.fock_der
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:53:36.267357+00:00
-- url     : https://prove2.me/submissions/ba6e7433-c901-4837-bf7a-96286d496fa3

import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_0f.hex_60.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQHW
import Definitions.hex_36.hex_35.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQWordAdj
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_dd.hex_b5.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RowGenDerivative
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open MvPolynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility

section
variable {σ : Type*} [DecidableEq σ]

noncomputable def aux_fac (m : σ →₀ ℕ) : ℚ := ((∏ k ∈ m.support, (m k).factorial : ℕ) : ℚ)

theorem aux_fock_sub {f g : MvPolynomial σ ℚ} {s : Finset (σ →₀ ℕ)} (h : f.support ⊆ s) :
    fockQ f g = ∑ m ∈ s, f.coeff m * g.coeff m * aux_fac m := by
  unfold fockQ aux_fac
  refine Finset.sum_subset h (fun m _ hm => ?_)
  rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul, zero_mul]

theorem aux_add_left (f f' g : MvPolynomial σ ℚ) : fockQ (f + f') g = fockQ f g + fockQ f' g := by
  have h1 : (f + f').support ⊆ f.support ∪ f'.support := support_add
  rw [aux_fock_sub h1, aux_fock_sub (s := f.support ∪ f'.support) Finset.subset_union_left,
    aux_fock_sub (s := f.support ∪ f'.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun m _ => by rw [coeff_add]; ring)

theorem aux_symm (f g : MvPolynomial σ ℚ) : fockQ f g = fockQ g f := by
  rw [aux_fock_sub (s := f.support ∪ g.support) Finset.subset_union_left,
    aux_fock_sub (s := f.support ∪ g.support) Finset.subset_union_right]
  exact Finset.sum_congr rfl (fun m _ => by ring)

theorem aux_add_right (f g g' : MvPolynomial σ ℚ) : fockQ f (g + g') = fockQ f g + fockQ f g' := by
  rw [aux_symm, aux_add_left, aux_symm g, aux_symm g']

theorem aux_mono (m m' : σ →₀ ℕ) (x y : ℚ) :
    fockQ (monomial m x) (monomial m' y) = if m = m' then x * y * aux_fac m else 0 := by
  have h : (monomial m x : MvPolynomial σ ℚ).support ⊆ {m} := support_monomial_subset
  rw [aux_fock_sub h, Finset.sum_singleton, coeff_monomial, coeff_monomial, if_pos rfl]
  by_cases e : m = m'
  · rw [if_pos e, if_pos e.symm]
  · rw [if_neg e, if_neg (Ne.symm e), mul_zero, zero_mul]

theorem aux_fac_univ [Fintype σ] (m : σ →₀ ℕ) : aux_fac m = ∏ k, ((m k).factorial : ℚ) := by
  unfold aux_fac
  rw [Nat.cast_prod]
  refine Finset.prod_subset (Finset.subset_univ _) (fun k _ hk => ?_)
  rw [Finsupp.notMem_support_iff.mp hk]
  simp

theorem aux_fac_single [Fintype σ] (m : σ →₀ ℕ) (u : σ) :
    aux_fac (m + Finsupp.single u 1) = ((m u : ℚ) + 1) * aux_fac m := by
  rw [aux_fac_univ, aux_fac_univ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
    ← Finset.mul_prod_erase Finset.univ (fun k => ((m k).factorial : ℚ)) (Finset.mem_univ u)]
  have e : ∏ k ∈ Finset.univ.erase u, (((m + Finsupp.single u 1 : σ →₀ ℕ) k).factorial : ℚ)
      = ∏ k ∈ Finset.univ.erase u, ((m k).factorial : ℚ) := by
    refine Finset.prod_congr rfl (fun k hk => ?_)
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.mem_erase.mp hk).1, add_zero]
  rw [e, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
  push_cast; ring
end

section
variable {r n : ℕ}

noncomputable def aux_E (u v : Fin r × Fin n) : Derivation ℚ (MvPolynomial (Fin r × Fin n) ℚ) (MvPolynomial (Fin r × Fin n) ℚ) :=
  mkDerivation ℚ fun w => if w = v then X u else 0

theorem aux_E_mono (u v : Fin r × Fin n) (m : Fin r × Fin n →₀ ℕ) (x : ℚ) :
    aux_E u v (monomial m x) = monomial (m - Finsupp.single v 1 + Finsupp.single u 1) (x * (m v : ℚ)) := by
  unfold aux_E
  rw [mkDerivation_monomial, Finsupp.sum, Finset.sum_eq_single v]
  · rw [if_pos rfl, smul_eq_mul, X, monomial_mul, mul_one, smul_monomial, smul_eq_mul]
  · intro w _ hw
    rw [if_neg hw, smul_zero]
  · intro h
    simp [Finsupp.notMem_support_iff.mp h]

theorem aux_E_adj (u v : Fin r × Fin n) (m m' : Fin r × Fin n →₀ ℕ) (x y : ℚ) :
    fockQ (aux_E u v (monomial m x)) (monomial m' y) = fockQ (monomial m x) (aux_E v u (monomial m' y)) := by
  rw [aux_E_mono, aux_E_mono, aux_mono, aux_mono]
  by_cases huv : u = v
  · subst huv
    have key : ∀ k : Fin r × Fin n →₀ ℕ, k u ≠ 0 → k - Finsupp.single u 1 + Finsupp.single u 1 = k := by
      intro k hk
      exact tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
    by_cases e : m = m'
    · subst e
      by_cases h0 : m u = 0
      · rw [h0, Nat.cast_zero, mul_zero, mul_zero]
        simp
      · rw [key m h0, if_pos rfl, if_pos rfl]; ring
    · have l : (if m - Finsupp.single u 1 + Finsupp.single u 1 = m' then
          x * (m u : ℚ) * y * aux_fac (m - Finsupp.single u 1 + Finsupp.single u 1) else 0) = 0 := by
        by_cases h0 : m u = 0
        · rw [h0]; simp
        · rw [key m h0, if_neg e]
      have rr : (if m = m' - Finsupp.single u 1 + Finsupp.single u 1 then x * (y * (m' u : ℚ)) * aux_fac m else 0) = 0 := by
        by_cases h0 : m' u = 0
        · rw [h0]; simp
        · rw [key m' h0, if_neg e]
      rw [l, rr]
  · have fwd : m v ≠ 0 → m - Finsupp.single v 1 + Finsupp.single u 1 = m' →
        m' u ≠ 0 ∧ m = m' - Finsupp.single u 1 + Finsupp.single v 1 := by
      intro h0 h
      refine ⟨by rw [← h, Finsupp.add_apply, Finsupp.single_eq_same]; omega, ?_⟩
      rw [← h, add_tsub_cancel_right]
      exact (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))).symm
    have bwd : m' u ≠ 0 → m = m' - Finsupp.single u 1 + Finsupp.single v 1 →
        m v ≠ 0 ∧ m - Finsupp.single v 1 + Finsupp.single u 1 = m' := by
      intro h0 h
      refine ⟨by rw [h, Finsupp.add_apply, Finsupp.single_eq_same]; omega, ?_⟩
      rw [h, add_tsub_cancel_right]
      exact tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
    by_cases h : m v ≠ 0 ∧ m - Finsupp.single v 1 + Finsupp.single u 1 = m'
    · obtain ⟨h0, h1⟩ := h
      obtain ⟨h2, h3⟩ := fwd h0 h1
      rw [if_pos h1, if_pos h3]
      set k := m - Finsupp.single v 1 with hk
      have hm : m = k + Finsupp.single v 1 :=
        (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))).symm
      have e1 : aux_fac m = ((k v : ℚ) + 1) * aux_fac k := by
        conv_lhs => rw [hm]
        exact aux_fac_single k v
      have e2 : aux_fac (k + Finsupp.single u 1) = ((k u : ℚ) + 1) * aux_fac k := aux_fac_single k u
      have mv : (m v : ℚ) = (k v : ℚ) + 1 := by
        have : m v = k v + 1 := by
          conv_lhs => rw [hm]
          rw [Finsupp.add_apply, Finsupp.single_eq_same]
        rw [this]; push_cast; ring
      have mu : (m' u : ℚ) = (k u : ℚ) + 1 := by
        have : m' u = k u + 1 := by rw [← h1, Finsupp.add_apply, Finsupp.single_eq_same]
        rw [this]; push_cast; ring
      rw [e1, e2, mv, mu]; ring
    · have l : (if m - Finsupp.single v 1 + Finsupp.single u 1 = m' then
          x * (m v : ℚ) * y * aux_fac (m - Finsupp.single v 1 + Finsupp.single u 1) else 0) = 0 := by
        split_ifs with h1
        · have h0 : m v = 0 := by
            by_contra h0; exact h ⟨h0, h1⟩
          rw [h0]; simp
        · rfl
      have rr : (if m = m' - Finsupp.single u 1 + Finsupp.single v 1 then x * (y * (m' u : ℚ)) * aux_fac m else 0) = 0 := by
        split_ifs with h1
        · have h0 : m' u = 0 := by
            by_contra h0; exact h (bwd h0 h1)
          rw [h0]; simp
        · rfl
      rw [l, rr]

theorem aux_E_fock (u v : Fin r × Fin n) (f g : MvPolynomial (Fin r × Fin n) ℚ) :
    fockQ (aux_E u v f) g = fockQ f (aux_E v u g) := by
  induction f using MvPolynomial.induction_on' with
  | monomial m x =>
    induction g using MvPolynomial.induction_on' with
    | monomial m' y => exact aux_E_adj u v m m' x y
    | add p q hp hq => rw [aux_add_right, hp, hq, map_add, aux_add_right]
  | add p q hp hq => rw [map_add, aux_add_left, hp, hq, aux_add_left]

theorem aux_der_sum (a b : Fin r) (f : MvPolynomial (Fin r × Fin n) ℚ) :
    der r n a b f = ∑ j : Fin n, aux_E (a, j) (b, j) f := by
  have h : der r n a b = ∑ j : Fin n, aux_E (r := r) (n := n) (a, j) (b, j) := by
    refine MvPolynomial.derivation_ext (fun w => ?_)
    have hs : (∑ j : Fin n, aux_E (r := r) (n := n) (a, j) (b, j)) (X w)
        = ∑ j : Fin n, aux_E (a, j) (b, j) (X w) := by
      rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
      rfl
    rw [hs]
    unfold der aux_E
    rw [mkDerivation_X]
    simp only [mkDerivation_X]
    obtain ⟨c, j⟩ := w
    by_cases hc : c = b
    · subst hc
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        rw [if_neg]
        intro e; exact hi (Prod.mk.inj e).2.symm
      · intro h; exact absurd (Finset.mem_univ j) h
    · rw [if_neg hc]
      refine (Finset.sum_eq_zero (fun i _ => if_neg (fun e => hc (Prod.mk.inj e).1))).symm
  rw [h, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  rfl

theorem aux_sum_left {ι : Type*} (s : Finset ι) (F : ι → MvPolynomial (Fin r × Fin n) ℚ) (g : MvPolynomial (Fin r × Fin n) ℚ) :
    fockQ (∑ i ∈ s, F i) g = ∑ i ∈ s, fockQ (F i) g := by
  classical
  induction s using Finset.induction with
  | empty => simp [fockQ]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, aux_add_left, ih]
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility
theorem _root_.solution {r n : ℕ} (a b : Fin r) (f g : MvPolynomial (Fin r × Fin n) ℚ) :
    fockQ (der r n a b f) g = fockQ f (der r n b a g)  := by
  rw [aux_der_sum, aux_der_sum, aux_sum_left, aux_symm f, aux_sum_left]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [aux_E_fock, aux_symm]

