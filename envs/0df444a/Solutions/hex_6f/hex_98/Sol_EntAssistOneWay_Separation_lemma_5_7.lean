-- Prove2me | solution 1 for EntAssistOneWay.Separation.lemma_5_7
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T23:06:06.582674+00:00
-- url     : https://prove2.me/submissions/b6fe1393-9e9c-4973-b8cf-81fded3ce1de

import Definitions.hex_2d.hex_f2.Def_EntAssistOneWay_Separation_GroupProblems

open scoped BigOperators ComplexOrder
open Classical

namespace EntAssistOneWay.Separation.Lemma57Aux

/-- The sign character of ZMod 2 with values in ZMod 3. -/
def chi (a : ZMod 2) : ZMod 3 := if a = 0 then 1 else -1

lemma chi_add (a b : ZMod 2) : chi (a + b) = chi a * chi b := by
  revert a b; unfold chi; decide

lemma sum_chi (r : ℕ) (x : Fin r → ZMod 2) :
    ∑ y : Fin r → ZMod 2, chi (∑ i, x i * y i) = if x = 0 then (2 : ZMod 3) ^ r else 0 := by
  split_ifs with hx
  · subst hx
    simp [chi, ZMod.card]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hx (funext h)
    have hi1 : x i = 1 := by
      revert hi; generalize x i = a; revert a; decide
    set S := ∑ y : Fin r → ZMod 2, chi (∑ i, x i * y i) with hS
    have hflip : S = -S := by
      have h1 : S = ∑ y : Fin r → ZMod 2,
          chi (∑ j, x j * (y + (Pi.single i (1 : ZMod 2) : Fin r → ZMod 2)) j) :=
        (Equiv.sum_comp (Equiv.addRight (Pi.single i (1 : ZMod 2) : Fin r → ZMod 2))
          (fun y : Fin r → ZMod 2 => chi (∑ j, x j * y j))).symm
      refine h1.trans ?_
      rw [hS, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have h2 : ∑ j, x j * (y + (Pi.single i (1 : ZMod 2) : Fin r → ZMod 2)) j =
          (∑ j, x j * y j) + 1 := by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        congr 1
        simp [Pi.single_apply, hi1]
      rw [h2, chi_add]
      have : chi 1 = -1 := by decide
      rw [this]; ring
    have h2 : (2 : ZMod 3) * S = 0 := by linear_combination hflip
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h (by decide)
    · exact h

end EntAssistOneWay.Separation.Lemma57Aux

open EntAssistOneWay.Separation EntAssistOneWay.Separation.Lemma57Aux in
theorem solution (r : ℕ) : IsUnit (dotIndicator r).det := by
  let V := Fin r → ZMod 2
  let H : Matrix V V (ZMod 3) := Matrix.of fun x y => chi (∑ i, x i * y i)
  let J : Matrix V V (ZMod 3) := Matrix.of fun _ _ => 1
  let E : Matrix V V (ZMod 3) := Matrix.of fun _ z => if z = 0 then 1 else 0
  have hM : dotIndicator r = (2 : ZMod 3) • (J + H) := by
    ext x y
    simp only [dotIndicator, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, J, H, chi,
      smul_eq_mul]
    split_ifs <;> decide
  have hJH : J * H = (2 : ZMod 3) ^ r • E := by
    ext x z
    simp only [Matrix.mul_apply, Matrix.of_apply, one_mul, Matrix.smul_apply, J, H, E,
      smul_eq_mul]
    have := sum_chi r z
    simp_rw [mul_comm _ (z _)]
    rw [this]
    split_ifs <;> simp
  have hHH : H * H = (2 : ZMod 3) ^ r • (1 : Matrix V V (ZMod 3)) := by
    ext x z
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, H,
      smul_eq_mul]
    have h1 : ∀ y : V, chi (∑ i, x i * y i) * chi (∑ i, y i * z i) =
        chi (∑ i, (x + z) i * y i) := by
      intro y
      rw [← chi_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      show x i * y i + y i * z i = (x i + z i) * y i
      ring
    simp_rw [h1]
    rw [sum_chi]
    have h2 : x + z = 0 ↔ x = z := by
      constructor
      · intro h; funext i
        have := congrFun h i
        change x i + z i = 0 at this
        revert this; generalize x i = a; generalize z i = b; revert a b; decide
      · rintro rfl; funext i
        change x i + x i = 0
        generalize x i = a; revert a; decide
    by_cases hxz : x = z
    · rw [if_pos (h2.mpr hxz), if_pos hxz, mul_one]
    · rw [if_neg (mt h2.mp hxz), if_neg hxz, mul_zero]
  have hEE : E * E = E := by
    ext x z
    simp only [Matrix.mul_apply, Matrix.of_apply, E, mul_ite, mul_one, mul_zero]
    split_ifs
    · exact (Finset.sum_eq_single (0 : V) (fun b _ hb => if_neg hb) (by simp)).trans (if_pos rfl)
    · exact Finset.sum_const_zero
  have hE3 : E + E + E = 0 := by
    ext x z
    simp only [Matrix.add_apply, Matrix.of_apply, Matrix.zero_apply, E]
    split_ifs <;> decide
  have hkey : (E + 1) * (1 + E) = 1 := by
    have : (E + 1) * (1 + E) = 1 + (E + E + E * E) := by noncomm_ring
    rw [this, hEE, hE3, add_zero]
  have hc : ((2 : ZMod 3) ^ (r + 1)) ≠ 0 := pow_ne_zero _ (by decide)
  have hprod : dotIndicator r * (H * (1 + E)) = (2 : ZMod 3) ^ (r + 1) • 1 := by
    rw [hM, Matrix.smul_mul, ← Matrix.mul_assoc, Matrix.add_mul, hJH, hHH, ← smul_add,
      Matrix.smul_mul, hkey, smul_smul, pow_succ, mul_comm]
  apply Matrix.isUnit_det_of_right_inverse (B := ((2 : ZMod 3) ^ (r + 1))⁻¹ • (H * (1 + E)))
  rw [Matrix.mul_smul, hprod, smul_smul, inv_mul_cancel₀ hc, one_smul]
