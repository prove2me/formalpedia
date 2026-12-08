-- Prove2me | solution 1 for PPSLattice.round2_uniform_bias
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T22:34:10.454078+00:00
-- url     : https://prove2.me/submissions/b963752a-d1bb-4f94-a7b9-5040a31b95aa

import Definitions.hex_07.hex_2f.Def_PPSLattice_round2

open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PPSLattice

private theorem round2_nat_iff (q x : ℕ) (hq : 0 < q) (hx : x < q) :
    (4*x + q) / (2*q) % 2 = 1 ↔ q ≤ 4*x ∧ 4*x < 3*q := by
  have hpos : 0 < 2*q := by omega
  have hquot3 : (4*x + q) / (2*q) < 3 := by
    apply (Nat.div_lt_iff_lt_mul hpos).2
    omega
  have hlow : 1 ≤ (4*x + q) / (2*q) ↔ q ≤ 4*x := by
    rw [Nat.le_div_iff_mul_le hpos]
    omega
  have hhigh : (4*x + q) / (2*q) < 2 ↔ 4*x < 3*q := by
    rw [Nat.div_lt_iff_lt_mul hpos]
    omega
  have hbit (v : ℕ) (hv : v < 3) : v % 2 = 1 ↔ 1 ≤ v ∧ v < 2 := by omega
  rw [hbit _ hquot3, hlow, hhigh]

private def roundedIndices (q : ℕ) : Finset (Fin q) :=
  Finset.univ.filter fun x => (4*x.val + q) / (2*q) % 2 = 1

private theorem roundedIndices_card (q : ℕ) (hq : 0 < q) :
    (roundedIndices q).card = (3*q+3)/4 - (q+3)/4 := by
  let e : Fin q ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hset : (roundedIndices q).map e = Finset.Ico ((q+3)/4) ((3*q+3)/4) := by
    ext x
    rw [Finset.mem_map, Finset.mem_Ico]
    constructor
    · rintro ⟨i,hi,rfl⟩
      simp only [roundedIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have h := (round2_nat_iff q i.val hq i.isLt).mp hi
      change (q+3)/4 ≤ i.val ∧ i.val < (3*q+3)/4
      omega
    · rintro ⟨h0,h1⟩
      have hx : x < q := by omega
      refine ⟨⟨x,hx⟩,?_,rfl⟩
      simp only [roundedIndices, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (round2_nat_iff q x hq hx).2 (by omega)
  rw [← Finset.card_map e, hset, Nat.card_Ico]

private theorem roundedIndices_balance (q : ℕ) (hq : 0 < q) :
    |(2 : ℤ) * (roundedIndices q).card - q| ≤ 1 := by
  rw [roundedIndices_card q hq, abs_le]
  omega

private theorem round_fin_point (q : ℕ) (hq : 0 < q) [NeZero q] :
    (((PMF.uniformOfFintype (Fin q)).map fun x =>
      round2 (q := q) (x.val : ZMod q)) true).toReal =
      ((roundedIndices q).card : ℝ) / q := by
  let : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  rw [PMF.map_apply, tsum_fintype]
  have hf (x : Fin q) : round2 (q := q) (x.val : ZMod q) =
      decide ((4*x.val + q) / (2*q) % 2 = 1) := by
    simp [round2, ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt]
  simp only [hf, PMF.uniformOfFintype_apply, Fintype.card_fin, eq_comm (a := true), decide_eq_true_eq]
  rw [← Finset.sum_filter]
  simp [roundedIndices, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    div_eq_mul_inv]

/-- Rounding a uniform field representative differs from a fair bit by at most
one half divided by the modulus in each Boolean acceptance probability. -/
theorem _root_.solution (q : ℕ) (hq : 0 < q) [NeZero q] [Nonempty (Fin q)] :
    |(((PMF.uniformOfFintype (Fin q)).map fun x =>
      round2 (q := q) (x.val : ZMod q)) true).toReal - 1/2| ≤ 1 / (2 * (q : ℝ)) := by
  rw [round_fin_point q hq]
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hbal : |(2 : ℝ) * (roundedIndices q).card - q| ≤ 1 := by
    exact_mod_cast roundedIndices_balance q hq
  have halg : ((roundedIndices q).card : ℝ) / q - 1/2 =
      (2 * (roundedIndices q).card - (q : ℝ)) / (2 * q) := by
    field_simp
  rw [halg, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2*q)]
  exact div_le_div_of_nonneg_right hbal (by positivity)



end PPSLattice

#print axioms solution
