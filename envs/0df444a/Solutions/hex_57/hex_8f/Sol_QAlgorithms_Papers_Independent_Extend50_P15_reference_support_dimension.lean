-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P15.reference_support_dimension
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:30:29.147223+00:00
-- url     : https://prove2.me/submissions/d3a0aedb-1ac8-408e-ae62-cfb54c8baa04

import Definitions.hex_c7.hex_79.Def_QAlgorithms_Papers_Independent_Extend50_P15

noncomputable section

open MeasureTheory

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

open QAlgorithms.Papers.Independent.Extend50.P15

open QAlgorithms.Papers.Independent.Information100.P75 (Register)

namespace RefSupportAux

lemma choose_le_pow (r k : ℕ) : (r + k).choose k ≤ (r + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.add_one_mul_choose_eq (r + k) k
    have h2 : (r + k + 1) ≤ (r + 1) * (k + 1) := by nlinarith
    have : (r + (k + 1)).choose (k + 1) * (k + 1) ≤ (r + 1) ^ (k + 1) * (k + 1) := by
      rw [show r + (k + 1) = r + k + 1 by ring, ← h, pow_succ]
      calc (r + k + 1) * (r + k).choose k ≤ ((r + 1) * (k + 1)) * (r + 1) ^ k :=
            Nat.mul_le_mul h2 ih
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right this (by omega)

variable {d r : ℕ}

/-- The multiset of matrix positions `(x j, z j)`. -/
def key (x z : Fin r → Fin d) : Sym (Fin d × Fin d) r :=
  ⟨Multiset.map (fun j => (x j, z j)) (Finset.univ : Finset (Fin r)).val, by simp⟩

/-- Degree-`r` monomials in the matrix entries. -/
def mono (U : Matrix (Fin d) (Fin d) ℂ) : Sym (Fin d × Fin d) r → ℂ :=
  fun S => (S.1.map fun p => U p.1 p.2).prod

lemma prod_eq_mono (U : Matrix (Fin d) (Fin d) ℂ) (x z : Fin r → Fin d) :
    ∏ j, U (x j) (z j) = mono U (key x z) := by
  simp [mono, key, Finset.prod_eq_multiset_prod, Multiset.map_map, Function.comp_def]

/-- The linear map from monomial coefficients to vectors. -/
def L (psi : EuclideanSpace ℂ ((Fin r → Fin d) × (Fin r → Fin d))) :
    (Sym (Fin d × Fin d) r → ℂ) →ₗ[ℂ]
      EuclideanSpace ℂ ((Fin r → Fin d) × (Fin r → Fin d)) where
  toFun c := WithLp.toLp 2 (fun p => ∑ z, c (key p.1 z) * psi (z, p.2))
  map_add' c c' := by
    ext p; simp [add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    ext p; simp [Finset.mul_sum, mul_assoc]

end RefSupportAux

open RefSupportAux in
theorem solution (d r : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r)
    (psi : EuclideanSpace ℂ ((Register (fun _ : Fin r => d)) × (Register (fun _ : Fin r => d)))) (hpsi : ‖psi‖ = 1) :
    Module.finrank ℂ (referenceOrbitSpan psi) ≤ (r + 1) ^ (d ^ 2 - 1) := by
  have hsub : referenceOrbitSpan psi ≤ LinearMap.range (L (d := d) (r := r) psi) := by
    unfold referenceOrbitSpan
    rw [Submodule.span_le]
    rintro v ⟨U, rfl⟩
    refine ⟨mono (U : Matrix (Fin d) (Fin d) ℂ), ?_⟩
    ext ⟨x, y⟩
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, QAlgorithms.act, Matrix.mulVec, dotProduct,
      Matrix.kronecker, Matrix.kroneckerMap_apply, QAlgorithms.piKron, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    simp [prod_eq_mono]
  calc Module.finrank ℂ (referenceOrbitSpan psi)
      ≤ Module.finrank ℂ (LinearMap.range (L (d := d) (r := r) psi)) := Submodule.finrank_mono hsub
    _ ≤ Module.finrank ℂ (Sym (Fin d × Fin d) r → ℂ) := LinearMap.finrank_range_le _
    _ = (d * d + r - 1).choose r := by
        rw [Module.finrank_fintype_fun_eq_card, Sym.card_sym_eq_choose]; simp
    _ = (r + (d ^ 2 - 1)).choose (d ^ 2 - 1) := by
        have h1 : d * d + r - 1 = r + (d ^ 2 - 1) := by
          have : 4 ≤ d * d := by nlinarith
          rw [sq]; omega
        rw [h1, Nat.choose_symm_add]
    _ ≤ (r + 1) ^ (d ^ 2 - 1) := choose_le_pow r _
