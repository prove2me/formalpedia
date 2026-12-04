-- Prove2me | solution 1 for ClassNumberFormula.BinaryQuadForm.ofIdealBasis_smul_principal_neg
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-03T18:42:09.736891+00:00
-- url     : https://prove2.me/submissions/62561a3d-3683-4488-a120-c6b0a81c94a3

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula.AuxQ

open Polynomial

variable (m : ℤ) [hm : Fact (Irreducible (X ^ 2 - C (m : ℚ)))]

abbrev KK := AdjoinRoot (X ^ 2 - C (m : ℚ))

theorem rootsq : (AdjoinRoot.root (X ^ 2 - C (m : ℚ))) ^ 2 = algebraMap ℚ (KK m) (m : ℚ) := by
  have h := AdjoinRoot.mk_self (f := X ^ 2 - C (m : ℚ))
  simp only [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  rw [sub_eq_zero.mp h]
  rfl

theorem finrankK : Module.finrank ℚ (KK m) = 2 := by
  rw [(AdjoinRoot.powerBasis (Irreducible.ne_zero hm.out)).finrank, AdjoinRoot.powerBasis_dim,
    natDegree_X_pow_sub_C]

theorem root_not_rat (q : ℚ) : AdjoinRoot.root (X ^ 2 - C (m : ℚ)) ≠ algebraMap ℚ (KK m) q := by
  intro h
  have h2 := rootsq m
  rw [h, ← map_pow] at h2
  have hq : q ^ 2 = (m : ℚ) := by
    apply (algebraMap ℚ (KK m)).injective
    rw [h2]
  have hirr := hm.out
  have hdeg : (X ^ 2 - C (m : ℚ)).natDegree = 2 := by
    rw [natDegree_sub_C]; simp
  have := Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (p := X ^ 2 - C (m : ℚ))
    (by rw [hdeg] <;> norm_num) (by rw [hdeg] <;> norm_num)
  rw [this] at hirr
  have hroot : q ∈ (X ^ 2 - C (m : ℚ)).roots := by
    rw [mem_roots (Irreducible.ne_zero hm.out)]
    simp [hq]
  rw [hirr] at hroot
  simp at hroot

theorem li : LinearIndependent ℚ ![(1 : KK m), AdjoinRoot.root (X ^ 2 - C (m : ℚ))] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  by_cases ht : t = 0
  · subst ht
    simp at hst
    exact ⟨hst, rfl⟩
  · exfalso
    apply root_not_rat m (-(s / t))
    rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hst
    have htK : algebraMap ℚ (KK m) t ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap ℚ (KK m)).injective]; exact ht
    calc AdjoinRoot.root (X ^ 2 - C (m : ℚ))
        = (algebraMap ℚ (KK m) t)⁻¹ * (algebraMap ℚ (KK m) t * AdjoinRoot.root (X ^ 2 - C (m : ℚ))) := by
          rw [← mul_assoc, inv_mul_cancel₀ htK, one_mul]
      _ = (algebraMap ℚ (KK m) t)⁻¹ * (- algebraMap ℚ (KK m) s) :=
          congrArg (fun z => (algebraMap ℚ (KK m) t)⁻¹ * z) (eq_neg_of_add_eq_zero_right hst)
      _ = algebraMap ℚ (KK m) (-(s / t)) := by rw [map_neg, map_div₀]; ring

noncomputable def BB : Module.Basis (Fin 2) ℚ (KK m) :=
  basisOfLinearIndependentOfCardEqFinrank (li m) (by simp [finrankK])

theorem BB_apply (i : Fin 2) : BB m i = ![(1 : KK m), AdjoinRoot.root (X ^ 2 - C (m : ℚ))] i := by
  simp [BB]

theorem BB_repr (a c : ℚ) (i : Fin 2) :
    (BB m).repr (a • BB m 0 + c • BB m 1) i = ![a, c] i := by
  fin_cases i <;> simp [Finsupp.single_apply]

theorem hx_form (p q : ℚ) : algebraMap ℚ (KK m) p + algebraMap ℚ (KK m) q * AdjoinRoot.root (X ^ 2 - C (m : ℚ))
    = p • BB m 0 + q • BB m 1 := by
  have h0 : BB m 0 = 1 := by rw [BB_apply]; rfl
  have h1 : BB m 1 = AdjoinRoot.root (X ^ 2 - C (m : ℚ)) := by rw [BB_apply]; rfl
  rw [h0, h1, Algebra.smul_def, Algebra.smul_def, mul_one]

theorem coords (z : KK m) : z = algebraMap ℚ (KK m) ((BB m).repr z 0)
    + algebraMap ℚ (KK m) ((BB m).repr z 1) * AdjoinRoot.root (X ^ 2 - C (m : ℚ)) := by
  rw [hx_form]
  conv_lhs => rw [← (BB m).sum_repr z]
  rw [Fin.sum_univ_two]

theorem normK (p q : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ (KK m) p + algebraMap ℚ (KK m) q * AdjoinRoot.root (X ^ 2 - C (m : ℚ)))
      = p ^ 2 - m * q ^ 2 := by
  set r := AdjoinRoot.root (X ^ 2 - C (m : ℚ)) with hr
  have h0 : BB m 0 = 1 := by rw [BB_apply]; rfl
  have h1 : BB m 1 = r := by rw [BB_apply]; rfl
  have hxr : (algebraMap ℚ (KK m) p + algebraMap ℚ (KK m) q * r) * BB m 1 = (m * q) • BB m 0 + p • BB m 1 := by
    rw [h0, h1, Algebra.smul_def, Algebra.smul_def, mul_one, map_mul]
    have := rootsq m; rw [← hr] at this
    rw [show (algebraMap ℚ (KK m) p + algebraMap ℚ (KK m) q * r) * r
      = algebraMap ℚ (KK m) p * r + algebraMap ℚ (KK m) q * r ^ 2 by ring, this]
    ring
  have hx0 : (algebraMap ℚ (KK m) p + algebraMap ℚ (KK m) q * r) * BB m 0 = p • BB m 0 + q • BB m 1 := by
    rw [h0, mul_one, hx_form, h0]
  rw [Algebra.norm_eq_matrix_det (BB m), Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, hx0, hxr, BB_repr]
  simp; ring

theorem norm_pos (hneg : m < 0) (z : KK m) (hz : z ≠ 0) : 0 < Algebra.norm ℚ z := by
  rw [coords m z, normK]
  set p := (BB m).repr z 0
  set q := (BB m).repr z 1
  have hmq : (m : ℚ) < 0 := by exact_mod_cast hneg
  by_cases hq : q = 0
  · have hp : p ≠ 0 := by
      intro hp; apply hz; rw [coords m z]; simp [p, q] at hp hq ⊢; simp [hp, hq]
    rw [hq]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]; positivity
  · have : 0 < q ^ 2 := by positivity
    nlinarith [sq_nonneg p]

end ClassNumberFormula.AuxQ

open ClassNumberFormula ClassNumberFormula.AuxQ in
theorem solution (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (hm : quadDisc m < 0)
    {I : Ideal (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))} (hI : I ≠ 0) (e : Module.Basis (Fin 2) ℤ I)
    (x : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) (hx : x ≠ 0)
    (e' : Module.Basis (Fin 2) ℤ (Ideal.span {x} * I : Ideal (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))))
    (he' : ∀ i, (e' i : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) = x * (e i : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))) :
    BinaryQuadForm.ofIdealBasis m e' = BinaryQuadForm.ofIdealBasis m e := by
  have hm0 : m < 0 := by
    unfold quadDisc at hm; split_ifs at hm <;> omega
  have hNpos : 0 < Algebra.norm ℤ x := by
    have hxK : ((x : 𝓞 (KK m)) : KK m) ≠ 0 := by
      rwa [ne_eq, RingOfIntegers.coe_eq_zero_iff]
    have := norm_pos m hm0 _ hxK
    rw [← Algebra.coe_norm_int] at this
    exact_mod_cast this
  have habs : (((Ideal.span {x} * I).absNorm : ℕ) : ℤ) = Algebra.norm ℤ x * ((I.absNorm : ℕ) : ℤ) := by
    rw [map_mul, Ideal.absNorm_span_singleton, Nat.cast_mul, Int.natCast_natAbs, abs_of_pos hNpos]
  ext
  · simp only [BinaryQuadForm.ofIdealBasis, he', habs]
    rw [map_mul, Int.mul_ediv_mul_of_pos _ _ hNpos]
  · simp only [BinaryQuadForm.ofIdealBasis, he', habs]
    rw [← mul_add, map_mul, map_mul, map_mul, ← mul_sub, ← mul_sub, Int.mul_ediv_mul_of_pos _ _ hNpos]
  · simp only [BinaryQuadForm.ofIdealBasis, he', habs]
    rw [map_mul, Int.mul_ediv_mul_of_pos _ _ hNpos]
