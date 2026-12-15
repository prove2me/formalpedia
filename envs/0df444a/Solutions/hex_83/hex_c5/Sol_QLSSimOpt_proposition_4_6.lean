-- Prove2me | solution 1 for QLSSimOpt.proposition_4_6
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T12:50:42.194604+00:00
-- url     : https://prove2.me/submissions/ae706b01-9982-4445-a082-3637d44822be

import Mathlib
import Definitions.hex_b7.hex_6f.Def_QLSSimOpt_Transducer

open QAlgorithms Matrix QLSSimOpt
open scoped ComplexConjugate ComplexOrder

namespace QLSSimOpt46

variable {γ : Type*} [Fintype γ] [DecidableEq γ]

lemma act_mul' (M N : Matrix γ γ ℂ) (v : EuclideanSpace ℂ γ) :
    act (M * N) v = act M (act N v) := by
  simp [act, Matrix.mulVec_mulVec]

lemma act_sub' (M N : Matrix γ γ ℂ) (v : EuclideanSpace ℂ γ) :
    act (M - N) v = act M v - act N v := by
  ext i; simp [act, Matrix.sub_mulVec]

lemma act_smul' (c : ℂ) (M : Matrix γ γ ℂ) (v : EuclideanSpace ℂ γ) :
    act (c • M) v = c • act M v := by
  ext i; simp [act, Matrix.smul_mulVec]

lemma act_smul_vec (c : ℂ) (M : Matrix γ γ ℂ) (v : EuclideanSpace ℂ γ) :
    act M (c • v) = c • act M v := by
  ext i; simp [act, Matrix.mulVec_smul]

lemma act_one' (v : EuclideanSpace ℂ γ) : act (1 : Matrix γ γ ℂ) v = v := by
  simp [act]

lemma privOracle_act (U : Matrix γ γ ℂ) (x y : EuclideanSpace ℂ γ) :
    act (privOracle U) (embed2 x y) = embed2 x (act U y) := by
  ext ⟨a, i⟩
  fin_cases a <;>
    simp [act, privOracle, embed2, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.one_apply]

lemma fracB_act (r : ℝ) (x y : EuclideanSpace ℂ γ) :
    act (fracB r) (embed2 x y) =
      embed2 ((-(r : ℂ)) • x + ((Real.sqrt (1 - r ^ 2) : ℝ) : ℂ) • y)
        (((Real.sqrt (1 - r ^ 2) : ℝ) : ℂ) • x + (r : ℂ) • y) := by
  ext ⟨a, i⟩
  fin_cases a <;>
    simp [act, fracB, embed2, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two]

end QLSSimOpt46

open QLSSimOpt46


theorem solution {γ : Type*} [Fintype γ] [DecidableEq γ] (U : Matrix γ γ ℂ) (r : ℝ)
    (hU : U ∈ Matrix.unitaryGroup γ ℂ) (hr1 : -1 < r) (hr2 : r < 1) :
    IsUnit (1 - (r : ℂ) • U) ∧
    (U - (r : ℂ) • 1) * (1 - (r : ℂ) • U)⁻¹ ∈ Matrix.unitaryGroup γ ℂ ∧
    fracB (γ := γ) r ∈ Matrix.unitaryGroup (Fin 2 × γ) ℂ ∧
    ∀ ξ : EuclideanSpace ℂ γ,
      act (fracB r * privOracle U) (embed2 ξ (prepQ r U ξ)) =
        embed2 (prepPsi r U ξ) (prepQ r U ξ) := by
  have hUU : star U * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  set A : Matrix γ γ ℂ := 1 - (r : ℂ) • U with hA
  have hAinj : Function.Injective A.mulVec := by
    intro v w h
    set x := v - w with hx
    have h0 : A *ᵥ x = 0 := by rw [hx, Matrix.mulVec_sub, h, sub_self]
    have hxU : x = (r : ℂ) • (U *ᵥ x) := by
      rw [hA, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at h0
      exact sub_eq_zero.mp h0
    have hnorm : star (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = star x ⬝ᵥ x := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        ← Matrix.star_eq_conjTranspose, hUU, Matrix.one_mulVec]
    have hsq : star x ⬝ᵥ x = ((r : ℂ) ^ 2) * (star x ⬝ᵥ x) := by
      conv_lhs => rw [hxU]
      rw [star_smul, smul_dotProduct, dotProduct_smul, hnorm]
      simp only [Complex.star_def, Complex.conj_ofReal, smul_eq_mul]; ring
    have hr : (1 : ℂ) - (r : ℂ) ^ 2 ≠ 0 := by
      have : (1 : ℝ) - r ^ 2 ≠ 0 := by nlinarith
      exact_mod_cast this
    have hz : star x ⬝ᵥ x = 0 := by
      have : (1 - (r : ℂ) ^ 2) * (star x ⬝ᵥ x) = 0 := by linear_combination hsq
      exact (mul_eq_zero.mp this).resolve_left hr
    exact sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp hz)
  have hAunit : IsUnit A := Matrix.mulVec_injective_iff_isUnit.mp hAinj
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hAunit)
  refine ⟨hAunit, ?_, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    have key : star (U - (r : ℂ) • 1) * (U - (r : ℂ) • 1) = star A * A := by
      simp only [hA, star_sub, star_smul, star_one, Complex.star_def, Complex.conj_ofReal, sub_mul,
        mul_sub, smul_mul_assoc, mul_smul_comm, hUU, one_mul, mul_one]
      module
    calc star ((U - (r : ℂ) • 1) * A⁻¹) * ((U - (r : ℂ) • 1) * A⁻¹)
        = star A⁻¹ * (star (U - (r : ℂ) • 1) * (U - (r : ℂ) • 1)) * A⁻¹ := by
          simp only [star_mul]; noncomm_ring
      _ = star (A * A⁻¹) * (A * A⁻¹) := by rw [key, star_mul]; noncomm_ring
      _ = 1 := by rw [hAA, star_one, one_mul]
  · set sr : ℝ := Real.sqrt (1 - r ^ 2) with hsr
    have hs2 : sr ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by nlinarith)
    set M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b =>
      ((![![-r, sr], ![sr, r]] a b : ℝ) : ℂ) with hM
    have hB : fracB (γ := γ) r = Matrix.kronecker M 1 := by
      ext ⟨a, i⟩ ⟨b, j⟩
      simp [fracB, hM, Matrix.kronecker, Matrix.one_apply, hsr]
    have hMM : star M * M = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [hM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;>
        [skip; ring; ring; skip] <;>
        (norm_cast; nlinarith [hs2])
    rw [Matrix.mem_unitaryGroup_iff', hB, Matrix.star_eq_conjTranspose]
    change (Matrix.kroneckerMap (· * ·) M 1)ᴴ * Matrix.kroneckerMap (· * ·) M 1 = 1
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.star_eq_conjTranspose,
      hMM, Matrix.conjTranspose_one, mul_one, Matrix.one_kronecker_one]
  · intro ξ
    have hs : ((Real.sqrt (1 - r ^ 2) : ℝ) : ℂ) * ((Real.sqrt (1 - r ^ 2) : ℝ) : ℂ) =
        1 - (r : ℂ) ^ 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by nlinarith)]; push_cast; ring
    set v := act A⁻¹ ξ with hv
    have hξ : ξ = v - (r : ℂ) • act U v := by
      have h1 : act A v = ξ := by rw [hv, ← act_mul', hAA, act_one']
      rw [← h1, hA, act_sub', act_one', act_smul']
    simp only [prepQ, prepPsi, act_mul', act_smul_vec, privOracle_act, fracB_act, act_sub',
      act_smul', act_one', smul_smul, hs]
    rw [show act (1 - (r : ℂ) • U)⁻¹ ξ = v from rfl, hξ]
    congr 1 <;> module
