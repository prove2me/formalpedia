-- Prove2me | solution 1 for GlobalTheory.HolDict.BaseFrame.conj_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:18:52.51016+00:00
-- url     : https://prove2.me/submissions/26a05951-31b8-4823-aaf8-ac6b03e5bdd3

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_af.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormal
import Definitions.hex_6e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDomainFramesEqGramFramesUnitary
import Definitions.hex_65.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RationalPointsAdelicUnitaryEqUnitary
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_53.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneAddSmulMemUnitary
import Definitions.hex_43.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFrameOfRealizationModels
import Theorems.hex_8e.hex_29.Thm_GlobalTheory_HolDict_BaseFrame_conj_eq_of_path
import Theorems.hex_25.hex_66.Thm_GlobalTheory_HolDict_BaseFrame_polar
import Theorems.hex_b2.hex_59.Thm_GlobalTheory_HolDict_BaseFrame_refl_mem
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.BaseFrame
open ReciprocityTheory.ChartRestriction.G.FD
variable {n : ℕ} {Hm P a : Mt n} {S : Set ℂ}
theorem solution (hH : Hm.IsHermitian) (hd : Hm.det ≠ 0) (hP : P.det ≠ 0) (ha : a.det ≠ 0) (hS : S.Countable)
    (h : ∀ u ∈ Formalism.QuantumDeterminants.UH Hm, ∃ δ : Mt n, (∀ i j, δ i j ∈ S) ∧ δ * (P * (a⁻¹ * u * a)) = P * u) (m : Mt n) :
    a⁻¹ * m * a = m := by
  let L : Mt n →ₗ[ℂ] Mt n :=
    { toFun := fun W => a⁻¹ * (W * Hm) * a - W * Hm
      map_add' := fun W W' => by simp only [Matrix.add_mul, Matrix.mul_add]; abel
      map_smul' := fun c W => by simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub, RingHom.id_apply] }
  have h1 : ∀ v : Fin n → ℂ, L (vecMulVec v (star v)) = 0 := fun v => by
    obtain ⟨q, hq⟩ : ∃ q : ℝ, star v ⬝ᵥ Hm *ᵥ v = q :=
      ⟨_, (Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2 (hH.im_star_dotProduct_mulVec_self v))).symm⟩
    have hden : ∀ s : ℝ, (1 - Complex.I * s * q : ℂ) ≠ 0 := fun s h0 => by
      have := congrArg Complex.re h0
      simp at this
    have hden' : ∀ s : ℝ, (1 + Complex.I * s * q : ℂ) ≠ 0 := fun s h0 => by
      have := congrArg Complex.re h0
      simp at this
    let z : ℝ → ℂ := fun s => 2 * Complex.I * s / (1 - Complex.I * s * q)
    have hz : Continuous z := Continuous.div (by fun_prop) (by fun_prop) hden
    have := conj_eq_of_path hd hP ha hS h (fun s => 1 + z s • (vecMulVec v (star v) * Hm))
      (continuous_const.add (hz.smul continuous_const)) (by simp [z]) fun s => refl_mem hH v _ (by
        have e : star (z s) = -(2 * Complex.I * s) / (1 + Complex.I * s * q) := by simp [z]
        rw [hq, e]
        have := hden s
        have := hden' s
        simp only [z]
        field_simp
        ring)
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.nonsing_inv_mul _ ha.isUnit, add_right_inj,
      Matrix.mul_smul, Matrix.smul_mul] at this
    have hz1 : z 1 ≠ 0 := div_ne_zero (by simp) (hden 1)
    exact sub_eq_zero.2 (smul_right_injective _ hz1 this)
  have h2 : ∀ x y : Fin n → ℂ, L (vecMulVec x (star y)) = 0 := fun x y => by
    rw [polar]
    simp only [map_smul, map_add, map_sub, h1, sub_zero, smul_zero, add_zero]
  have h3 : ∀ W, L W = 0 := fun W => by
    rw [Matrix.matrix_eq_sum_single W]
    simp only [map_sum]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have : Matrix.single i j (W i j) = vecMulVec (Pi.single i (W i j)) (star (Pi.single j (1 : ℂ))) := by
      ext k l
      by_cases h1 : i = k <;> by_cases h2 : j = l <;> simp [vecMulVec_apply, h1, h2, eq_comm]
    rw [this, h2]
  have h4 : a⁻¹ * (m * Hm⁻¹ * Hm) * a - m * Hm⁻¹ * Hm = 0 := h3 (m * Hm⁻¹)
  rwa [Matrix.nonsing_inv_mul_cancel_right _ _ hd.isUnit, sub_eq_zero] at h4
