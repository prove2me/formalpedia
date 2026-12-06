-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.levi_inv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T07:07:09.676016+00:00
-- url     : https://prove2.me/submissions/9905bb2c-1c62-40c8-9c1f-32c6e2bbd7b6

import Definitions.hex_58.hex_d2.Def_Development_WeilBound_ThetaLifts_LocalTheory_SplitInv
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_a1.hex_8e.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsPureML
import Definitions.hex_33.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LeviEx
import Definitions.hex_19.hex_62.Def_Development_WeilBound_ThetaLifts_LocalTheory_UatClosure
import Theorems.hex_f4.hex_01.Thm_PositivityTheory_ThKG_Loc_mat_inv_mul
import Theorems.hex_d6.hex_94.Thm_PositivityTheory_ThKG_Loc_mat_mul_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁}
theorem solution {t : (AE F E)ˣ} {h : UA σ W₁.J} {m : UA σ W.J} (a : IsLevi H' t h m) : IsLevi H' t⁻¹ h⁻¹ m⁻¹ := by
  refine ⟨?_, ?_, ?_⟩
  · have : mat m⁻¹ *ᵥ (mat m *ᵥ incV F H'.x) = incV F H'.x := by rw [Matrix.mulVec_mulVec, mat_inv_mul, Matrix.one_mulVec]
    rw [a.1, Matrix.mulVec_smul] at this
    conv_rhs => rw [← this]
    rw [smul_smul, Units.inv_mul, one_smul]
  · have : mat m⁻¹ *ᵥ (mat m *ᵥ incV F H'.y) = incV F H'.y := by rw [Matrix.mulVec_mulVec, mat_inv_mul, Matrix.one_mulVec]
    rw [a.2.1, Matrix.mulVec_smul] at this
    conv_rhs => rw [← this]
    rw [smul_smul, ← map_mul, inv_inv, Units.mul_inv, map_one, one_smul]
  · calc mat m⁻¹ * incM F H'.ι = mat m⁻¹ * (incM F H'.ι * mat h) * mat h⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mat_mul_inv, Matrix.mul_one]
      _ = _ := by rw [← a.2.2, ← Matrix.mul_assoc, mat_inv_mul, Matrix.one_mul]
