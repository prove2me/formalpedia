-- Prove2me | solution 1 for GlobalTheory.Mem.RealTranslate.oneP_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:45:22.770015+00:00
-- url     : https://prove2.me/submissions/96b5eac3-8ffa-4e12-aadb-84f9b59ade99

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_b4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandInvariantCommRightTranslation
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Theorems.hex_44.hex_69.Thm_GlobalTheory_Mem_RealTranslate_exp_conj_eq
import Theorems.hex_4f.hex_9e.Thm_GlobalTheory_Mem_RealTranslate_adAt_mem
import Theorems.hex_3d.hex_c2.Thm_GlobalTheory_Mem_AutSpace_infMat_mul_inv
import Theorems.hex_2a.hex_af.Thm_GlobalTheory_PointAtPlaceHom_atTau_spec
import Theorems.hex_a8.hex_ec.Thm_GlobalTheory_PointAtPlaceHom_infMat_mul
import Theorems.hex_50.hex_6d.Thm_GlobalTheory_SmoothAutCheck_exp_mem_UH
import Theorems.hex_64.hex_a9.Thm_GlobalTheory_SmoothForms_exp_mem_UH
import Theorems.hex_35.hex_ab.Thm_GlobalTheory_T_adelicUnitary_realPoints_structure_realPlaces


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RealTranslate
open GlobalTheory.Mem.AutSpace GlobalTheory.PointAtPlaceHom
variable {D : D7} {θ : InfF D} {V : HSp D}
variable {h : GA D V}
namespace GlobalTheory.Mem.RealTranslate
theorem _root_.solution (hθ : IsInfFam θ) (hh : IsRealPt θ h) {τ : D.what₂.Tau} {X : Matrix (Fin V.rank) (Fin V.rank) ℂ}
    (hX : X ∈ lieAt V τ) (t : ℝ) : oneP θ V τ X t * h = h * oneP θ V τ (adAt θ h τ X) t := by
  have R := (GlobalTheory.T.adelicUnitary_realPoints_structure_realPlaces D).2 θ hθ V
  have h1 := atTau_spec hθ V τ (GlobalTheory.SmoothAutCheck.exp_mem_UH (R.1 τ).2 hX t)
  have h2 := atTau_spec hθ V τ (GlobalTheory.SmoothAutCheck.exp_mem_UH (R.1 τ).2 (adAt_mem hh hX) t)
  refine R.2.2.1 _ (mul_mem h1.1 hh.1) _ (mul_mem hh.1 h2.1) fun τ' => ?_
  rw [infMat_mul, infMat_mul]
  unfold oneP
  by_cases c : τ' = τ
  · subst c
    rw [h1.2.1, h2.2.1]
    exact exp_conj_eq (infMat_mul_inv θ V τ' h) X t
  · rw [h1.2.2 τ' c, h2.2.2 τ' c, Matrix.one_mul, Matrix.mul_one]
end GlobalTheory.Mem.RealTranslate
