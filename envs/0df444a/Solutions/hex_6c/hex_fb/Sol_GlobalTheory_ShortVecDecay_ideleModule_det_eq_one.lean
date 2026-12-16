-- Prove2me | solution 1 for GlobalTheory.ShortVecDecay.ideleModule_det_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:16:58.440188+00:00
-- url     : https://prove2.me/submissions/4fdb45a2-f788-4c85-bb48-40702a7373b7

import Mathlib
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_d8.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelSetDiagNormOne
import Definitions.hex_45.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspRapidDecaySiegelGLOfFinite
import Definitions.hex_83.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormsFiniteGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_4d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLieSmoothingMemSmoothAdelicFunctions
import Definitions.hex_d5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeRealLieSmoothingEqDensity
import Definitions.hex_19.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemL2OfSmoothVector
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysOfMemSmoothSpan
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_cf.hex_8b.Thm_GroundTheory_Automorphic_Reduction_coe_finset_prod_pos
import Theorems.hex_d6.hex_e3.Thm_GroundTheory_Automorphic_Reduction_mem_adelicBorel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC GroundTheory.Global GroundTheory.Global.IdeleGroup
  GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open scoped Pointwise
open GlobalTheory GlobalTheory.ShortVecDecay
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
omit [IsTotallyComplex E]
namespace GlobalTheory.ShortVecDecay
theorem _root_.solution {b : GA E a} (hb : b ∈ adelicBorel (K := E) (n := a))
    (h : ∀ i, ∃ u : IdeleGroup E, b.val i i = u ∧ (ideleModule E u : ℝ) = 1) :
    (ideleModule E (GeneralLinearGroup.det b) : ℝ) = 1 := by
  choose u hu hu1 using h
  have e : GeneralLinearGroup.det b = ∏ i, u i := by
    refine Units.ext ?_
    rw [GeneralLinearGroup.val_det_apply, det_of_isUpperTriangular (mem_adelicBorel.1 hb), Units.coe_prod]
    exact Finset.prod_congr rfl fun i _ => hu i
  rw [e, map_prod, coe_finset_prod_pos]
  exact Finset.prod_eq_one fun i _ => hu1 i
end GlobalTheory.ShortVecDecay
