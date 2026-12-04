-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitHomeo.splitDeg_splitCentre_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:29:56.078566+00:00
-- url     : https://prove2.me/submissions/2f5bd0e2-6e39-49f0-b05d-a6f5399eabd6

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspDiscreteDecompositionOfTraceClass
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_a3.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicGLNormOneSplit
import Theorems.hex_84.hex_91.Thm_GlobalTheory_CompanionTheory_SplitHomeo_ideleModule_det_splitCentre
import Theorems.hex_2e.hex_03.Thm_GlobalTheory_CompanionTheory_SplitHomeo_coeff_ne_zero
import Theorems.hex_d9.hex_7d.Thm_GroundTheory_Automorphic_Reduction_mem_normOneGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitHomeo
open GroundTheory.Automorphic GroundTheory.Global
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CompanionTheory.SplitHomeo
theorem _root_.solution (ha : 0 < a) (x : Reduction.normOneGL E a) (t : ℝ) :
    splitDeg E a (splitCentre E a t * (x : GA E a)) = t := by
  have hc := coeff_ne_zero (E := E) ha
  have hx : (IdeleGroup.ideleModule E (AdelicGLn.det E a (x : GA E a)) : ℝ) = 1 :=
    Reduction.mem_normOneGL.1 x.2
  rw [splitDeg, map_mul, map_mul, Positive.val_mul, ideleModule_det_splitCentre, hx, mul_one,
    Real.log_exp, mul_div_cancel_left₀ _ hc]
end GlobalTheory.CompanionTheory.SplitHomeo
