-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLAM.projL_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:13:12.795765+00:00
-- url     : https://prove2.me/submissions/5aafaaa5-1664-46c7-b88f-6c39c12083b8

import Definitions.hex_64.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTKLineCut
import Definitions.hex_ea.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProductIntervalFrames
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_db.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieBracketMultiplication
import Definitions.hex_32.hex_b1.Def_Lemmata_GeneralBFactSecondAltForm_Imports
import Definitions.hex_77.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLAtMost
import Theorems.hex_13.hex_5f.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KLAM_prod_act
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLAM
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLAM
theorem _root_.solution {W ι : Type*} [AddCommGroup W] [Module ℂ W] (C : ℂ → W →ₗ[ℂ] W) (x : ι → ℂ → ℂ) (Y : ι → ℂ)
    (l : List ι) (μ : ℂ → ℂ) {w : W} (hw : ∀ Y', C Y' w = μ Y' • w) :
    projL C x Y l w = (l.map fun τ => μ (Y τ) - x τ (Y τ)).prod • w := by
  unfold projL
  refine prod_act _ _ (fun τ => ?_) l
  rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, hw, sub_smul]
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLAM
