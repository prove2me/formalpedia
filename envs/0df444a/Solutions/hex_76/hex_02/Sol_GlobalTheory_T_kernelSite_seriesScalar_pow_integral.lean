-- Prove2me | solution 1 for GlobalTheory.T.kernelSite_seriesScalar_pow_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T03:24:05.44811+00:00
-- url     : https://prove2.me/submissions/68222015-9cbb-4f85-9e0f-f32117baae95

import Mathlib
import Definitions.hex_aa.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteSeriesScalarPowIntegral
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_f0.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteSeriesScalarPowIntegralStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_59.hex_7a.Thm_Formalism_L2_Th1_B_E2_cX
import Theorems.hex_e9.hex_7d.Thm_GlobalTheory_TwV_scal_at_site


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.KerInert GlobalTheory.TwV
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : AllSites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S => J.Dict std → S.Scal) := by
  first | exact @GlobalTheory.TwV.scal_at_site | exact GlobalTheory.TwV.scal_at_site | (intros; apply GlobalTheory.TwV.scal_at_site <;> assumption)
end _root_.GlobalTheory.T
