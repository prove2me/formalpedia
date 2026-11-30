-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.S3dx4.quadConv_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:15:56.771846+00:00
-- url     : https://prove2.me/submissions/d2eee730-cc09-4451-a7d5-8add556a4c0f

import Definitions.hex_a0.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeSS
import Definitions.hex_5d.hex_c5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularityBundleFromHypotheses
import Theorems.hex_a4.hex_a7.Thm_Formalism_FourierDecayAlt_P_S3dx4_quadA_of
import Theorems.hex_41.hex_c3.Thm_Formalism_FourierDecayAlt_P_S3dx4_quadB_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3dx4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
namespace Formalism.FourierDecayAlt.P.S3dx4
theorem _root_.solution (hSch : SchurH) (hNIs : NormIdSm) (hNI : NormInv) (hGS : GrowthS) (hGG : GrowthG)
    (hDD : DecDD) (hBC : BeConv) : More.QuadConv := by
  intro hIn k r Wp Wq _ _ _ _ _ _ _ _ D ε lam h H _ _ _ σ w0 u u' νq νq' hS1 hS2 l l' hbe hbe'
  exact ⟨fun γ hγ => quadA_of hSch hNIs hNI hGG hDD hBC hIn D hS1 hS2 hbe hbe' hγ,
    quadB_of hNI hGS hGG hDD hIn D hS1 hbe⟩
end Formalism.FourierDecayAlt.P.S3dx4
