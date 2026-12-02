-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.GermRealisation.germLocOfFibres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:14:56.088152+00:00
-- url     : https://prove2.me/submissions/58c06935-8b4c-45cc-b408-2ddf6636b47a

import Definitions.hex_5c.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermLocalOfRealised
import Definitions.hex_37.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermLocalOfFibres
import Theorems.hex_92.hex_7e.Thm_Formalism_FourierDecayAlt_P_GermRealisation_germLoc_of_fibres

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GermRealisation
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.PBK Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.GermRealisation
theorem _root_.solution : GermLocOfFibres := by
  intro E _ _ _ Wp Wq _ _ _ _ S hg1 hg2 hI hF hC v
  exact germLoc_of_fibres (hI v) hg1 hg2 (hF v) (hC v)
end Formalism.FourierDecayAlt.P.GermRealisation
