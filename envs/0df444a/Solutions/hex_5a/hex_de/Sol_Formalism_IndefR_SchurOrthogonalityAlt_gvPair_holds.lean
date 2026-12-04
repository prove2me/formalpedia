-- Prove2me | solution 1 for Formalism.IndefR.SchurOrthogonalityAlt.gvPair_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:46:26.589362+00:00
-- url     : https://prove2.me/submissions/5c9be15d-6422-464f-b061-7ffb5a5076d0

import Definitions.hex_38.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_DKerHasCompactSupport
import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
import Theorems.hex_97.hex_5a.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gvPair_of_orbitDerivCont
import Theorems.hex_aa.hex_14.Thm_Formalism_IndefR_SchurOrthogonalityAlt_orbitDerivCont_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology Set Metric
open scoped ContDiff TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar Matrix.normedAddCommGroup Matrix.normedSpace
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
namespace Formalism.IndefR.SchurOrthogonalityAlt
theorem _root_.solution : GvPair := gvPair_of_orbitDerivCont orbitDerivCont_holds
end Formalism.IndefR.SchurOrthogonalityAlt
