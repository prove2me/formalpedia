-- Prove2me | solution 1 for Formalism.L2.JoinChr.locU_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:25:47.981053+00:00
-- url     : https://prove2.me/submissions/ba4bd7f5-df89-4460-88ba-75c388893763

import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_51.hex_8f.Def_Formalism_LocalToGlobal_JointCharacters_LocEMulLocE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.JoinChr
open Formalism.L2.Theta
variable (D : D7)
variable {D}
namespace Formalism.L2.JoinChr
theorem _root_.solution {e : AE D} (he : e * e = e) (k : D.host.Eˣ) : ((locU he k : (AE D)ˣ) : AE D) = locE D e k := rfl
end Formalism.L2.JoinChr
