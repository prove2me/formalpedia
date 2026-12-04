-- Prove2me | solution 1 for Formalism.L2.G.StabilizerCardinality.stabiliser_trivial_of_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:48:05.374478+00:00
-- url     : https://prove2.me/submissions/c08f3085-bd17-44cc-82ef-e0abe8ad7003

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Definitions.hex_e0.hex_26.Def_Formalism_LocalToGlobal_HermitianColumns_TiedQC
import Definitions.hex_db.hex_e3.Def_Formalism_LocalToGlobal_GroupLattices_StabilizerCount_StabiliserTrivialOfTiedChain
import Theorems.hex_e9.hex_df.Thm_Formalism_L2_G_StabilizerCardinality_stab0Used_of_tie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.StabilizerCardinality
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.G.StabilizerCardinality
theorem _root_.solution (D : D7) (lev : LevelData D) (hT : TwStab0Tie D) : Formalism.MainNotions.OrbitPlaces.Stab0 D :=
  stab0Used_of_tie D lev hT
end Formalism.L2.G.StabilizerCardinality
