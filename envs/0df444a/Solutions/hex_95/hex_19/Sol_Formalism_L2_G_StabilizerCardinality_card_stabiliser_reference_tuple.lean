-- Prove2me | solution 1 for Formalism.L2.G.StabilizerCardinality.card_stabiliser_reference_tuple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:39:19.689231+00:00
-- url     : https://prove2.me/submissions/f7febd36-4e23-49e7-a995-0fa9fa2a1902

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Definitions.hex_e0.hex_26.Def_Formalism_LocalToGlobal_HermitianColumns_TiedQC
import Definitions.hex_db.hex_e3.Def_Formalism_LocalToGlobal_GroupLattices_StabilizerCount_StabiliserTrivialOfTiedChain
import Theorems.hex_85.hex_fc.Thm_Formalism_L2_G_StabilizerCardinality_card_stab0_mem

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
theorem _root_.solution (D : D7) (lev : LevelData D) (u : D.what₂.Word) :
    ∀ c : (D.chTw u D.what₂.mu0).cls 0, Nat.card ((D.chTw u D.what₂.mu0).stab 0 c) = 1 := by
  rw [D.memberColumns_twistedChain_base u]
  exact card_stab0_mem D lev u
end Formalism.L2.G.StabilizerCardinality
