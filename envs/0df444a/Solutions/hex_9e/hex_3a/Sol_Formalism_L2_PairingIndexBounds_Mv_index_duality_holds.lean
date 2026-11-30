-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Mv.index_duality_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:43:35.30878+00:00
-- url     : https://prove2.me/submissions/49a02946-d227-4b95-b640-0c580d6557cd

import Definitions.hex_6e.hex_5d.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_GenModelXiOf
import Definitions.hex_6a.hex_f6.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_FourierTransformIdentityHolds
import Definitions.hex_e1.hex_8c.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_RelIndexLeOfPairing
import Theorems.hex_a0.hex_2c.Thm_Formalism_L2_PairingIndexBounds_Mv_relIndex_le_of_pairing
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_54.hex_01.Thm_Formalism_L2_PairingIndexBounds_Mv_bichar_swap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.Th1.H
namespace Formalism.L2.PairingIndexBounds.Mv
theorem _root_.solution : IndexDual := by
  intro k _ A B _ _ c hc A₀ A₁ B₀ B₁ h1 h2 h3 hfin
  obtain ⟨hfinB, hle⟩ := relIndex_le_of_pairing c hc A₁ A₀ B₀ B₁ (fun b hb a ha _ => h2 b hb a ha)
    (fun b _ h => (h1 b).2 h) hfin
  obtain ⟨-, hge⟩ := relIndex_le_of_pairing (fun a b => c b a) (bichar_swap hc) B₀ B₁ A₁ A₀
    (fun a ha b hb _ => (h1 b).1 hb a ha) h3 hfinB
  exact le_antisymm hle hge
end Formalism.L2.PairingIndexBounds.Mv
