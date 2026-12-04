-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.excSplit_large
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:35:36.50954+00:00
-- url     : https://prove2.me/submissions/05d0d19f-ed89-40e3-9f67-6809d2fff961

import Definitions.hex_fc.hex_37.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSl
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_8c.hex_5c.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ExcSplitOfGMod
import Theorems.hex_70.hex_9e.Thm_Formalism_MainNotions_DIV_Proofs_excSplit_of_g_mod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs
open Formalism.BasicNotions
namespace Formalism.MainNotions.DIV.Proofs
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) :
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, Formalism.MainNotions.J.ExcSplit (Fm.L x i) :=
  ⟨Fm.x1 + 1, fun x hx i => excSplit_of_g_mod (Fm.L x i) (Fm.params x (by linarith) i).g_mod⟩
end Formalism.MainNotions.DIV.Proofs
