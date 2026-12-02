-- Prove2me | solution 1 for Formalism.L2.Rows.EMtTied.isometry_at_base_tuple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T12:07:57.374156+00:00
-- url     : https://prove2.me/submissions/ff31b934-2b95-4ae8-a1bb-835bc33e4012

import Definitions.hex_2f.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSymAll
import Definitions.hex_97.hex_b8.Def_Formalism_LocalToGlobal_HilbertRowConditions_TiedEMt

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
open Formalism Formalism.L2 Formalism.L2.Rows
namespace Formalism.L2.Rows
namespace EMtTied
theorem _root_.solution {D : D7} {C : Formalism.L2.Forms.ColsTiedSym D} {cf : Formalism.L2.Host.CharFrame D} {nch : NChoice D}
    {tp : Formalism.L2.Host.TupTied D cf nch} {Tw : TwForms D} {tw : Formalism.L2.Forms.SymmetricTwistedColumnsAtPrimes tp C Tw} (h : EMtTied D C tw)
    (u : D.what₂.Word) :
    IsoWith (D.eMt u).toLinearMap (fun F G => (D.fm u).ipP ((C.forms u).jM G) ((C.forms u).jM F)) :=
  fun F G => h.mu0 u F G
end EMtTied
end Formalism.L2.Rows
