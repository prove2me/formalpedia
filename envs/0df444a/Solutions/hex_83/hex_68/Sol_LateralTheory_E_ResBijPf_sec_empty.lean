-- Prove2me | solution 1 for LateralTheory.E.ResBijPf.sec_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:00:15.659133+00:00
-- url     : https://prove2.me/submissions/214f0616-e5f2-4f5d-8d54-cb280e926182

import Definitions.hex_53.hex_44.Def_Development_EtaleCohomology_EtaleSheaves_HZeroPf
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_97.hex_f8.Def_Development_EtaleCohomology_EtaleSheaves_ResBijPf
import Theorems.hex_9f.hex_0b.Thm_P2M_LateralTheory_E_ResBijPf_sep__e88d2b978361

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ResBijPf
namespace LateralTheory.E.ResBijPf
theorem _root_.solution {R : Type} [CommRing R] {F : Shv R} {U : Scheme.{0}} [IsEmpty U] (y z : Sec F U) : y = z :=
  sep' ⊥ (Scheme.bot_mem_grothendieckTopology U) y z (fun _ _ h => h.elim)
end LateralTheory.E.ResBijPf
