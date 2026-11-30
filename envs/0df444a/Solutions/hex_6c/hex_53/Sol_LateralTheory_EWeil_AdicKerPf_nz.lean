-- Prove2me | solution 1 for LateralTheory.EWeil.AdicKerPf.nz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:33:55.393529+00:00
-- url     : https://prove2.me/submissions/1b9d2fa2-ef3e-43ed-af70-3edbeee0d390

import Definitions.hex_6e.hex_02.Def_Development_EtaleCohomology_KummerTheory_AdicLimPf
import Definitions.hex_39.hex_a2.Def_Development_EtaleCohomology_WeilConjectures_AdicKerPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Opposite GlobalTheory.EtC LateralTheory.KummerTheory
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.AdicKerPf
namespace LateralTheory.EWeil.AdicKerPf
theorem _root_.solution (l : ℕ) [Fact l.Prime] (k : ℕ) : NeZero (l ^ k) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
end LateralTheory.EWeil.AdicKerPf
