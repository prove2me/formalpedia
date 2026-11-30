-- Prove2me | solution 1 for GroundTheory.PAdicHodge.mk_algClToBdR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:00:21.362235+00:00
-- url     : https://prove2.me/submissions/94aff1f9-80dc-4f79-904a-92e0287965ac

import Mathlib
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_25.hex_28.Def_GroundTheory_PAdicHodge_BdRAlgCl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable (p : ℕ) [Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)
namespace GroundTheory.PAdicHodge
theorem _root_.solution (n : ℕ) (x : PadicAlgCl p) :
    Ideal.Quotient.mk (𝔪 ^ n) (algClToBdR p x) = algClToQuot' p n x :=
  IsAdicComplete.mk_liftAlgHom _ _ _ n x
end GroundTheory.PAdicHodge
