-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_UT_toL_zsmul_f0ddf9d4be5d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:29:10.729934+00:00
-- url     : https://prove2.me/submissions/26f59351-469b-4ffe-84ee-e8f887fc4945

import Mathlib
import Definitions.hex_4b.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitLoc
import Definitions.hex_bd.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitCech

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Pointwise AddMonoidAlgebra
noncomputable section
universe u w
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω} {r : ℕ}
namespace GroundTheory.Heights₂.Heights.Kleiman
namespace UT
theorem _root_.solution {η : Fin (r + 1) → Ω} (k : ℤ) (v : UT x η) : UT.toL (k • v) = k • UT.toL v := rfl
end UT
end GroundTheory.Heights₂.Heights.Kleiman
