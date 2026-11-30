-- Prove2me | solution 1 for GroundTheory.LocalField.norm_transportField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:50:23.491525+00:00
-- url     : https://prove2.me/submissions/d4af24d2-ba0a-4cb0-b536-822674c416a6

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
import Theorems.hex_20.hex_9a.Thm_GroundTheory_LocalField_norm_transport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel
variable {K K' Ω Ω' : Type*} [Field K] [Field K'] [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra K' Ω']
  (e : K ≃+* K') (ε : Ω ≃+* Ω') (hε : ∀ x : K, ε (algebraMap K Ω x) = algebraMap K' Ω' (e x))
namespace GroundTheory.LocalField
theorem _root_.solution (M : IntermediateField K Ω) (z : M) :
    e (Algebra.norm K z) = Algebra.norm K' (transportFieldEquiv e ε hε M z) :=
  norm_transport e (transportFieldEquiv e ε hε M) (transportFieldEquiv_algebraMap e ε hε M) z
end GroundTheory.LocalField
