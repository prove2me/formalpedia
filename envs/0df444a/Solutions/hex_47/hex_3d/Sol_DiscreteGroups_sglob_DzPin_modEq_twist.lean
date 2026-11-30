-- Prove2me | solution 1 for DiscreteGroups.sglob.DzPin.modEq_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:17:17.950133+00:00
-- url     : https://prove2.me/submissions/f94cff7d-ce7a-4d31-a16b-e6a5df36b476

import Mathlib
import Definitions.hex_f9.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValMain
import Definitions.hex_2c.hex_ef.Def_Development_DiscreteGroups_GlobalIrreducibility_DzPinA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzPin
namespace DiscreteGroups.sglob.DzPin
theorem _root_.solution {N t u k b e : ℕ} (htu : t * u ≡ 1 [MOD N]) :
    t * ((u * k + b * e) % N) ≡ k + e * (t * b) [MOD N] := by
  have h1 : t * ((u * k + b * e) % N) ≡ t * (u * k + b * e) [MOD N] :=
    (Nat.mod_modEq _ _).mul_left t
  have h2 : t * (u * k + b * e) = t * u * k + e * (t * b) := by ring
  have h3 : t * u * k + e * (t * b) ≡ 1 * k + e * (t * b) [MOD N] :=
    (htu.mul_right k).add_right _
  rw [one_mul] at h3
  rw [h2] at h1
  exact h1.trans h3
end DiscreteGroups.sglob.DzPin
