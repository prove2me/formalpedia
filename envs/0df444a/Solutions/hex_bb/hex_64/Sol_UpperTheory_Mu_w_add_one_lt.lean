-- Prove2me | solution 1 for UpperTheory.Mu.w_add_one_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:14:34.750289+00:00
-- url     : https://prove2.me/submissions/8a255aa7-3713-420e-bd1c-10f6e471a5a7

import Definitions.hex_66.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_NuRecord
import Definitions.hex_8c.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_WAddOneLtOfDvd
import Theorems.hex_34.hex_b8.Thm_UpperTheory_Mu_w_add_one_lt_of_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions
open UpperTheory UpperTheory.Mu
variable {R : Ranks} (H : Host R)
namespace UpperTheory.Mu
theorem _root_.solution {p : ℕ} (hp : 1 < p) (r : ℕ) (h : p % (r * (H.QS * H.q * H.d)) = 1) :
    Units.torsionOrder H.E + 1 < p := by
  apply w_add_one_lt_of_dvd H hp
  have h1 := Nat.dvd_sub_mod (n := r * (H.QS * H.q * H.d)) p
  rw [h] at h1
  exact dvd_trans (Dvd.intro_left r rfl) h1
end UpperTheory.Mu
