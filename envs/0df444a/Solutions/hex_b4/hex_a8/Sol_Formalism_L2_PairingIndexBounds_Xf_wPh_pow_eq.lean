-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.wPh_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:32:18.734348+00:00
-- url     : https://prove2.me/submissions/60dcc7a0-17f4-4153-b521-802cb50c9896

import Definitions.hex_63.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_MemLamOfIff
import Definitions.hex_8a.hex_3c.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_NegOneZpowEqOfParity
import Theorems.hex_81.hex_f8.Thm_Formalism_L2_PairingIndexBounds_Xf_qH_nsmul
import Theorems.hex_01.hex_28.Thm_Formalism_L2_PairingIndexBounds_Xf_wPh_eq_of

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
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable {D : D7} {N N' : ℕ}
namespace Formalism.L2.PairingIndexBounds.Xf
theorem _root_.solution (T : Tor D) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {x : VC D N N'} {j : ℕ} {m : ℤ}
    (h : qH D T ((p ^ j : ℕ) • x) = m) : wPh D T p x = (-1 : ℂ) ^ m :=
  wPh_eq_of T hp hp2 (k := 2 * j) (by rw [← h, qH_nsmul]; push_cast; ring)
end Formalism.L2.PairingIndexBounds.Xf
