-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.cf_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:16:31.24833+00:00
-- url     : https://prove2.me/submissions/1bbbf47a-f3d5-40e9-b643-deccdd2ec2dc

import Definitions.hex_63.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_MemLamOfIff
import Definitions.hex_8a.hex_3c.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_NegOneZpowEqOfParity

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
theorem _root_.solution (T : Tor D) (x y : VC D N N') :
    Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.cf T x y ^ 2 = kap D T x y := by
  unfold Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.cf kap
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring
end Formalism.L2.PairingIndexBounds.Xf
