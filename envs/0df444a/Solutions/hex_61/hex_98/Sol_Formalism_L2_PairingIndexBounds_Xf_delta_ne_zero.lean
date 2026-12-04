-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.delta_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:32:18.009397+00:00
-- url     : https://prove2.me/submissions/a681e309-fa8b-49fa-aab9-f06f9fdf77df

import Definitions.hex_63.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_MemLamOfIff
import Definitions.hex_8a.hex_3c.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_NegOneZpowEqOfParity
import Theorems.hex_6d.hex_ae.Thm_Formalism_L2_PairingIndexBounds_Rec_discrNZ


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
theorem _root_.solution (D : D7) {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (hcc : IsCurveIdeal D cc)
    (hδ : IsDiscriminantTwelfthRootOfIdealLattice D cc δ) : δ ≠ 0 := by
  rintro rfl
  apply Formalism.L2.PairingIndexBounds.Rec.discrNZ D cc hcc
  unfold IsDiscriminantTwelfthRootOfIdealLattice at hδ
  rw [← hδ]
  norm_num
end Formalism.L2.PairingIndexBounds.Xf
