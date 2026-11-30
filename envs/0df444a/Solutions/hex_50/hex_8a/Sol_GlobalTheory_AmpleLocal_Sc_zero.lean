-- Prove2me | solution 1 for GlobalTheory.AmpleLocal.Sc.zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:23:44.270815+00:00
-- url     : https://prove2.me/submissions/d9952727-05bc-4dd9-b4fc-fbf1344f0349

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open GlobalTheory GlobalTheory.AmpleLocal
variable {Z : Scheme.{0}}
variable {ι : Type} {U : ι → Z.Opens} {G : ι → Fn Z}
namespace GlobalTheory.AmpleLocal
namespace Sc
theorem _root_.solution (W : Z.Opens) (n : ℕ) : Sc U G W n 0 := fun i => by rw [mul_zero]; exact zero_mem _
end Sc
end GlobalTheory.AmpleLocal
