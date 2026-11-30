-- Prove2me | solution 1 for GlobalTheory.AmpleLocal.Gen.loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:56:32.50798+00:00
-- url     : https://prove2.me/submissions/b6368af3-9b82-4c4e-bfba-e6ebee0272d5

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_65.hex_a1.Thm_GlobalTheory_AmpleLocal_frac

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
namespace GlobalTheory.AmpleLocal
namespace Gen
theorem _root_.solution {D W : Z.Opens} {w : Fn Z} {S : Set (Fn Z)} (hW : IsAffineOpen W) (h : IsLoc D W w) (hw : w ∈ Reg W)
    (hS : Gen W S) : Gen D (insert (inv w) S) := by
  intro F hF
  obtain ⟨n, G, hG, e⟩ := frac hW h hw hF
  obtain ⟨b, hb, e'⟩ := hS G hG
  refine ⟨inv w ^ n * b, mul_mem (pow_mem (Subring.subset_closure (Set.mem_insert _ _)) _)
    (Subring.closure_mono (Set.subset_insert _ _) hb), fun z hz => ?_⟩
  show F z = Ring.inverse (w z) ^ n * b z
  rw [← e' z (h.le hz), ← e z hz, ← mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ (h.unit hz), one_pow, one_mul]
end Gen
end GlobalTheory.AmpleLocal
