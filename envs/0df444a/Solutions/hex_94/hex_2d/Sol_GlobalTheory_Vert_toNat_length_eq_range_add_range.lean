-- Prove2me | solution 1 for GlobalTheory.Vert.toNat_length_eq_range_add_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:31:37.911543+00:00
-- url     : https://prove2.me/submissions/e3b8f11d-53dc-4a5f-ab71-46d221a1ac02

import Mathlib
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Theorems.hex_79.hex_4f.Thm_GlobalTheory_Vert_length_eq_range_add_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.Twist GlobalTheory.CechPic
open GlobalTheory GlobalTheory.Vert
variable {R : Type*} [CommRing R]
namespace GlobalTheory.Vert
theorem _root_.solution {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Module R A] [Module R B] [Module R C] {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (h : Function.Exact f g) (hB : Module.length R B ≠ ⊤) :
    ((Module.length R B).toNat : ℤ) = (Module.length R (LinearMap.range f)).toNat +
      (Module.length R (LinearMap.range g)).toNat := by
  rw [length_eq_range_add_range h] at hB ⊢
  rw [ENat.toNat_add (WithTop.add_ne_top.1 hB).1 (WithTop.add_ne_top.1 hB).2, Nat.cast_add]
end GlobalTheory.Vert
