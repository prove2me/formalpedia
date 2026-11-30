-- Prove2me | solution 1 for GlobalTheory.NormalApprox.isUnit_of_isUnit_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:02:43.307397+00:00
-- url     : https://prove2.me/submissions/6c5bb7fe-ebb1-4148-b5f3-27677e6d1a3c

import Mathlib
import Definitions.hex_94.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIntegralClosureOfEssFiniteTypeIntDomain
import Definitions.hex_82.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianNormalLocalApprox

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.NormalApprox
variable {T : Type} [CommRing T] [IsDomain T]
namespace GlobalTheory.NormalApprox
theorem _root_.solution (S : Finset T) (x : loc S) (hx : IsUnit (x : T)) : IsUnit x := by
  obtain ⟨s, hs, hsu, hsx⟩ := x.2
  obtain ⟨u, hu⟩ := hx
  have hau : IsUnit (s * (x : T)) := hsu.mul (hu ▸ u.isUnit)
  have hinv : ((u⁻¹ : Tˣ) : T) ∈ loc S := by
    refine ⟨s * (x : T), hsx, hau, ?_⟩
    rw [← hu, mul_assoc, Units.mul_inv, mul_one]; exact hs
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
  change (x : T) * ((u⁻¹ : Tˣ) : T) = 1
  rw [← hu, Units.mul_inv]
end GlobalTheory.NormalApprox
