-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.surjective_div_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:37:20.26901+00:00
-- url     : https://prove2.me/submissions/6a0dd8c3-d926-4097-9dcb-4f7fcc9e18a8

import Mathlib
import Definitions.hex_35.hex_0e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsLimitOfApprox
import Definitions.hex_bf.hex_ba.Def_GroundTheory_LocalFields_FormalGroups_FrobeniusTwist
import Theorems.hex_6b.hex_ff.Thm_GroundTheory_LocalField_FormalGroup_irreducible_algebraMap
import Theorems.hex_5d.hex_73.Thm_GroundTheory_LocalField_FormalGroup_exists_units_eq_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open IsLocalRing
variable {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B]
  [Finite (ResidueField A)] [IsAlgClosed (ResidueField B)] [IsAdicComplete (maximalIdeal B) B]
  (hunr : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
  (σ : B →ₐ[A] B)
  (hσ : ∀ x : B, residue B (σ x) = residue B x ^ Nat.card (ResidueField A))
include hunr hσ
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution :
    Function.Surjective fun u : Bˣ => Units.map (σ : B →* B) u / u := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  intro v
  obtain ⟨η, hη⟩ := exists_units_eq_mul σ hσ (irreducible_algebraMap hunr hπ) v
  refine ⟨η, ?_⟩
  rw [div_eq_iff_eq_mul]
  ext
  simpa using hη
end GroundTheory.LocalField.FormalGroup
