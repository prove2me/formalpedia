-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittaker.inner_map_iotaG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:22:29.605213+00:00
-- url     : https://prove2.me/submissions/d3c88fff-9683-4c2d-96e4-69ebba174955

import Mathlib
import Definitions.hex_39.hex_eb.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Weights
import Definitions.hex_4d.hex_f2.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_MultOne
import Theorems.hex_07.hex_1b.Thm_GroundTheory_Automorphic_ArchWhittaker_inner_map_kMat_of_mem
import Theorems.hex_42.hex_12.Thm_GroundTheory_Automorphic_ArchWhittaker_exists_kak
import Theorems.hex_b2.hex_11.Thm_GroundTheory_Automorphic_ArchWhittaker_iotaG_kMat
import Theorems.hex_aa.hex_55.Thm_GroundTheory_Automorphic_ArchWhittaker_iotaG_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory intervalIntegral Filter Topology Set
open ContinuousLinearMap
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ComplexConjugate ComplexStarModule
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep FiltrationCocycleLiftCriterion H)
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution {j : ℤ} {x y : H} (hx : x ∈ weightSpace σ j) (hy : y ∈ weightSpace σ j)
    (u : FiltrationCocycleLiftCriterion) : ⟪y, σ (iotaG u) x⟫_ℂ = ⟪y, σ u x⟫_ℂ := by
  have key : ∀ (a b : ℝ) (D : FiltrationCocycleLiftCriterion), ⟪y, σ (kMat a * D * kMat b) x⟫_ℂ =
      chi j a * chi j b * ⟪y, σ D x⟫_ℂ := by
    intro a b D
    rw [UnitaryRep.map_mul_apply, UnitaryRep.map_mul_apply, hx b, map_smul, map_smul,
      inner_smul_right, inner_map_kMat_of_mem σ hy]
    ring
  obtain ⟨α, β, D, hD, rfl⟩ := exists_kak u
  rw [iotaG_mul, iotaG_mul, iotaG_kMat, iotaG_kMat, hD, ← mul_assoc, key, key]
  ring
end GroundTheory.Automorphic.ArchWhittaker
