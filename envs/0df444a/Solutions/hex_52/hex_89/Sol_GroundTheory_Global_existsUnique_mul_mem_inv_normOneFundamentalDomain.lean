-- Prove2me | solution 1 for GroundTheory.Global.existsUnique_mul_mem_inv_normOneFundamentalDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:48:09.787568+00:00
-- url     : https://prove2.me/submissions/accae189-df53-430e-ab76-69dcee4e44f2

import Mathlib
import Definitions.hex_3c.hex_7b.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaSplit
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_54.hex_8d.Def_GroundTheory_GlobalFields_TateThesis_TateTheta
import Theorems.hex_d8.hex_da.Thm_GroundTheory_Global_existsUnique_mul_mem_normOneFundamentalDomain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
namespace GroundTheory.Global
theorem _root_.solution (u : normOneSubgroup K) :
    ∃! ξ : Kˣ, u * diagonalToNormOne K ξ ∈ (normOneFundamentalDomain K)⁻¹ := by
  obtain ⟨η, hη, huniq⟩ := existsUnique_mul_mem_normOneFundamentalDomain K u⁻¹
  have key : ∀ ξ : Kˣ, u * diagonalToNormOne K ξ ∈ (normOneFundamentalDomain K)⁻¹ ↔
      u⁻¹ * diagonalToNormOne K ξ⁻¹ ∈ normOneFundamentalDomain K := fun ξ ↦ by
    rw [Set.mem_inv, mul_inv, map_inv]
  refine ⟨η⁻¹, (key _).2 (by rwa [inv_inv]), fun ξ hξ ↦ ?_⟩
  have := huniq _ ((key ξ).1 hξ)
  rw [← this, inv_inv]
end GroundTheory.Global
