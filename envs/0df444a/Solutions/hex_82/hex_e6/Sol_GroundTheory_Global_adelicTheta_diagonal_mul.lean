-- Prove2me | solution 1 for GroundTheory.Global.adelicTheta_diagonal_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:43:39.073351+00:00
-- url     : https://prove2.me/submissions/23856415-361e-4d93-959d-ee2d645fbe62

import Mathlib
import Definitions.hex_3c.hex_7b.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaSplit
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_54.hex_8d.Def_GroundTheory_GlobalFields_TateThesis_TateTheta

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
theorem _root_.solution (F : 𝔸[K] → ℂ) (δ : Kˣ) (a : IdeleGroup K) :
    adelicTheta F (diagonal K δ * a) = adelicTheta F a := by
  unfold adelicTheta
  conv_rhs => rw [← (Equiv.mulLeft₀ (δ : K) δ.ne_zero).tsum_eq]
  refine tsum_congr fun ξ ↦ congrArg F ?_
  change ((diagonal K δ * a : IdeleGroup K) : 𝔸[K]) * algebraMap K 𝔸[K] ξ =
    (a : 𝔸[K]) * algebraMap K 𝔸[K] ((δ : K) * ξ)
  rw [Units.val_mul, coe_diagonal, map_mul]
  ring
end GroundTheory.Global
