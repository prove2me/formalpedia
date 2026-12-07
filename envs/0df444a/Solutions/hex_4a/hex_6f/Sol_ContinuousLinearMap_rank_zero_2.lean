-- Prove2me | solution 2 for ContinuousLinearMap.rank_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:13:49.430637+00:00
-- url     : https://prove2.me/submissions/76082b86-b083-418b-b5ab-c2aa23bf6857

module
public import Definitions.hex_0d.hex_9c.Def_SNumbers_Basic
public import Definitions.hex_69.hex_54.Def_SNumbers_ContinuousLinearMapRank
set_option autoImplicit true
@[expose] public section
public section
universe u
open scoped Cardinal
open ContinuousLinearMap
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X Y : Type*}
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
theorem solution : (0 : X →L[𝕜] Y).rank = 0 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
