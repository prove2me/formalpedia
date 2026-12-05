-- Prove2me | solution 1 for GlobalTheory.TwV.locSp_map
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:26:33.002502+00:00
-- url     : https://prove2.me/submissions/548d32c0-0c20-40c3-a23d-f61967004052

import Mathlib
import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
import Definitions.hex_4c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MapApplyEqMulVec
import Theorems.hex_91.hex_09.Thm_GlobalTheory_TwV_map_apply_eq_mulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TwV
open NumberField
open scoped Matrix
theorem solution {E : Type} [Field E] [NumberField E] (W K : Type) [CommRing W] [Field K] [Algebra W K]
    (ρ : E →+* K) {N n : ℕ} (f : (Fin N → E) →ₗ[E] (Fin n → E)) (Λ : Submodule (𝓞 E) (Fin N → E)) :
    locSp W ρ (Λ.map (f.restrictScalars (𝓞 E))) =
      (locSp W ρ Λ).map ((((LinearMap.toMatrix' f).map ρ).mulVecLin).restrictScalars W) := by
  unfold locSp
  rw [Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  congr 1
  refine Set.image_congr fun x _ => ?_
  exact map_apply_eq_mulVec ρ f x
