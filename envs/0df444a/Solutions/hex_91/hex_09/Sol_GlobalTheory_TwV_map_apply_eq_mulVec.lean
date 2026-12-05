-- Prove2me | solution 1 for GlobalTheory.TwV.map_apply_eq_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:25:16.432019+00:00
-- url     : https://prove2.me/submissions/752ee3c5-7488-44f3-b807-4a7f4ae78e89

import Mathlib
import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
import Definitions.hex_4c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MapApplyEqMulVec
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
theorem solution {E K : Type} [Field E] [Field K] (ρ : E →+* K) {N n : ℕ}
    (f : (Fin N → E) →ₗ[E] (Fin n → E)) (x : Fin N → E) :
    (fun k => ρ (f x k)) = ((LinearMap.toMatrix' f).map ρ) *ᵥ (fun k => ρ (x k)) := by
  funext k
  rw [← LinearMap.toMatrix'_mulVec f x]
  simp [Matrix.mulVec, dotProduct, map_sum]
