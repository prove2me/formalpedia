-- Prove2me | solution 1 for BookProof.HashimotoShiftInvert.norm_single_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:04:17.380655+00:00
-- url     : https://prove2.me/submissions/7b65436e-b471-4967-8972-796cd13f9890

-- Generated from ChapterHashimotoShiftInvert.lean — theorem BookProof.HashimotoShiftInvert.norm_single_one
import Mathlib
import Definitions.hex_5f.hex_40.Def_ChapterHashimotoShiftInvert
open BookProof.HashimotoShiftInvert
open scoped lp



open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.YangMillsFriedrichsLimit
open scoped lp
open BookProof.HermiteGalerkin
open scoped lp
open Filter Topology
open scoped lp
theorem solution (k : ℕ) : ‖(lp.single 2 k (1 : ℂ) : ℓ²(ℕ, ℂ))‖ = 1 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
