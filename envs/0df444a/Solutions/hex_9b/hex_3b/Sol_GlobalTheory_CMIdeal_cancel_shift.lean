-- Prove2me | solution 1 for GlobalTheory.CMIdeal.cancel_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:34:29.530656+00:00
-- url     : https://prove2.me/submissions/32b51b0d-e999-4a71-9afd-824fb10581cc

import Mathlib
import Definitions.hex_51.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSigFramesOfIsotropic
import Definitions.hex_39.hex_08.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PointShiftStOfPlaceShiftSt
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_1e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealFromPlaceShift
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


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
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.CompHt GlobalTheory.CM GlobalTheory.PointMap GlobalTheory.FlatCM GlobalTheory.IndexIdeal GlobalTheory.HTIndex GlobalTheory.PointSig
open GlobalTheory.LieIndex GlobalTheory.HTLat.OmegaRank
open GlobalTheory GlobalTheory.CMIdeal
namespace GlobalTheory.CMIdeal
theorem _root_.solution {p q : ℕ} {κ₁ κ₂ : ℝ} {g g' c c' a b : ℝ≥0} (hg : g ≠ 0) (hg' : g' ≠ 0) (hc : c ≠ 0) (hc' : c' ≠ 0)
    (h₀ : Real.log g - Real.log g' = p * κ₁ + q * κ₂) (h₁ : Real.log c = κ₁) (h₂ : -Real.log c' = κ₂)
    (h : c ^ p * g' * a = c' ^ q * g * b) : a = b := by
  have e : c ^ p * g' = c' ^ q * g := by
    refine NNReal.coe_injective (Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_)
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow]
    subst h₁ h₂
    linarith
  rw [e] at h
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hc') hg) h
end GlobalTheory.CMIdeal
