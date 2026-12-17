-- Prove2me | solution 1 for GlobalTheory.FlatModel.norm_quot_sub_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:06:42.743896+00:00
-- url     : https://prove2.me/submissions/8b7a7290-decb-44f8-adac-45df39dd0af3

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_6d.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelPAdicComparisonStatement
import Definitions.hex_88.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicPointFrameMapStatement
import Definitions.hex_38.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicPointCompleteFieldStatement
import Definitions.hex_1b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelPAdicOverInclusionStatement
import Definitions.hex_8f.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelLevelPPowerTangent
import Theorems.hex_c6.hex_4d.Thm_GlobalTheory_FlatModel_norm_int_le_one
import Theorems.hex_8e.hex_b3.Thm_GlobalTheory_FlatModel_norm_eq_of_norm_sub_lt
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_a5.hex_be.Thm_GlobalTheory_CompHt_IsImageDeg_pos
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory.FlatModel
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.FlatModel
namespace GlobalTheory.FlatModel
theorem _root_.solution {p : ℕ} [Fact p.Prime] (n : ℕ) (x y : 𝓞_ℂ_[p]) (A B κ q : ℂ_[p])
    (hbig : (p : ℝ)⁻¹ ^ n < ‖((x * y : 𝓞_ℂ_[p]) : ℂ_[p])‖)
    (hA : ‖(x : ℂ_[p]) - A‖ ≤ (p : ℝ)⁻¹ ^ n) (hB : ‖(y : ℂ_[p]) - B‖ ≤ (p : ℝ)⁻¹ ^ n)
    (hq : q * A = κ * B) (hκ : κ ≠ 0) :
    ‖q * (x : ℂ_[p]) / (y : ℂ_[p]) - κ‖ < ‖κ‖ := by
  have hX1 := norm_int_le_one x
  have hY1 := norm_int_le_one y
  have hbig' : (p : ℝ)⁻¹ ^ n < ‖(x : ℂ_[p])‖ * ‖(y : ℂ_[p])‖ := by
    rw [← norm_mul]; exact_mod_cast hbig
  have hXb : (p : ℝ)⁻¹ ^ n < ‖(x : ℂ_[p])‖ :=
    hbig'.trans_le (mul_le_of_le_one_right (norm_nonneg _) hY1)
  have hYb : (p : ℝ)⁻¹ ^ n < ‖(y : ℂ_[p])‖ :=
    hbig'.trans_le (mul_le_of_le_one_left (norm_nonneg _) hX1)
  have hXA : ‖(x : ℂ_[p]) - A‖ < ‖(x : ℂ_[p])‖ := hA.trans_lt hXb
  have hYB : ‖(y : ℂ_[p]) - B‖ < ‖(y : ℂ_[p])‖ := hB.trans_lt hYb
  have nA := norm_eq_of_norm_sub_lt hXA
  have nB := norm_eq_of_norm_sub_lt hYB
  have hpos : (0 : ℝ) < (p : ℝ)⁻¹ ^ n := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have hA0 : A ≠ 0 := fun h0 => by rw [h0, norm_zero] at nA; linarith
  have hB0 : B ≠ 0 := fun h0 => by rw [h0, norm_zero] at nB; linarith
  have hY0 : (y : ℂ_[p]) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hYb; linarith
  have hq' : q = κ * B / A := by rw [eq_div_iff hA0, hq]
  have key : q * (x : ℂ_[p]) / (y : ℂ_[p]) - κ =
      κ * ((((x : ℂ_[p]) - A) * B - A * ((y : ℂ_[p]) - B)) / (A * (y : ℂ_[p]))) := by
    rw [hq']; field_simp; ring
  rw [key, norm_mul]
  have hk : 0 < ‖κ‖ := norm_pos_iff.2 hκ
  refine mul_lt_of_lt_one_right hk ?_
  have hden : 0 < ‖A * (y : ℂ_[p])‖ := norm_pos_iff.2 (mul_ne_zero hA0 hY0)
  rw [norm_div, div_lt_one hden]
  have e1 : ‖((x : ℂ_[p]) - A) * B‖ < ‖A * (y : ℂ_[p])‖ := by
    rw [norm_mul, norm_mul, nA, nB]
    exact mul_lt_mul_of_pos_right hXA (by linarith)
  have e2 : ‖A * ((y : ℂ_[p]) - B)‖ < ‖A * (y : ℂ_[p])‖ := by
    rw [norm_mul, norm_mul]
    exact mul_lt_mul_of_pos_left hYB (by rw [nA]; linarith)
  calc ‖((x : ℂ_[p]) - A) * B - A * ((y : ℂ_[p]) - B)‖
      ≤ max ‖((x : ℂ_[p]) - A) * B‖ ‖A * ((y : ℂ_[p]) - B)‖ := by
        have := IsUltrametricDist.norm_add_le_max (((x : ℂ_[p]) - A) * B) (-(A * ((y : ℂ_[p]) - B)))
        rwa [norm_neg, ← sub_eq_add_neg] at this
    _ < ‖A * (y : ℂ_[p])‖ := max_lt e1 e2
end GlobalTheory.FlatModel
