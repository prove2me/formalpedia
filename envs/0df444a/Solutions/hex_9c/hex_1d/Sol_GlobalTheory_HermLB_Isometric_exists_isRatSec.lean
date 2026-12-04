-- Prove2me | solution 1 for GlobalTheory.HermLB.Isometric.exists_isRatSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:14:02.014607+00:00
-- url     : https://prove2.me/submissions/4b1f5a4f-1876-4249-a226-0c219696e893

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_be.hex_00.Thm_GlobalTheory_Cartier_CartierDiv_ext_of_isEqn
import Theorems.hex_22.hex_ef.Thm_GlobalTheory_Cartier_IsRatSec_unitAt
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_9b.hex_7e.Thm_GlobalTheory_Cartier_presents_divOfRatSec
import Theorems.hex_91.hex_e2.Thm_GlobalTheory_CxPts_ev_ne_zero
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_76.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_val
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_f6.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_exists_chart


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.CechPic GlobalTheory.Points GlobalTheory.ChartGlue
open GlobalTheory
variable {k : Type} [CommRing k] {X Y : Scheme.{0}} {p : X ⟶ Sp k} {q : Y ⟶ Sp k} {σ : k →+* ℂ}
open GlobalTheory.HermLB
variable {L M : HermLB p} {D : ℕ}
namespace GlobalTheory.HermLB
namespace Isometric
theorem _root_.solution [IsIntegral X] (h : L.Isometric M) {r : L.B.ι → X.functionFieldˣ}
    (hr : IsRatSec L.B r) : ∃ (r' : M.B.ι → X.functionFieldˣ) (hr' : IsRatSec M.B r'), M.div hr' = L.div hr ∧
      ∀ σ, Set.EqOn (logNorm (M.φ σ) r') (logNorm (L.φ σ) r) (offSupp p σ (L.div hr)) := by
  classical
  obtain ⟨w, hw, h⟩ := h.exists_units
  obtain ⟨b₀, h₀⟩ := exists_chart L.isLB (genericPoint X)
  let F (U : X.Opens) (u : Γ(X, U)ˣ) : X.functionFieldˣ := gm (𝟙 X) (genericPoint X) U u
  have hF (U : X.Opens) (u : Γ(X, U)ˣ) (hU : genericPoint X ∈ U) : (F U u : X.functionField) = fnOf U hU u.val :=
    gm_val (𝟙 X) _ U hU u
  have hw' (a a' b b') (h₁ : genericPoint X ∈ M.B.U a) (h₂ : genericPoint X ∈ M.B.U a')
      (h₃ : genericPoint X ∈ L.B.U b) (h₄ : genericPoint X ∈ L.B.U b') :
      F _ (w a b) = F _ (M.B.g a a') * (F _ (L.B.g b b'))⁻¹ * F _ (w a' b') :=
    hw _ (𝟙 X) _ a a' b b' h₁ h₂ h₃ h₄
  have hM (a) (h₁ : genericPoint X ∈ M.B.U a) : F _ (M.B.g a a) = 1 := gm_self M.isLB (𝟙 X) _ h₁
  have hL : F _ (L.B.g b₀ b₀) = 1 := gm_self L.isLB (𝟙 X) _ h₀
  have hr' : IsRatSec M.B fun a => F _ (w a b₀) * r b₀ := fun a a' h' => by
    beta_reduce
    rw [← hF, ← Units.val_mul, hw' a a' b₀ b₀ h'.1 h'.2 h₀ h₀, hL, inv_one, mul_one, mul_assoc]
  have key (a b) (h' : genericPoint X ∈ M.B.U a ⊓ L.B.U b) :
      ((F _ (w a b₀) * r b₀ : X.functionFieldˣ) : X.functionField) = fnOf _ h' (w a b).val * r b := by
    rw [← hF, hr b b₀ (memInf h'.2 h₀), ← hF _ (L.B.g b b₀), ← Units.val_mul, ← Units.val_mul, hw' a a b b₀ h'.1 h'.1 h'.2 h₀,
      hM a h'.1, one_mul, mul_comm (F _ (L.B.g b b₀))⁻¹, mul_assoc, inv_mul_cancel_left]
  have hd : M.div hr' = L.div hr := CartierDiv.ext_of_isEqn fun x => by
    obtain ⟨a, ha⟩ := exists_chart M.isLB x
    obtain ⟨b, hb⟩ := exists_chart L.isLB x
    refine ⟨_, (presents_divOfRatSec _ hr').isEqn a x ha,
      ((presents_divOfRatSec _ hr).isEqn b x hb).iff_unitAt.2 ?_⟩
    rw [key a b (gen_mem (memInf ha hb)), mul_div_cancel_right₀ _ (r b).ne_zero]
    exact unitAt_fnOf (memInf ha hb) _ _
  refine ⟨_, hr', hd, fun σ y hy => ?_⟩
  have ha := mem_pick (M.φ σ).isLB y
  have hb := mem_pick (L.φ σ).isLB y
  have hab := mem_ptsIn_inf.2 ⟨ha, hb⟩
  have hu := hr.unitAt L.isLB hy hb
  rw [logNorm, logNorm, key _ _ (gen_mem (mem_ptsIn.1 hab)),
    ratVal_mul (regAt_fnOf (mem_ptsIn.1 hab) _ _) hu.regAt, ratVal_fnOf hab, h σ _ _ y ha hb, logSq,
    norm_mul, Real.log_mul (norm_ne_zero_iff.2 (ev_ne_zero hab (Units.isUnit _)))
      (norm_ne_zero_iff.2 (ratVal_ne_zero hu)), Real.log_pow]
  push_cast
  ring
end Isometric
end GlobalTheory.HermLB
