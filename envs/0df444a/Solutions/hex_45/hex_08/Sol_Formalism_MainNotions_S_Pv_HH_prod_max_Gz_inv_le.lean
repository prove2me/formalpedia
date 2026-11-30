-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.HH.prod_max_Gz_inv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:41:01.049908+00:00
-- url     : https://prove2.me/submissions/6296100e-58fc-40ad-97df-f96901cafe97

import Definitions.hex_6a.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_OneLeProdMax
import Definitions.hex_d3.hex_8a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_ProdMaxGzInvLe
import Theorems.hex_a8.hex_2e.Thm_Formalism_MainNotions_S_Pv_HH_prod_max_absGz_le
import Theorems.hex_29.hex_bd.Thm_Formalism_MainNotions_S_Pv_HH_wG_pos
import Theorems.hex_55.hex_d4.Thm_Formalism_MainNotions_S_Pv_HH_wG_le_one
import Theorems.hex_7f.hex_9c.Thm_Formalism_MainNotions_S_Pv_HH_wG_inv_le
import Theorems.hex_3d.hex_f8.Thm_Formalism_MainNotions_S_Pv_HH_absGz_eq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b9.hex_18.Thm_Formalism_MainNotions_S_Pv_HH_max_mul_le
import Theorems.hex_d5.hex_b8.Thm_Formalism_MainNotions_S_Pv_HH_norm_embS_pos
import Theorems.hex_f0.hex_64.Thm_Formalism_MainNotions_S_Pv_HH_one_le_prod_norm
import Theorems.hex_aa.hex_be.Thm_Formalism_MainNotions_S_Pv_HH_prod_max_inv_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.HH
open Finset NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
namespace Formalism.MainNotions.S.Pv.HH
theorem _root_.solution {u u' : D.what₂.Word} (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
    (F' : FlagU D u') (hγ : Gval (lf D F0) F' ∈ intS D) (hγ0 : Gval (lf D F0) F' ≠ 0)
    {b C β : ℝ} (hb : 1 ≤ b) (hC : 0 ≤ C) (hβ : 1 ≤ β) (hT : ((Tu D u : ℕ) : ℝ) ≤ β)
    (hT' : ((Tu D u' : ℕ) : ℝ) ≤ β) (hr : 1 ≤ D.R.rS) :
    ∏ τ, max 1 (Cnt.Gz D (Tu D u) (Tu D u') (ZhatL (lf D F0) F') τ)⁻¹ ≤
      (R1 D ^ 2) ^ D.R.f * (R1 D ^ 2) ^ D.R.f * Gbd D b C β (ZhatL (lf D F0) F') := by
  set Z := ZhatL (lf D F0) F'
  set γ := Gval (lf D F0) F'
  set s := wG D ^ 2 with hs
  have hs0 : 0 < s := pow_pos (wG_pos D) 2
  have hs1 : s ≤ 1 := pow_le_one₀ (wG_pos D).le (wG_le_one D)
  have hsi : 1 ≤ s⁻¹ := one_le_inv₀ hs0 |>.2 hs1
  have hsR : s⁻¹ ≤ R1 D ^ 2 := by
    rw [hs, ← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.2 (wG_pos D).le) (wG_inv_le D) 2
  have hf : (Finset.univ : Finset D.what₂.Tau).card = D.R.f := by rw [Finset.card_univ, D.what₂.card_Tau]
  have hn : ∀ τ, 0 < ‖embS D τ γ‖ := fun τ => norm_embS_pos D hγ0 τ
  have habs : ∀ τ, |Cnt.Gz D (Tu D u) (Tu D u') Z τ| = ‖embS D τ γ‖ * s := fun τ => absGz_eq D F0 F' τ
  have hT0 : (0 : ℝ) ≤ ((Tu D u : ℕ) : ℝ) := Nat.cast_nonneg _
  have hT0' : (0 : ℝ) ≤ ((Tu D u' : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : ∀ τ, max 1 (Cnt.Gz D (Tu D u) (Tu D u') Z τ)⁻¹ ≤ max 1 ‖embS D τ γ‖⁻¹ * s⁻¹ := by
    intro τ
    have hpos : 0 < |Cnt.Gz D (Tu D u) (Tu D u') Z τ| := by rw [habs]; exact mul_pos (hn τ) hs0
    have h2 : max 1 (Cnt.Gz D (Tu D u) (Tu D u') Z τ)⁻¹ ≤ max 1 |Cnt.Gz D (Tu D u) (Tu D u') Z τ|⁻¹ := by
      rcases le_or_gt (Cnt.Gz D (Tu D u) (Tu D u') Z τ) 0 with h | h
      · rw [max_eq_left (le_trans (inv_nonpos.2 h) zero_le_one)]; exact le_max_left _ _
      · rw [abs_of_pos h]
    refine le_trans h2 ?_
    rw [habs, mul_inv]
    refine le_trans (max_mul_le (inv_nonneg.2 (norm_nonneg _)) (inv_nonneg.2 hs0.le)) ?_
    rw [max_eq_right hsi]
  have h3 : ∀ τ, max 1 ‖embS D τ γ‖ ≤ max 1 |Cnt.Gz D (Tu D u) (Tu D u') Z τ| * s⁻¹ := by
    intro τ
    have e : ‖embS D τ γ‖ = |Cnt.Gz D (Tu D u) (Tu D u') Z τ| * s⁻¹ := by
      rw [habs, mul_assoc, mul_inv_cancel₀ hs0.ne', mul_one]
    rw [e]
    refine le_trans (max_mul_le (abs_nonneg _) (inv_nonneg.2 hs0.le)) ?_
    rw [max_eq_right hsi]
  have hG := prod_max_absGz_le D Z hb hC hβ hT0 hT hT0' hT' hr
  have hP0 : 0 ≤ ∏ τ, max 1 ‖embS D τ γ‖⁻¹ := Finset.prod_nonneg fun τ _ => le_trans zero_le_one (le_max_left _ _)
  calc ∏ τ, max 1 (Cnt.Gz D (Tu D u) (Tu D u') Z τ)⁻¹ ≤ ∏ τ, (max 1 ‖embS D τ γ‖⁻¹ * s⁻¹) :=
        Finset.prod_le_prod (fun τ _ => le_trans zero_le_one (le_max_left _ _)) (fun τ _ => h1 τ)
    _ = (∏ τ, max 1 ‖embS D τ γ‖⁻¹) * s⁻¹ ^ D.R.f := by rw [Finset.prod_mul_distrib, Finset.prod_const, hf]
    _ ≤ (∏ τ, max 1 ‖embS D τ γ‖) * s⁻¹ ^ D.R.f :=
        mul_le_mul_of_nonneg_right (prod_max_inv_le _ hn (one_le_prod_norm D γ hγ hγ0)) (by positivity)
    _ ≤ (∏ τ, (max 1 |Cnt.Gz D (Tu D u) (Tu D u') Z τ| * s⁻¹)) * s⁻¹ ^ D.R.f :=
        mul_le_mul_of_nonneg_right (Finset.prod_le_prod (fun τ _ => le_trans zero_le_one (le_max_left _ _))
          (fun τ _ => h3 τ)) (by positivity)
    _ = (∏ τ, max 1 |Cnt.Gz D (Tu D u) (Tu D u') Z τ|) * s⁻¹ ^ D.R.f * s⁻¹ ^ D.R.f := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, hf]
    _ ≤ Gbd D b C β Z * (R1 D ^ 2) ^ D.R.f * (R1 D ^ 2) ^ D.R.f := by
        have hsf : s⁻¹ ^ D.R.f ≤ (R1 D ^ 2) ^ D.R.f := pow_le_pow_left₀ (inv_nonneg.2 hs0.le) hsR _
        have hA : 0 ≤ ∏ τ, max 1 |Cnt.Gz D (Tu D u) (Tu D u') Z τ| :=
          Finset.prod_nonneg fun τ _ => le_trans zero_le_one (le_max_left _ _)
        have hsf0 : 0 ≤ s⁻¹ ^ D.R.f := by positivity
        calc (∏ τ, max 1 |Cnt.Gz D (Tu D u) (Tu D u') Z τ|) * s⁻¹ ^ D.R.f * s⁻¹ ^ D.R.f
            ≤ Gbd D b C β Z * (R1 D ^ 2) ^ D.R.f * s⁻¹ ^ D.R.f :=
              mul_le_mul_of_nonneg_right (mul_le_mul hG hsf hsf0 (le_trans hA hG)) hsf0
          _ ≤ Gbd D b C β Z * (R1 D ^ 2) ^ D.R.f * (R1 D ^ 2) ^ D.R.f :=
              mul_le_mul_of_nonneg_left hsf (by
                have : 0 ≤ Gbd D b C β Z := le_trans hA hG
                positivity)
    _ = _ := by ring
end Formalism.MainNotions.S.Pv.HH
