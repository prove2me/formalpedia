-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.HH.prod_max_absGz_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:08:01.866222+00:00
-- url     : https://prove2.me/submissions/4e513096-769b-49ae-8b5a-7c955377466a

import Definitions.hex_6a.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_OneLeProdMax
import Definitions.hex_d3.hex_8a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_ProdMaxGzInvLe
import Theorems.hex_76.hex_09.Thm_Formalism_MainNotions_S_Pv_HH_absGz_le
import Theorems.hex_93.hex_6f.Thm_Formalism_MainNotions_GramProductBounds_one_le_prod_max
import Theorems.hex_1c.hex_cc.Thm_Formalism_MainNotions_GramProductBounds_sizeZ_eq
import Theorems.hex_bb.hex_d3.Thm_Formalism_MainNotions_S_Pv_HH_one_le_prod_max
import Theorems.hex_88.hex_c8.Thm_Formalism_SLP_P_step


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
theorem _root_.solution (Z : GramM D) {b C β T T' : ℝ} (hb : 1 ≤ b) (hC : 0 ≤ C) (hβ : 1 ≤ β) (hT0 : 0 ≤ T)
    (hT : T ≤ β) (hT0' : 0 ≤ T') (hT' : T' ≤ β) (hr : 1 ≤ D.R.rS) :
    ∏ τ, max 1 |Cnt.Gz D T T' Z τ| ≤ Gbd D b C β Z := by
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hH : 1 ≤ b ^ (C * (D.R.m : ℝ) ^ 2) := Real.one_le_rpow hb (by positivity)
  have hf : (Finset.univ : Finset D.what₂.Tau).card = D.R.f := by rw [Finset.card_univ, D.what₂.card_Tau]
  have hP1 : ∀ τ, 1 ≤ Formalism.MainNotions.GramProductBounds.Pt D b C Z τ := fun τ => Formalism.MainNotions.GramProductBounds.one_le_prod_max _ _
  have step : ∀ τ, max 1 |Cnt.Gz D T T' Z τ| ≤
      (2 * β ^ 2 * (b ^ (C * (D.R.m : ℝ) ^ 2)) ^ 2) * Formalism.MainNotions.GramProductBounds.Pt D b C Z τ ^ 2 := by
    intro τ
    have h1 : 1 ≤ (2 * β ^ 2 * (b ^ (C * (D.R.m : ℝ) ^ 2)) ^ 2) * Formalism.MainNotions.GramProductBounds.Pt D b C Z τ ^ 2 := by
      have : 1 ≤ 2 * β ^ 2 * (b ^ (C * (D.R.m : ℝ) ^ 2)) ^ 2 := by
        have h2 : 1 ≤ β ^ 2 := one_le_pow₀ hβ
        have h3 : 1 ≤ (b ^ (C * (D.R.m : ℝ) ^ 2)) ^ 2 := one_le_pow₀ hH
        nlinarith
      exact one_le_mul_of_one_le_of_one_le this (one_le_pow₀ (hP1 τ))
    refine max_le h1 (le_trans (absGz_le D Z (C := C) hb0 hβ hT0 hT hT0' hT' hr τ) (le_of_eq ?_))
    ring
  calc ∏ τ, max 1 |Cnt.Gz D T T' Z τ| ≤ ∏ τ, ((2 * β ^ 2 * (b ^ (C * (D.R.m : ℝ) ^ 2)) ^ 2) *
        Formalism.MainNotions.GramProductBounds.Pt D b C Z τ ^ 2) :=
        Finset.prod_le_prod (fun τ _ => le_trans zero_le_one (le_max_left _ _)) (fun τ _ => step τ)
    _ = Gbd D b C β Z := by
        unfold Gbd
        rw [Finset.prod_mul_distrib, Finset.prod_const, hf, Finset.prod_pow, Formalism.MainNotions.GramProductBounds.sizeZ_eq]
end Formalism.MainNotions.S.Pv.HH
