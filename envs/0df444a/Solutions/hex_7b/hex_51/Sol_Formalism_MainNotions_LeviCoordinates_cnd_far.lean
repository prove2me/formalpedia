-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cnd_far
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:15:55.944151+00:00
-- url     : https://prove2.me/submissions/ed7158a1-7fa7-470f-a597-10355e2e1f11

import Definitions.hex_f1.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDefs
import Definitions.hex_4f.hex_fb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndTauSLeHalf
import Theorems.hex_bd.hex_16.Thm_Formalism_MainNotions_LeviCoordinates_cnd_tauS_pos
import Theorems.hex_7d.hex_f9.Thm_Formalism_HermitianLatticeCounting_Final_S7_farCount
import Theorems.hex_85.hex_ab.Thm_Formalism_MainNotions_BridgeLemma_card_infinite_places_le_degree
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution {X : CData} (S : CSize X) (C₁ : ℝ) (hn : 1 ≤ X.I.n) (hY : 2 ≤ cn_Y X) (hst : S.Strata)
    (hP : S.PackCount) : X.FarCount (X.Acnt C₁) (2 * (X.I.n : ℝ) ^ 2) (S.Mod C₁) := by
  intro x hx r hr T hT
  have hτ := hst.2.2.2.2.2.1 x
  have hs : (1 : ℝ) ≤ Real.sqrt (X.I.n : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hn
  have h1 := hP x r hr T hT
  have h2 := Formalism.HermitianLatticeCounting.Final.S7.farCount (InfinitePlace X.I.F) X.I.n r (S.tau1 x) (Real.sqrt (X.I.n : ℝ)) hτ.1
    (by linarith [hτ.2]) hs hr
  have hτs : 0 < cn_tauS X C₁ := cnd_tauS_pos X C₁ hY
  have hle : cn_tauS X C₁ ≤ S.tau1 x := hx
  have hsq : cn_tauS X C₁ ^ 2 ≤ S.tau1 x ^ 2 := pow_le_pow_left₀ hτs.le hle 2
  have hsq1 : cn_tauS X C₁ ^ 2 ≤ 1 := by
    have : cn_tauS X C₁ ≤ 1 := by linarith [hτ.2]
    exact pow_le_one₀ hτs.le this
  have hbase : 3 * Real.sqrt (X.I.n : ℝ) / S.tau1 x ^ 2 ≤ 3 * Real.sqrt (X.I.n : ℝ) / cn_tauS X C₁ ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
  have hbase1 : 1 ≤ 3 * Real.sqrt (X.I.n : ℝ) / cn_tauS X C₁ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hA : (3 * Real.sqrt (X.I.n : ℝ) / S.tau1 x ^ 2) ^ (2 * X.I.n ^ 2 * Fintype.card (InfinitePlace X.I.F)) ≤
      X.Acnt C₁ := by
    have e1 : (3 * Real.sqrt (X.I.n : ℝ) / S.tau1 x ^ 2) ^ (2 * X.I.n ^ 2 * Fintype.card (InfinitePlace X.I.F)) ≤
        (3 * Real.sqrt (X.I.n : ℝ) / cn_tauS X C₁ ^ 2) ^ (2 * X.I.n ^ 2 * Fintype.card (InfinitePlace X.I.F)) :=
      pow_le_pow_left₀ (by have := hτ.1; positivity) hbase _
    have e2 : (3 * Real.sqrt (X.I.n : ℝ) / cn_tauS X C₁ ^ 2) ^ (2 * X.I.n ^ 2 * Fintype.card (InfinitePlace X.I.F)) ≤
        (3 * Real.sqrt (X.I.n : ℝ) / cn_tauS X C₁ ^ 2) ^ (2 * X.I.n ^ 2 * X.I.f) :=
      pow_le_pow_right₀ hbase1 (Nat.mul_le_mul_left _ (card_infinite_places_le_degree X.I))
    exact le_trans e1 e2
  calc (T.card : ℝ) ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ X.Acnt C₁ * Real.exp (2 * (X.I.n : ℝ) ^ 2 * ∑ v, r v) :=
        mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le
end Formalism.MainNotions.LeviCoordinates
