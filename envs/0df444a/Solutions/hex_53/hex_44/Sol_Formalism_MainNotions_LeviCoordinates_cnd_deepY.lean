-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cnd_deepY
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:36:25.653959+00:00
-- url     : https://prove2.me/submissions/cb1044c9-3912-450c-a956-49b5bdb020bf

import Definitions.hex_f1.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDefs
import Definitions.hex_4f.hex_fb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndTauSLeHalf
import Theorems.hex_bd.hex_16.Thm_Formalism_MainNotions_LeviCoordinates_cnd_tauS_pos
import Theorems.hex_6a.hex_6b.Thm_Formalism_MainNotions_LeviCoordinates_cnd_tauS_le_half
import Theorems.hex_d7.hex_15.Thm_Formalism_MainNotions_LeviCoordinates_cnd_tauS_anti
import Theorems.hex_f2.hex_58.Thm_Formalism_MainNotions_LeviCoordinates_cnd_deep_int
import Theorems.hex_21.hex_a8.Thm_Formalism_HermitianLatticeCounting_Final_S7_deepBoundY
import Theorems.hex_8d.hex_42.Thm_Formalism_HermitianLatticeCounting_Final_S7_deepChainY
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_09.hex_dd.Thm_Formalism_MainNotions_LeviCoordinates_CSize_measurableSet_Mod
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
theorem _root_.solution (Cd : ℝ) (hCd : 0 ≤ Cd) : ∃ C₁₀ : ℝ, 1 ≤ C₁₀ ∧ ∀ C₁ ≥ C₁₀, ∀ (X : CData) (S : CSize X) (T : CDeep X),
    1 ≤ X.qq → 2 ≤ cn_Y X → X.FinVol → S.Strata → S.DeepStepsY T Cd → ∀ A₁ : ℝ, 1 ≤ A₁ → X.DeepInt A₁ (S.Mod C₁) := by
  obtain ⟨C₁₀, h1, hB⟩ := Formalism.HermitianLatticeCounting.Final.S7.deepBoundY Cd hCd
  refine ⟨C₁₀, h1, fun C₁ hC₁ X S T hq hY hV hst hS A₁ hA₁ => ?_⟩
  obtain ⟨hvK, hvol, hae⟩ := hS
  have hD : 0 ≤ X.Dc := Nat.cast_nonneg _
  have hτs := cnd_tauS_pos X C₁ hY
  refine cnd_deep_int X hV (S.measurableSet_Mod hst C₁) ?_ hA₁
  filter_upwards [hae] with x hx hxM
  have hlt : S.tau1 x < cn_tauS X C₁ := not_le.1 hxM
  obtain ⟨a, b, c, d⟩ := hx (lt_of_lt_of_le hlt (cnd_tauS_le_half X (le_trans h1 hC₁) hq hY))
  have h2 := Formalism.HermitianLatticeCounting.Final.S7.deepChainY Cd X.I.n X.qq X.I.f (cn_Y X) (S.tau1 x) (cn_tauS X C₁) (T.theta x)
    |(X.kerD x).re| (T.Bs x) X.Dc (X.I.vol X.μf X.fund) T.volK hCd hq hY (hst.2.2.2.2.2.1 x).1 hlt hD hvK
    ENNReal.toReal_nonneg a b c d hvol
  have h3 := hB X.I.n X.qq X.I.f (cn_Y X) hq hY
  have h4 : cn_tauS X C₁ ^ (12 * X.I.n ^ 2 * X.I.f) ≤ (cn_Y X ^ (-(C₁₀ * (X.qq : ℝ)))) ^ (12 * X.I.n ^ 2 * X.I.f) :=
    pow_le_pow_left₀ hτs.le (cnd_tauS_anti X hC₁ hY) _
  have hYp : 0 ≤ cn_Y X ^ ((16 * (X.qq : ℝ) * Cd + 2 * Cd + 16) * (X.I.n : ℝ) ^ 2 * (X.I.f : ℝ)) :=
    Real.rpow_nonneg (by linarith) _
  calc _ ≤ _ := h2
    _ = X.Dc * (cn_Y X ^ ((16 * (X.qq : ℝ) * Cd + 2 * Cd + 16) * (X.I.n : ℝ) ^ 2 * (X.I.f : ℝ)) *
          cn_tauS X C₁ ^ (12 * X.I.n ^ 2 * X.I.f)) := by ring
    _ ≤ X.Dc * Real.exp (-((X.I.n : ℝ) ^ 2 * (X.I.f : ℝ))) :=
        mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left h4 hYp) h3) hD
end Formalism.MainNotions.LeviCoordinates
