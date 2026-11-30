-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cnd_far_deep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:34:32.782133+00:00
-- url     : https://prove2.me/submissions/3576ac1c-be91-49d6-8474-61ba12b5b2ed

import Definitions.hex_ee.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndHsLeDist
import Definitions.hex_38.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndDiamOfProved
import Definitions.hex_f3.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDAll
import Theorems.hex_9b.hex_9d.Thm_Formalism_MainNotions_LeviCoordinates_cnd_deepP
import Theorems.hex_7b.hex_51.Thm_Formalism_MainNotions_LeviCoordinates_cnd_far
import Theorems.hex_ee.hex_57.Thm_Formalism_MainNotions_LeviCoordinates_cnd_pack
import Theorems.hex_98.hex_59.Thm_Formalism_MainNotions_LeviCoordinates_cnd_two_le_Y
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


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
theorem _root_.solution (C Cq : ℝ) (hC : 1 ≤ C) (hCq : 0 ≤ Cq) (hCC : 16 * Cq ≤ C) :
    ∃ C₁₀ : ℝ, 1 ≤ C₁₀ ∧ ∀ C₁ ≥ C₁₀, ∀ (X : CData) (S : CSize X) (volK : ℝ) (n₀ : ℕ) (A : ℝ), 1 ≤ n₀ → X.HypB n₀ A →
      1 ≤ X.qq → X.FinVol → S.Strata → S.SepStep → S.DeepStepsQ volK C Cq →
      X.FarCount (X.Acnt C₁) (2 * (X.I.n : ℝ) ^ 2) (S.Mod C₁) ∧ ∀ A₁ : ℝ, 1 ≤ A₁ → X.DeepInt A₁ (S.Mod C₁) := by
  obtain ⟨C₁₀, h1, h⟩ := cnd_deepP C Cq hC hCq hCC
  refine ⟨C₁₀, h1, fun C₁ hC₁ X S volK n₀ A hn₀ hX hq hV hst hsep hS => ⟨?_, ?_⟩⟩
  · have hn : 1 ≤ X.I.n := le_trans hn₀ hX.1.1
    exact cnd_far S C₁ hn (cnd_two_le_Y X hn₀ hX) hst (cnd_pack S hn hst hsep)
  · exact h C₁ hC₁ X S volK n₀ A hn₀ hX hq hV hst hS
end Formalism.MainNotions.LeviCoordinates
