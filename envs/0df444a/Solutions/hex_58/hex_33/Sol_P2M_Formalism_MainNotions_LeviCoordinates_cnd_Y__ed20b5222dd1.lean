-- Prove2me | solution 1 for P2M_Formalism_MainNotions_LeviCoordinates_cnd_Y__ed20b5222dd1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:11:55.669572+00:00
-- url     : https://prove2.me/submissions/ddafb1b3-f682-4fc0-9c3a-c6e02bbffaec

import Definitions.hex_f3.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndDiamOfKnown
import Definitions.hex_38.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndDiamOfProved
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
open Formalism.HermitianLatticeCounting.S7 (P0 b1 Ydat)
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (n f : ℕ) (rd g b : ℝ) (hn : 1 ≤ n) (hf : 1 ≤ f) (hrd : 1 ≤ rd) (hg : 1 ≤ g) (hb : 2 ≤ b) :
    Ydat n f rd g b ≤ Ydat n f rd (g * (n : ℝ) ^ 4 * (f : ℝ) ^ 2) b ∧
      Ydat n f rd (g * (n : ℝ) ^ 4 * (f : ℝ) ^ 2) b ≤ Ydat n f rd g b ^ 7 := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hfR : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
  have hb1 : (1 : ℝ) ≤ b := by linarith
  have hY0 : 0 ≤ Ydat n f rd g b := by
    unfold Formalism.HermitianLatticeCounting.S7.Ydat
    positivity
  have hnY : (n : ℝ) ≤ Ydat n f rd g b := by
    unfold Formalism.HermitianLatticeCounting.S7.Ydat
    calc (n : ℝ) = (n : ℝ) * 1 * 1 * 1 * 1 := by ring
      _ ≤ (n : ℝ) * f * rd * g * b := by gcongr
  have hfY : (f : ℝ) ≤ Ydat n f rd g b := by
    unfold Formalism.HermitianLatticeCounting.S7.Ydat
    calc (f : ℝ) = 1 * (f : ℝ) * 1 * 1 * 1 := by ring
      _ ≤ (n : ℝ) * f * rd * g * b := by gcongr
  have he : Ydat n f rd (g * (n : ℝ) ^ 4 * (f : ℝ) ^ 2) b = Ydat n f rd g b * ((n : ℝ) ^ 4 * (f : ℝ) ^ 2) := by
    unfold Formalism.HermitianLatticeCounting.S7.Ydat
    ring
  rw [he]
  constructor
  · have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 4 * (f : ℝ) ^ 2 := by
      have a1 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ hnR
      have a2 : (1 : ℝ) ≤ (f : ℝ) ^ 2 := one_le_pow₀ hfR
      nlinarith
    nlinarith
  · calc Ydat n f rd g b * ((n : ℝ) ^ 4 * (f : ℝ) ^ 2)
        ≤ Ydat n f rd g b * (Ydat n f rd g b ^ 4 * Ydat n f rd g b ^ 2) := by gcongr
      _ = Ydat n f rd g b ^ 7 := by ring
end Formalism.MainNotions.LeviCoordinates
