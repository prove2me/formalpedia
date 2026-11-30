-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.rrk_decExp_tri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:27:10.758737+00:00
-- url     : https://prove2.me/submissions/e739b88a-563c-4a78-9c69-907cb35df92b

import Definitions.hex_48.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfDecayThreshold
import Definitions.hex_56.hex_b4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfTriangleInequality
import Theorems.hex_b2.hex_c9.Thm_Formalism_MainNotions_LeviCoordinates_rrk_decExp_nonneg
import Theorems.hex_b9.hex_a6.Thm_Formalism_MainNotions_LeviCoordinates_rrk_decExp_half
import Theorems.hex_d1.hex_80.Thm_Formalism_MainNotions_BridgeLemma_decay_exponent_monotone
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
open MeasureTheory NumberField Set TopologicalSpace
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
open Formalism.HermitianLatticeCounting.S7 (decExp)
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution {h : ℝ} (hh : 0 ≤ h) (q : ℕ) {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (hle : u ≤ s + t) :
    2 * decExp (h / 8) q u ≤ decExp h q s + decExp h q t := by
  have hmax : s ≤ max s t := le_max_left s t
  have hM : u ≤ 2 * max s t := by
    have := le_max_right s t
    linarith
  have h8 : 0 ≤ h / 8 := div_nonneg hh (by norm_num)
  have h1 : decExp (h / 8) q u ≤ decExp (h / 8) q (2 * max s t) :=
    decay_exponent_monotone h8 q hu hM
  have h2 := rrk_decExp_half hh q (u := 2 * max s t) (by linarith)
  rw [show 2 * max s t / 2 = max s t by ring] at h2
  have hs0 := rrk_decExp_nonneg hh q hs
  have ht0 := rrk_decExp_nonneg hh q ht
  rcases le_total s t with hst | hst
  · rw [max_eq_right hst] at h1 h2
    linarith
  · rw [max_eq_left hst] at h1 h2
    linarith
end Formalism.MainNotions.LeviCoordinates
