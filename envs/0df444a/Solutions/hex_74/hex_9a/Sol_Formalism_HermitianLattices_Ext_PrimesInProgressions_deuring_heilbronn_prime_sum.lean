-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.PrimesInProgressions.deuring_heilbronn_prime_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:27:24.413194+00:00
-- url     : https://prove2.me/submissions/84460cc2-f265-4064-81eb-7803d0abf02d

import Definitions.hex_6a.hex_84.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTDHPrimeD
import Definitions.hex_76.hex_25.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTDHPrime
import Theorems.hex_0b.hex_8f.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_dhpr_main
import Theorems.hex_c2.hex_18.Thm_Formalism_HermitianLattices_Ext_BoxTail_tail_mertens
import Theorems.hex_25.hex_fe.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_lfunction_one_le_of_siegel_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Complex Classical
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.PrimesInProgressions
open Formalism.HermitianLattices.Ext.LogarithmicIntegralBounds Formalism.ZeroFreeDirichlet
open LSeries ArithmeticFunction DirichletCharacter
namespace Formalism.HermitianLattices.Ext.PrimesInProgressions
theorem _root_.solution : DHPrimeOf := by
  intro hH
  obtain ⟨CH, hCH, hHyp⟩ := hH
  obtain ⟨CD, hCD, hL1⟩ := lfunction_one_le_of_siegel_zero
  obtain ⟨CT, hCT, hMert⟩ := Formalism.HermitianLattices.Ext.BoxTail.tail_mertens
  refine ⟨max (max (30 * CD) (18 * CT + 9)) (110 * CH),
    lt_of_lt_of_le (by linarith : (0 : ℝ) < 18 * CT + 9) (le_max_of_le_left (le_max_right _ _)), ?_⟩
  intro M _ χ₁ β₁ σ k hM h1 hne hz hβ hβ1 hσ hσ2
  exact dhpr_main χ₁ k hM h1 hβ1 hσ hσ2 hCH.le hCD hCT
    (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _)) (le_max_right _ _)
    (hL1 M χ₁ β₁ hne hz hβ hβ1) hMert (fun y x hy hyx => hHyp M χ₁ y x hM h1 hne hy hyx)
end Formalism.HermitianLattices.Ext.PrimesInProgressions
