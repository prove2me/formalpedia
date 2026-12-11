-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.DdG.real_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:48:41.099455+00:00
-- url     : https://prove2.me/submissions/c2e47cbf-3bf3-4ae5-8011-28e7a468f834

import Definitions.hex_c3.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_RestValBdG
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.Proposition5Numerics.DdG
namespace Formalism.MainNotions.Proposition5Numerics.DdG
theorem _root_.solution {p : ℕ} (hp : 0 < p) (D a b : ℕ) (h : p ^ D * a ≤ b) :
    (a : ℝ) ≤ (b : ℝ) / (p : ℝ) ^ D + (b : ℝ) / (p : ℝ) ^ D / 100 := by
  have hpD : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast hp) D
  have h1 : (a : ℝ) ≤ (b : ℝ) / (p : ℝ) ^ D := by
    rw [le_div_iff₀ hpD, mul_comm]
    exact_mod_cast h
  have h2 : (0 : ℝ) ≤ (b : ℝ) / (p : ℝ) ^ D / 100 := by positivity
  linarith
end Formalism.MainNotions.Proposition5Numerics.DdG
