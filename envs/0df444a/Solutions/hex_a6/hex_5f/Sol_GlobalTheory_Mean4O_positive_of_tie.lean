-- Prove2me | solution 1 for GlobalTheory.Mean4O.positive_of_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:12:54.328295+00:00
-- url     : https://prove2.me/submissions/214dce08-e9b1-4b73-a063-c612e4a0213c

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_a8.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPolynomialEqZeroOfIsOpen
import Definitions.hex_af.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GapNonnegOfDominant
import Definitions.hex_53.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightsOfParts
import Definitions.hex_71.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizePositiveHeightsOfTie
import Theorems.hex_98.hex_e4.Thm_GlobalTheory_Mean4O_norm_le_of_supAbs_le
import Theorems.hex_56.hex_ba.Thm_GlobalTheory_Mean4O_norm_sh_le
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_ec.hex_b8.Thm_GlobalTheory_Mean4_positive_of_nef


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.Mean4O
namespace GlobalTheory.Mean4O
theorem _root_.solution (D : D7) (V : DivX D) (P : DIV.Align.PrinLev V) (S : HS D) (κ : V.Lev) (hS : HidaSetting D V S κ)
    (hκ : DIV.Align.LevB P κ) (T : Real0 (V.shv S κ)) (A : SlopeTestRemainingChoices (V.shv S κ)) (h1 : NefHodgeTateLattices V P) (h2 : Conclusion2 V P)
    (hF : ∀ c, (T.F c).FamS) (hM : TieM T A) (hN : NefGlue A) : Positive A := by
  refine GlobalTheory.Mean4.positive_of_nef D V P S κ hS hκ h1 h2 A (fun B u s hB => hN B hB u s) fun Λ => ?_
  choose s₀ hs₀ K hK using fun c => hF c (Λ + ‖A.dir‖)
  obtain ⟨s₁, hs₁, hs1, hle⟩ : ∃ s₁ : ℝ, 0 < s₁ ∧ s₁ ≤ 1 ∧ ∀ c, s₁ ≤ s₀ c := by
    have : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s ≤ 1 ∧ ∀ c, s ≤ s₀ c := by
      refine eventually_mem_nhdsWithin.and (Eventually.filter_mono nhdsWithin_le_nhds ?_)
      exact (eventually_le_nhds zero_lt_one).and (eventually_all.2 fun c => eventually_le_nhds (hs₀ c))
    exact this.exists
  refine ⟨s₁, hs₁, fun B hB u s hu hΛ hs hss hdom => ?_⟩
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hn : ‖A.sh u s‖ ≤ Λ + ‖A.dir‖ := by
    have a1 := norm_sh_le A u s hs'.le
    have a2 := norm_le_of_supAbs_le _ u Λ hΛ
    have a3 := mul_le_of_le_one_left (norm_nonneg A.dir) (hss.trans hs1)
    linarith
  have key := fun c σ => hK c (A.sh u s) hdom hn s hs' (hss.trans (hle c)) σ
  exact ((hM B hB u s hu hs).2 hdom fun c σ => (key c σ).1).2.2 fun c σ => (key c σ).2.1
end GlobalTheory.Mean4O
