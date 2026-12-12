-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.pickStep_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T09:42:02.213627+00:00
-- url     : https://prove2.me/submissions/d1076620-3cb0-4183-b13d-7ed1b7bdfeb1

import Definitions.hex_37.hex_55.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickCore
import Definitions.hex_b4.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_Imports
import Definitions.hex_99.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_BinomCombFOnFinset
import Definitions.hex_76.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_VBBMonomialOne
import Definitions.hex_79.hex_55.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SizeStep
import Definitions.hex_90.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_JointEIntList
import Definitions.hex_2e.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_GramExponentArithmetic
import Theorems.hex_26.hex_e4.Thm_Formalism_MainNotions_Proposition5Numerics_pickAt_of
import Theorems.hex_5a.hex_00.Thm_Formalism_MainNotions_G_GLWeightTheory_dvr_fraction_field_char_zero
import Theorems.hex_d9.hex_1d.Thm_Formalism_MainNotions_Proposition5Numerics_digAbs
import Theorems.hex_82.hex_bc.Thm_Formalism_MainNotions_Proposition5Numerics_digFacts
import Theorems.hex_fc.hex_32.Thm_Formalism_MainNotions_Proposition5Numerics_gaAt
import Theorems.hex_d3.hex_9b.Thm_Formalism_MainNotions_Proposition5Numerics_noAt
import Theorems.hex_c8.hex_93.Thm_Formalism_MainNotions_Proposition5Numerics_sizeStep
import Theorems.hex_97.hex_a2.Thm_Formalism_MainNotions_TestSideWords_restJP
import Theorems.hex_ac.hex_af.Thm_Formalism_MainNotions_flipOneThree_admissible_dvr_of_unramified_quadratic_setting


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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (D : Formalism.BasicNotions.D7) : ∃ CDn C₁ : ℝ, 0 < CDn ∧ 0 < C₁ ∧ ∀ C : ℝ, C₁ ≤ C → ∀ CLa : ℝ, PickStep C CDn CLa := by
  obtain ⟨CDn, C₁, h1, h2, hS⟩ := sizeStep
  refine ⟨CDn, C₁, h1, h2, fun C hC CLa => ?_⟩
  intro p W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ j w n' m r hpF _ TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar K
    _ _ hk F nb B hD G hdeg hG0 hG1 hMem
  have S : UniformizedDVR p O := dvrOfStd hD.1
  have hK : CharZero (KK O) := dvr_fraction_field_char_zero hpF.out S
  have hR : AdmissibleDVR p n' O := Formalism.MainNotions.flipOneThree.admissible_dvr_of_unramified_quadratic_setting hD.1
  have hV := hD.2.2.1.2.1
  have hJ1 : 1 ≤ F.J := hV.1
  have : NeZero F.J := ⟨by omega⟩
  have h13 : 13 ≤ p := hD.2.1.1
  have hr2 : 2 ≤ r := hD.2.1.2.1
  obtain ⟨hSz, hB, hcP, _⟩ := hS C hC CLa p W Qq O Kf ι σ j w n' m r TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar K hk F nb
    B hD
  have hd : ∀ s, s ∉ F.TT → dT TT lam0 s = 0 := by
    intro s hs
    rw [hD.2.2.1.1] at hs
    unfold dT
    rw [if_neg hs]
  exact pickAt_of p O S w hD.1.1.w_sq hD.1.2.1 hk F (flatDeg lam0) Y _ _ _ hcP (dT TT lam0) _ hB
    (digFacts F p hpF.out O hk (segmentLetterCount F) L₁ _ hV (by omega) rfl (fun _ => rfl) (dT TT lam0) hd)
    (fun Dt dNo y _ => by
      obtain ⟨ka, e, a1, a2, a3, a4, a5⟩ := restJP D K Dt S hR dNo y
      exact ⟨ka, e, ⟨a1, a3, a4, a5⟩, a2⟩)
    (fun Dt => noAt D p O S w hD.1.1.w_sq (digAbs D p hpF.out (by omega) S) F _ Dt)
    (gaAt D p hpF.out (by omega) S F (segmentLetterCount F)) hSz G hdeg hG0 hG1 hMem
end Formalism.MainNotions.Proposition5Numerics
