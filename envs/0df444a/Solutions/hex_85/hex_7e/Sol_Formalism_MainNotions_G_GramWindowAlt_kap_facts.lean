-- Prove2me | solution 1 for Formalism.MainNotions.G.GramWindowAlt.kap_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T13:11:03.887232+00:00
-- url     : https://prove2.me/submissions/f020154d-3b8a-4cbe-8a23-b83e953c63b7

import Definitions.hex_e2.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_FirstCoefficientLeDiv
import Definitions.hex_e6.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_InitialPointNumericBound
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.MainNotions.G.SymmetricFormBlocks
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}
private theorem twentyfive_le_p_of_segFacts (hS : SegFacts C0 CE1 CE2 X) : (25 : ℝ) ≤ X.L.p := by
  have hm4 : (4 : ℝ) ≤ X.L.m := by exact_mod_cast hS.hF.m4
  nlinarith [hS.hF.p_ge]
private theorem one_le_lgA_of_segFacts (hS : SegFacts C0 CE1 CE2 X) : 1 ≤ lgA X.p X.L.a X.r := by
  have hp25 := twentyfive_le_p_of_segFacts hS
  have hp1 : (1 : ℝ) < X.p := by
    show (1 : ℝ) < X.L.p
    linarith
  have ha1 : (1 : ℝ) ≤ X.L.a := hS.hF.a1
  have hr0 : (0 : ℝ) ≤ X.r := Nat.cast_nonneg _
  unfold lgA
  have : 0 ≤ Real.logb X.p (8 * X.L.a + X.r) := Real.logb_nonneg hp1 (by linarith)
  linarith
end Formalism.MainNotions.G.GramWindowAlt
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.MainNotions.G.SymmetricFormBlocks
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}
namespace Formalism.MainNotions.G.GramWindowAlt
theorem _root_.solution (hS : SegFacts C0 CE1 CE2 X) (CM : ℝ) (hCM : 1 ≤ CM) :
    lgA X.p X.L.a X.r ≤ kapS X ∧ 0 < kapS X ∧ kapS X ≤ D1r C0 CE1 CE2 X CM := by
  have hF := hS.hF
  have hlam1 := one_le_lgA_of_segFacts hS
  have hr4 : (4 : ℝ) ≤ X.r := by exact_mod_cast hF.m4
  have hs0 : (0 : ℝ) ≤ X.s := Nat.cast_nonneg _
  have hc : 1 ≤ 3 * ((X.s : ℝ) + 2) * (X.r : ℝ) ^ 2 := by nlinarith
  have hk : lgA X.p X.L.a X.r ≤ kapS X := by
    unfold kapS
    nlinarith
  have hk0 : 0 < kapS X := by linarith
  refine ⟨hk, hk0, ?_⟩
  unfold D1r
  have ht0 : (0 : ℝ) ≤ ((X.S C0 CE1 CE2).t : ℝ) := Nat.cast_nonneg _
  have hY := hS.Y1
  have h1 : 0 ≤ X.L.Y * kapS X + CM * kapS X := by
    nlinarith [mul_pos (by linarith : (0 : ℝ) < X.L.Y) hk0, mul_pos (by linarith : (0 : ℝ) < CM) hk0]
  nlinarith [mul_nonneg ht0 h1, mul_le_mul_of_nonneg_right hCM hk0.le]
end Formalism.MainNotions.G.GramWindowAlt
