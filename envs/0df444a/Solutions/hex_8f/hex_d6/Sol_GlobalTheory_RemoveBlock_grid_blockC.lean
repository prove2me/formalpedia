-- Prove2me | solution 1 for GlobalTheory.RemoveBlock.grid_blockC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:47:01.200553+00:00
-- url     : https://prove2.me/submissions/39ffd6ad-dad5-4dc7-a90e-8075093e23d6

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_98.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParameStatement
import Definitions.hex_c5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsRemoveBlockArrow
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_28.hex_ed.Thm_GlobalTheory_Grid_grid_nearMid
import Theorems.hex_3b.hex_78.Thm_GlobalTheory_Grid_isLeast_gap
import Theorems.hex_25.hex_1b.Thm_GlobalTheory_SignedHC_GridData_mid_eq
import Theorems.hex_f1.hex_0e.Thm_GlobalTheory_SignedHC_abs_sub_le_of_mem_block


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.RemoveBlock
open GlobalTheory.SignedHC
variable (D : D7) (τ : D.what₂.Tau)
namespace GlobalTheory.RemoveBlock
theorem _root_.solution {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ D.R.m) {x : ℚ} (hx : x ∈ (grid D τ).blockC i) :
    ((grid D τ).v 2 : ℚ) + 2 * (bigN D : ℚ) ^ 3 + sLen D < x := by
  have hb := GlobalTheory.SignedHC.abs_sub_le_of_mem_block hx
  have hn := (grid_nearMid D τ) i (Finset.mem_Icc.2 ⟨h1, h2⟩)
  rw [GridData.mid_eq _ h1] at hn
  have hg := (isLeast_gap D).1.2.1
  have hg' : 2 * (bigN D : ℚ) ^ 3 + 2 * sLen D + 2 < gap D := by exact_mod_cast hg
  have ha : (grid D τ).a i = (grid D τ).v 2 + 1 / 2 + ((D.R.m : ℚ) + 1 - i) * (gap D) := rfl
  have hi : (1 : ℚ) ≤ (D.R.m : ℚ) + 1 - i := by
    have : (i : ℚ) ≤ D.R.m := by exact_mod_cast h2
    linarith
  have hg0 : (0 : ℚ) ≤ gap D := by positivity
  have hs : ((grid D τ).s : ℚ) = sLen D := rfl
  have hga : ((grid D τ).ga : ℚ) = gap D := rfl
  rw [abs_le] at hb hn
  rw [hs] at hb
  rw [hga] at hn
  nlinarith
end GlobalTheory.RemoveBlock
