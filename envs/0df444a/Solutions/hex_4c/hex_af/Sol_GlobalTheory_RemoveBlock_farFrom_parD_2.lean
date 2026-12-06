-- Prove2me | solution 2 for GlobalTheory.RemoveBlock.farFrom_parD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:25:29.143468+00:00
-- url     : https://prove2.me/submissions/f618bfe6-faea-4b60-8e9c-15f6871fddb2

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_98.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParameStatement
import Definitions.hex_c5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsRemoveBlockArrow
import Theorems.hex_b2.hex_dc.Thm_GlobalTheory_RemoveBlock_low_below
import Theorems.hex_2c.hex_70.Thm_GlobalTheory_RemoveBlock_low_above
import Theorems.hex_ad.hex_28.Thm_GlobalTheory_RemoveBlock_cloud_above
import Theorems.hex_ed.hex_d0.Thm_GlobalTheory_RemoveBlock_blockM_above
import Theorems.hex_a1.hex_84.Thm_GlobalTheory_RemoveBlock_blockC_above
import Theorems.hex_62.hex_69.Thm_GlobalTheory_SignedHC_GridData_mem_parD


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
namespace GlobalTheory.RemoveBlock
theorem _root_.solution (D : D7) (τ : D.what₂.Tau) (i j : ℕ) (hi : i ≤ D.R.m) (hj : j < D.R.m) :
    FarFrom (-((grid D τ).e (j + 1) : ℚ)) (((D.R.t : ℚ) + 3) / 2) ((grid D τ).parD i j) := by
  intro x hx
  obtain ⟨s, hs⟩ := mem_entries.1 hx
  rcases GridData.mem_parD.1 hs with ⟨h, -⟩ | ⟨l, hl1, hlm, e⟩ | ⟨l, hl1, hlj, h, -⟩ | ⟨l, hl1, hlm, h, -⟩
  · have := cloud_above D τ hj h; rw [abs_of_pos (by linarith [show (0:ℚ) ≤ D.R.t by positivity])]; linarith
  · have hx' : x = -((grid D τ).b l : ℚ) := congrArg Prod.fst e
    have hlm0 : l ≤ D.R.m := hlm
    rw [hx']
    rcases le_or_gt l (j + 1) with h | h
    · have := low_above D τ hj hl1 h
      rw [abs_of_pos (by linarith [show (0:ℚ) ≤ D.R.t by positivity])]; linarith
    · have := low_below D τ hj (l := l) (by omega) hlm0
      rw [abs_of_neg (by linarith [show (0:ℚ) ≤ D.R.t by positivity])]; linarith
  · have := blockM_above D τ hj hl1 hlj h; rw [abs_of_pos (by linarith [show (0:ℚ) ≤ D.R.t by positivity])]; linarith
  · have := blockC_above D τ hj (by omega) hlm h
    rw [abs_of_pos (by linarith [show (0:ℚ) ≤ D.R.t by positivity])]; linarith
end GlobalTheory.RemoveBlock
