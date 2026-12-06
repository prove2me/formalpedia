-- Prove2me | solution 2 for GlobalTheory.GridParDCount.parD_regular_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T22:27:31.915379+00:00
-- url     : https://prove2.me/submissions/93d3d41a-103c-49cb-9daa-3348ac719fdf

import Mathlib
import Definitions.hex_11.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NodeYPredEqChainVertexAtRowZeroLast
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_ba.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridMinimalGapEqChiGridGapGammaOne
import Definitions.hex_b0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridParameterRegularCardEqRankFormula
import Theorems.hex_9e.hex_89.Thm_GlobalTheory_GridParDCount_card_parD
import Theorems.hex_7a.hex_94.Thm_GlobalTheory_GridParDCount_isRegular_parD
import Theorems.hex_11.hex_07.Thm_GlobalTheory_GridParDCount_grid_eq_num
import Theorems.hex_ad.hex_b7.Thm_GlobalTheory_FunObj_card_parD
import Theorems.hex_b1.hex_5b.Thm_GlobalTheory_FunObj_isRegular_parD


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.IndefR Formalism.IndefR.Links
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Finset
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GridParDCount
variable (D : D7) (C : ℝ) (τ : D.what₂.Tau)
local notation "Γ" => num D C τ
namespace GlobalTheory.GridParDCount
theorem _root_.solution : ∀ (D : D7), HostHyp D → ∀ (τ : D.what₂.Tau) (i j : ℕ), 1 ≤ i → i ≤ D.R.m → j ≤ D.R.m →
    GlobalTheory.SignedHC.IsRegular ((GlobalTheory.Grid.grid D τ).parD i j) ∧ ((GlobalTheory.Grid.grid D τ).parD i j).card = GlobalTheory.Grid.rkV D i j := by
  intro D _ τ i j _ hi hj
  rw [grid_eq_num D τ]
  exact ⟨isRegular_parD D 1 τ hi hj, card_parD D 1 τ hi hj⟩
end GlobalTheory.GridParDCount
