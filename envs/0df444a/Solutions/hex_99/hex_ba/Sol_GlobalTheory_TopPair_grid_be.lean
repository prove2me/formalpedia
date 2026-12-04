-- Prove2me | solution 1 for GlobalTheory.TopPair.grid_be
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:21:23.860655+00:00
-- url     : https://prove2.me/submissions/9d845810-e0cc-41b8-bbda-12b1b66d3079

import Mathlib
import Definitions.hex_98.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParameStatement
import Definitions.hex_41.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_98.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsLastRowArrows
import Theorems.hex_a1.hex_31.Thm_GlobalTheory_TopPair_grid_e
import Theorems.hex_ba.hex_bb.Thm_GlobalTheory_TopPair_grid_b
import Theorems.hex_d1.hex_47.Thm_Formalism_L2_Col_RowPar_gap_be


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
noncomputable section
open GlobalTheory GlobalTheory.TopPair
open GlobalTheory.SignedHC Finset
variable (D : D7) (τ : D.what₂.Tau)
local notation "Γ" => grid D τ
namespace GlobalTheory.TopPair
theorem _root_.solution {l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ D.R.m) : ((D.R.t : ℚ) + 3) / 2 ≤ ((Γ).e l : ℚ) - (Γ).b l := by
  rw [grid_e D τ h1 h2, grid_b D τ h1 h2]
  exact (D.hc τ).gap_be _
end GlobalTheory.TopPair
