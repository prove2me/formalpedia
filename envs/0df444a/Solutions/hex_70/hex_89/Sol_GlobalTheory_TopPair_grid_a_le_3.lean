-- Prove2me | solution 3 for GlobalTheory.TopPair.grid_a_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T03:17:58.342747+00:00
-- url     : https://prove2.me/submissions/dfc9d3f4-7e90-44bc-96d4-024629c7bef1

import Mathlib
import Definitions.hex_98.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParameStatement
import Definitions.hex_41.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_98.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsLastRowArrows
import Theorems.hex_7d.hex_99.Thm_GlobalTheory_ColParam_a_le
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
theorem _root_.solution {i j : ℕ} (h : i ≤ j) : (Γ).a j ≤ (Γ).a i := by
  first
  | exact (GlobalTheory.ColParam.a_le h)
  | (intros; exact (GlobalTheory.ColParam.a_le h))
  | (apply GlobalTheory.ColParam.a_le <;> first | assumption | infer_instance)
