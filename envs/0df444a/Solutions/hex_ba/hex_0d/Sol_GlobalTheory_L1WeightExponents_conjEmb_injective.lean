-- Prove2me | solution 1 for GlobalTheory.L1WeightExponents.conjEmb_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:13:18.453808+00:00
-- url     : https://prove2.me/submissions/5f273745-cc6c-4df9-864c-48ec3837fcb9

import Mathlib
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_33.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValVwProdLe
import Definitions.hex_15.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumAbsExponentLeL1Norm
import Theorems.hex_51.hex_78.Thm_GlobalTheory_L1WeightExponents_conjEmb_conjEmb
import Theorems.hex_e8.hex_9f.Thm_Formalism_L2_Pj_LocFldPf_isAdicComplete
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovHt GlobalTheory.CovTop
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory GlobalTheory.L1WeightExponents
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.L1WeightExponents
theorem _root_.solution : Function.Injective (conjEmb : (E →+* ℂ) → (E →+* ℂ)) := by
  intro a b h
  rw [← conjEmb_conjEmb a, ← conjEmb_conjEmb b, h]
end GlobalTheory.L1WeightExponents
