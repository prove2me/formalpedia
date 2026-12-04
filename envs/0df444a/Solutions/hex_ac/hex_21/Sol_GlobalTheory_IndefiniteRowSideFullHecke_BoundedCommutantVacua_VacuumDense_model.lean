-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.BoundedCommutantVacua.VacuumDense.model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:11:56.03348+00:00
-- url     : https://prove2.me/submissions/65a167e9-8873-4080-9637-6d2dbd19527c

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_47.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCharFamIsVacVec
import Definitions.hex_ef.hex_f7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_BoundedCommutantVacua
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_69.hex_d7.Thm_GlobalTheory_Chain_VacVec_cart_isCartanInv
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory NumberField
open GlobalTheory.Size (l2O)
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BoundedCommutantVacua
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {V W : HSp D} {μ : Measure (WO V W)} {𝓕 : Set (WO V W)} {θ : InfFam D}
namespace GlobalTheory.IndefiniteRowSideFullHecke.BoundedCommutantVacua
namespace VacuumDense
theorem _root_.solution (h : VacuumDense ψ V W μ 𝓕) : VacuumDenseModel ψ V W μ 𝓕 :=
  fun θ hθ _ _ M M' f hf g hg =>
    h θ hθ (cart M) (cart M') (GlobalTheory.Chain.VacVec.cart_isCartanInv M) (GlobalTheory.Chain.VacVec.cart_isCartanInv M') f
      ⟨hf.theta, hf.vac⟩ hf.ne g ⟨hg.theta, hg.vac⟩
end VacuumDense
end GlobalTheory.IndefiniteRowSideFullHecke.BoundedCommutantVacua
