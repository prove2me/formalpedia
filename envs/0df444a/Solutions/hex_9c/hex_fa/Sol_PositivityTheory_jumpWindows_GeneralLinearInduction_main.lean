-- Prove2me | solution 1 for PositivityTheory.jumpWindows.GeneralLinearInduction.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T19:05:25.167522+00:00
-- url     : https://prove2.me/submissions/a5550a6d-5ae3-4a91-938f-9f5ffe39a319

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_0c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodicEqZeroOfFourierCoefficientsZeroStatement
import Definitions.hex_ad.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerCoefficientRationalMirabolicMulStatement
import Definitions.hex_d0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRationalMirabolicMovingRowToLastStatement
import Definitions.hex_e3.hex_a2.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_InductionG11
import Theorems.hex_1f.hex_76.Thm_PositivityTheory_jumpWindows_GeneralLinearInduction_step
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_18.hex_fa.Thm_GlobalTheory_CuspRep_Generic_good_colT
import Theorems.hex_d2.hex_29.Thm_GlobalTheory_IterationConvergence_step
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.GeneralLinearInduction
variable {E : Type} [Field E] [NumberField E] {a : ℕ} {ψ : AddChar (Ad E) ℂ}
namespace PositivityTheory.jumpWindows.GeneralLinearInduction
theorem _root_.solution (hψ : StdPsi ψ) (m : ℕ) : ∀ (f : GA E a → ℂ), (m < a ∨ m = 0) → Good ψ m f →
    ∀ Z : Set (GA E a), (∀ γ, IsMir m γ → ∀ g ∈ Z, ratGL E a γ * g ∈ Z) →
      (∀ g ∈ Z, whit ψ m f g = 0) → ∀ g ∈ Z, f g = 0 := by
  induction m with
  | zero => intro f _ _ Z _ hw; exact hw
  | succ m ih =>
    intro f hm hG Z hZ hw
    have hma : m + 1 < a := by omega
    refine step hψ m f hma hG Z hZ ?_
    refine ih _ (Or.inl (by omega)) (_root_.GlobalTheory.CuspRep.Generic.good_colT hψ hma hG) Z
      (fun γ hγ g hg => hZ γ (fun i k h => hγ i k (by omega)) g hg) ?_
    intro g hg
    exact hw g hg
end PositivityTheory.jumpWindows.GeneralLinearInduction
