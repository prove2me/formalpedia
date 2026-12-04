-- Prove2me | solution 1 for GlobalTheory.TrivWedge.dsig_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T12:10:26.362096+00:00
-- url     : https://prove2.me/submissions/69598cc0-73d9-4575-8069-85e34becc931

import Mathlib
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_f6.hex_b1.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_PieriTensorDecompositionStatement
import Definitions.hex_f8.hex_32.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorDecompositionParametersStatement
import Definitions.hex_99.hex_d8.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DiscreteSeriesParameterUniqueStatement
import Definitions.hex_35.hex_f1.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorDecompositionInjectiveParameters
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_39.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TrivialWedgeDecompositionDiscreteSeriesLargeGaps
import Theorems.hex_f4.hex_f2.Thm_CCRuleCW_exp_mem_UH
import Theorems.hex_73.hex_78.Thm_CCRuleCW_lie_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.TrivWedge
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {R R' : Rep k r}
namespace GlobalTheory.TrivWedge
theorem _root_.solution (U : R.H ≃ₗᵢ[ℂ] R'.H) (hU : ∀ g ∈ GG k r, ∀ x, U (R.σ g x) = R'.σ g (U x))
    {X : Mx k r} (hX : PI.UpqRep.InLieHpk k r X) (v : R.H) :
    PI.UpqRep.dsig (k := k) (r := r) R'.σ X (U v) = U (PI.UpqRep.dsig (k := k) (r := r) R.σ X v) := by
  unfold PI.UpqRep.dsig
  let L : R.H ≃L[ℝ] R'.H := ContinuousLinearEquiv.equivOfInverse
    ((U.toContinuousLinearEquiv : R.H →L[ℂ] R'.H).restrictScalars ℝ)
    ((U.symm.toContinuousLinearEquiv : R'.H →L[ℂ] R.H).restrictScalars ℝ)
    (fun x => U.symm_apply_apply x) (fun x => U.apply_symm_apply x)
  have e : (fun t : ℝ => R'.σ (NormedSpace.exp ((t : ℂ) • X)) (U v)) =
      L ∘ (fun t : ℝ => R.σ (NormedSpace.exp ((t : ℂ) • X)) v) := by
    funext t
    have hm : NormedSpace.exp ((t : ℂ) • X) ∈ GG k r :=
      CCRuleCW.exp_mem_UH _ _ (CCRuleCW.lie_smul _ X hX t)
    show _ = U (R.σ (NormedSpace.exp ((t : ℂ) • X)) v)
    rw [hU _ hm]
  rw [e]
  unfold deriv
  rw [ContinuousLinearEquiv.comp_fderiv]
  rfl
end GlobalTheory.TrivWedge
