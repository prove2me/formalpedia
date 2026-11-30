-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_pt_sum_smul__cca5697fea3e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:38:44.653034+00:00
-- url     : https://prove2.me/submissions/1112f0a8-7e2b-4409-bda5-f1a52a79a06b

import Mathlib
import Definitions.hex_ff.hex_54.Def_GroundTheory_HeightsAndTheta_Theta_UnitaryReduction_UnipotentRadicalPlaces
import Definitions.hex_e7.hex_e1.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_LinearFormEqZeroOfIntegers
import Theorems.hex_ce.hex_ce.Thm_P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_pt_smul__159faebf7988

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.UnitaryReduction
open GroundTheory.Heights₂.Theta.UnitaryReduction.DualHomPf
open NumberField Module FunctionalEquationAlt FunctionalEquationAlt.MetSpace NumberField.InfinitePlace
open scoped InnerProductSpace nonZeroDivisors ComplexConjugate
variable {E : Type} [Field E] [NumberField E]
variable (S : MetSpace E) (τ : InfinitePlace E)
namespace GroundTheory.Heights₂.Theta.UnitaryReduction.DualHomPf
theorem _root_.solution {ι : Type} (s : Finset ι) (c : ι → E) (v : ι → S.V) :
    S.pt τ (∑ i ∈ s, c i • v i) = ∑ i ∈ s, τ.embedding (c i) • S.pt τ (v i) := by
  change (1 : CAt τ.embedding) ⊗ₜ[E] (∑ i ∈ s, c i • v i) = _
  rw [TensorProduct.tmul_sum]
  exact Finset.sum_congr rfl fun i _ => pt_smul' S τ (c i) (v i)
end GroundTheory.Heights₂.Theta.UnitaryReduction.DualHomPf
