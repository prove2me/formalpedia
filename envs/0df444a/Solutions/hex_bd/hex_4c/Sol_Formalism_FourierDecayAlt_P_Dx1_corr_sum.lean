-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.corr_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:16:34.851137+00:00
-- url     : https://prove2.me/submissions/5ec18045-4fe8-4fc7-a600-34c24ba9abb0

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_ce.hex_a0.Thm_Formalism_FourierDecayAlt_P_Dx1_corr_zero
import Theorems.hex_cd.hex_29.Thm_Formalism_FourierDecayAlt_P_Dx1_corr_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory Finset NumberField
open scoped ComplexConjugate Matrix ComplexOrder
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1
noncomputable section
open Classical
variable {X : Type} [AddCommGroup X] [Module ℂ X] {Y : Type} [AddCommGroup Y] [Module ℂ Y]
  {A : Type} [Ring A] [Algebra ℂ A]
  (K : Submodule ℂ X) (res : X →ₗ[ℂ] Y) (φ : A →ₐ[ℂ] Module.End ℂ Y)
namespace Formalism.FourierDecayAlt.P.Dx1
theorem _root_.solution {ι : Type} (s : Finset ι) (f : ι → Op X) (a : ι → A)
    (h : ∀ i ∈ s, Corr K res φ (f i) (a i)) : Corr K res φ (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.sum_empty, Finset.sum_empty]
    exact corr_zero K res φ
  · intro i s hi ih h
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact corr_add K res φ (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end Formalism.FourierDecayAlt.P.Dx1
