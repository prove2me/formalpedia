-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.Dx1.LZ.unit_matrix_first_column
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:11:14.552036+00:00
-- url     : https://prove2.me/submissions/aa7c3c0e-883a-4161-ac90-8418c1396b9e

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_c9.hex_39.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_eU_apply
import Theorems.hex_76.hex_51.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_orderedCechToCatCochainsOne_apply_valueAtSubset
import Theorems.hex_e7.hex_a8.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_eq_first_index_iff
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
open scoped ComplexConjugate Matrix
open Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.LZ
noncomputable section
variable {X : Type} [AddCommGroup X] [Module ℂ X]
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.Dx1.LZ
theorem _root_.solution (b : S) (m : Fin 2) (u : Wd.Ix S) :
    (Wd.eU b 0 m : Wd.SlopeTestRemainingChoices S ℂ) u Wd.e1 = if m = 0 ∧ u = Wd.e1 then 1 else 0 := by
  rw [eU_apply]
  have key : (u b = 0 ∧ (Wd.e1 : Wd.Ix S) b = m ∧ ∀ c, c ≠ b → u c = (Wd.e1 : Wd.Ix S) c) ↔ (m = 0 ∧ u = Wd.e1) := by
    rw [← eq_first_index_iff u b, orderedCechToCatCochainsOne_apply_valueAtSubset]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2.symm, h1, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, h1.symm, h3⟩
  exact if_congr key rfl rfl
end Formalism.FourierDecayAlt.P.Dx1.LZ
