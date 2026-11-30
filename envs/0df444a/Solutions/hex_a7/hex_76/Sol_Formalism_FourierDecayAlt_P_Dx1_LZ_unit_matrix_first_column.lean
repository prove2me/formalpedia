-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.LZ.unit_matrix_first_column
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:52:33.763335+00:00
-- url     : https://prove2.me/submissions/314397dc-d2c6-4169-821b-2658a5df7c33

import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Mathlib.Tactic
set_option maxHeartbeats 1000000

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
theorem _root_.solution (b : S) (m : Fin 2) (u : Wd.Ix S) :
    (Wd.eU b 0 m : Wd.SlopeTestRemainingChoices S ℂ) u Wd.e1 = if m = 0 ∧ u = Wd.e1 then 1 else 0  := by
  unfold Formalism.FourierDecayAlt.Wd.eU
  rw [Matrix.of_apply]
  have key : (u b = 0 ∧ (Formalism.FourierDecayAlt.Wd.e1 : Formalism.FourierDecayAlt.Wd.Ix S) b = m ∧
      ∀ c, c ≠ b → u c = (Formalism.FourierDecayAlt.Wd.e1 : Formalism.FourierDecayAlt.Wd.Ix S) c)
      ↔ (m = 0 ∧ u = Formalism.FourierDecayAlt.Wd.e1) := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h2.symm, funext (fun c => ?_)⟩
      by_cases h : c = b
      · subst h; exact h1
      · exact h3 c h
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, fun _ _ => rfl⟩
  simp only [key]

