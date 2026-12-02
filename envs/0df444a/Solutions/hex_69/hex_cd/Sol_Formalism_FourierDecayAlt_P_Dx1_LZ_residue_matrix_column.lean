-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.LZ.residue_matrix_column
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:06:43.377558+00:00
-- url     : https://prove2.me/submissions/e994912e-2609-4751-9267-d34b6e1c0374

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
theorem _root_.solution (b : S) {D : ℂ} (hD : D ≠ 1) (m : Fin 2) (u : Wd.Ix S) :
    (Wd.Rh0 b D : Wd.M2 (Wd.SlopeTestRemainingChoices S ℂ)) m 0 u Wd.e1 = if m = 0 ∧ u = Wd.e1 then 1 else 0  := by
  have hd1 : D - 1 ≠ 0 := sub_ne_zero.2 hD
  simp only [Wd.Rh0, Wd.P0, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply]
  by_cases hm : m = 0
  · subst hm
    simp only [Wd.eU, Matrix.of_apply, Matrix.one_apply]
    by_cases hx : u = Wd.e1
    · subst hx; simp [Wd.e1]; field_simp
    · have : ¬ (u b = 0 ∧ (Wd.e1 : Wd.Ix S) b = 0 ∧ ∀ c, c ≠ b → u c = Wd.e1 c) := by
        rintro ⟨h1, _, h3⟩
        apply hx
        funext c
        by_cases hc : c = b
        · subst hc; simpa [Wd.e1] using h1
        · exact h3 c hc
      simp [hx, this]
  · simp [Wd.eU, hm, Wd.e1]
    right
    have hn : ¬ (u b = 0 ∧ (0 : Fin 2) = m ∧ ∀ b_1 : S, ¬b_1 = b → u b_1 = 0) := fun h => hm h.2.1.symm
    simp [hn]

