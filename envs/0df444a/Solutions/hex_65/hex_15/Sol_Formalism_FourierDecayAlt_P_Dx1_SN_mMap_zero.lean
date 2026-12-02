-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.SN.mMap_zero
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:11:10.632166+00:00
-- url     : https://prove2.me/submissions/6a41e893-4cff-4b82-8343-d1451f4543b0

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.SN
noncomputable section
theorem _root_.solution (k j ρ : ℕ) (hj : j = 0) (Z : Matrix (Fin j) (Fin j) ℂ) (γ : B.Mat k ρ) :
    U.mMap k j ρ Z γ = castM (by omega : ρ = j + ρ) γ  := by
  subst hj
  ext a b
  obtain ⟨p, rfl⟩ := (U.eB k 0 ρ).surjective a
  obtain ⟨q, rfl⟩ := (U.eB k 0 ρ).surjective b
  simp only [U.mMap, U.blk3, castM, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rcases p with (p|p)|p <;> rcases q with (q|q)|q <;> first | exact p.elim0 | exact q.elim0 | skip
  simp [U.eB]

