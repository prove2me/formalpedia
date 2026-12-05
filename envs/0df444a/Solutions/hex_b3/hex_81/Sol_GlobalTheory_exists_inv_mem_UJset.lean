-- Prove2me | solution 1 for GlobalTheory.exists_inv_mem_UJset
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:27:00.306241+00:00
-- url     : https://prove2.me/submissions/0cb0dac2-a262-4083-8f81-998856a9d4dd

import Mathlib
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_52.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompactUnitaryFiniteInvariantSubspaceStatement
import Definitions.hex_4b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HilbertSchurUnitaryIrreducibleScalar
import Definitions.hex_8d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BoundedIntertwinerSchur
import Theorems.hex_49.hex_39.Thm_GlobalTheory_jm_conjTranspose_uj
import Theorems.hex_de.hex_51.Thm_GlobalTheory_jm_mul_self_uj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open GlobalTheory
theorem solution {n : ℕ} {ε : Fin n → Bool} {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : g ∈ UJset ε) : ∃ h ∈ UJset ε, h * g = 1 ∧ g * h = 1 := by
  have hg' : gᴴ * Formalism.REAL.Jm ε * g = Formalism.REAL.Jm ε := hg
  have hJ := jm_mul_self_uj ε
  have hJs := jm_conjTranspose_uj ε
  set J := Formalism.REAL.Jm ε
  have hhg : (J * gᴴ * J) * g = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc gᴴ, hg', hJ]
  have hgh : g * (J * gᴴ * J) = 1 := mul_eq_one_comm.1 hhg
  refine ⟨J * gᴴ * J, ?_, hhg, hgh⟩
  have hgJ : g * J * gᴴ = J := by
    have : g * J * gᴴ * J * J = J := by
      rw [show g * J * gᴴ * J = g * (J * gᴴ * J) by simp only [Matrix.mul_assoc], hgh, Matrix.one_mul]
    rwa [Matrix.mul_assoc (g * J * gᴴ), hJ, Matrix.mul_one] at this
  show (J * gᴴ * J)ᴴ * J * (J * gᴴ * J) = J
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hJs]
  calc J * (g * J) * J * (J * gᴴ * J) = J * (g * J * (J * J) * gᴴ) * J := by
        simp only [Matrix.mul_assoc]
    _ = J := by rw [hJ, Matrix.mul_one, hgJ, hJ, Matrix.one_mul]
