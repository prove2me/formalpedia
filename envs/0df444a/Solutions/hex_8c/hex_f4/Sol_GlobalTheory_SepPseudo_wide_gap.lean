-- Prove2me | solution 1 for GlobalTheory.SepPseudo.wide_gap
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:12:38.239068+00:00
-- url     : https://prove2.me/submissions/8fa01537-1b07-4639-9ac6-d1ef348a0b93

import Mathlib
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Definitions.hex_b0.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PseudocoefficientTraceInfinitesimalStatement
import Definitions.hex_95.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryFactorKernelStatement
import Definitions.hex_fc.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitesimalCharacterDifferenceStatement
import Definitions.hex_6d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitesimalCharacterFactorStatement
import Definitions.hex_24.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PositiveInducedModuleShiftStatement
import Definitions.hex_55.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryFactorEquivalenceStatement
import Definitions.hex_28.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IrreducibleKStableFiniteSubspaceStatement
import Definitions.hex_45.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PseudocoefficientSeparationOfHarishChandra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism.REAL (UJ)
open Formalism.MainNotions.S (IsURepOn IsIrredOn UJset)
open GlobalTheory.Dec (HasInfChar UEquiv)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep IsUnitEquiv)
open GlobalTheory.OpTrace (HasTrace repOp)
open GlobalTheory.RealInd (IsIrrAdm groupRep IndModule)
open GlobalTheory.IndefiniteRowSideFullHecke.PseudoCoefficientSeparation (HasWideGaps)
open GlobalTheory GlobalTheory.SepPseudo
theorem solution {r : ℕ} {lam : Fin r → ℤ} (h : HasWideGaps lam) {i j : Fin r} (hij : i < j) :
    (r : ℤ) ≤ lam i - lam j := by
  have hij' : (i : ℕ) < j := hij
  have hk : (i : ℕ) + 1 < r := by omega
  have h1 := h.2 i ⟨(i : ℕ) + 1, hk⟩ rfl
  have h2 : lam j ≤ lam ⟨(i : ℕ) + 1, hk⟩ := h.1.antitone (by rw [Fin.le_def]; simp; omega)
  linarith
