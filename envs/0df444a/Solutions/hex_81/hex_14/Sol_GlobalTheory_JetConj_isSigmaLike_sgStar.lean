-- Prove2me | solution 1 for GlobalTheory.JetConj.isSigmaLike_sgStar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:28:51.33541+00:00
-- url     : https://prove2.me/submissions/86591fa8-608e-463e-b03c-128ab8df295f

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Definitions.hex_4e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisTaylorSeriesCanonicalOddThetaAllStatement
import Definitions.hex_f5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SecondDerivSigmaProductAtZero
import Definitions.hex_42.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisConjTaylorThetaTranslate
import Theorems.hex_8c.hex_cf.Thm_GlobalTheory_JetConj_exists_basis_of_periodPair
import Theorems.hex_71.hex_9a.Thm_GlobalTheory_LatticeInvariants_invariants_dictionary
import Theorems.hex_aa.hex_ba.Thm_GlobalTheory_OddTheta_sgStar_laws


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Filter Topology PeriodPair
open GlobalTheory GlobalTheory.JetConj
variable {Λ : AddSubgroup ℂ} {L : PeriodPair}
namespace GlobalTheory.JetConj
theorem _root_.solution (h : ∀ z, z ∈ Λ ↔ z ∈ L.lattice) : IsSigmaLike L (sgStar Λ) := by
  obtain ⟨⟨a, b, -, -⟩, c, -, d, -⟩ := GlobalTheory.OddTheta.sgStar_laws Λ (exists_basis_of_periodPair h)
  obtain ⟨-, -, -, -, e, -⟩ := GlobalTheory.LatticeInvariants.invariants_dictionary L Λ h
  refine ⟨a, b, fun z => (c z).trans (h z), fun u v hu hv => ?_⟩
  rw [← h] at hu hv
  rw [← (e u hu).1, ← (e v hv).1]
  exact d u v hu hv
end GlobalTheory.JetConj
