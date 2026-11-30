-- Prove2me | solution 1 for GlobalTheory.TwoTorsionPt.exists_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:21:48.606031+00:00
-- url     : https://prove2.me/submissions/98629566-0ebe-4984-bf42-975543a38803

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_fa.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaComplexConjugationCompatibleStatement
import Definitions.hex_67.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLatticeStatement
import Definitions.hex_7d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutesStatement
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatumStatement
import Definitions.hex_a7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTwoTorsionCMPointAllConjugates
import Theorems.hex_64.hex_fb.Thm_GlobalTheory_TwoTorsionPt_exists_lamOf
import Theorems.hex_c7.hex_e4.Thm_GlobalTheory_TwoTorsionPt_exists_bar
import Theorems.hex_97.hex_17.Thm_GlobalTheory_TwoTorsionPt_exists_extension
import Theorems.hex_ac.hex_e2.Thm_GlobalTheory_T_cmTheta_complexConjugation_compatible
import Theorems.hex_ac.hex_f4.Thm_GlobalTheory_T_conjugate_curveDatum_lattice_isCurveLattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.TwoTorsionPt
namespace GlobalTheory.TwoTorsionPt
theorem _root_.solution : ∀ D : D7, t0Ex D := by
  intro D cc δ hc
  refine ⟨exists_lamOf hc, ?_⟩
  intro M ρ h2 h3
  obtain ⟨M', ρ', halg, hext⟩ := exists_extension M ρ
  have hl : lamConj M ρ (lamOf D cc δ) = lamConj M' ρ' (lamOf D cc δ) := by
    unfold lamConj
    rw [(hext _ h2).2, (hext _ h3).2]
  rw [hl]
  have hD : DataIn D (tor0 D cc δ) M' := by
    refine ⟨fun τ x => halg _ ?_, (hext _ h2).1, (hext _ h3).1⟩
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom (embT D τ).toRatAlgHom
  obtain ⟨hfix, hbar, -⟩ := GlobalTheory.T.cmTheta_complexConjugation_compatible D cc δ hc M' ρ' hD
  rcases hfix with hfix | hfix
  · obtain ⟨cc', δ', hc', -, e⟩ := GlobalTheory.T.conjugate_curveDatum_lattice_isCurveLattice D cc δ hc M' ρ' hfix hD.2.1 hD.2.2 1 one_pos
    rw [e]
    exact exists_lamOf hc'
  · obtain ⟨cc', δ', hc', -, e⟩ :=
      GlobalTheory.T.conjugate_curveDatum_lattice_isCurveLattice D cc δ hc M' (rhoBar M' ρ') hfix hD.2.1 hD.2.2 1 one_pos
    refine exists_bar hc' _ ?_
    rw [← e]
    exact (congrArg Tor.abelian₂ hbar).symm
end GlobalTheory.TwoTorsionPt
