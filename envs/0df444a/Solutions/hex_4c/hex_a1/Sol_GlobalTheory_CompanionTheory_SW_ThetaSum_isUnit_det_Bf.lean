-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.ThetaSum.isUnit_det_Bf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:06:38.887276+00:00
-- url     : https://prove2.me/submissions/799e7228-bbbf-49c5-83c7-8e8330183d80

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_d7.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SummableGaussianCoset
import Definitions.hex_e6.hex_ea.Def_ReciprocityTheory_ThetaSummability_TailSumEstimates_LatSumPi
import Definitions.hex_32.hex_7b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaSeriesSummable
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.ThetaSum
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.SW.ThetaSum
theorem _root_.solution (B : Matrix ι ι F) (h : B.det ≠ 0) : IsUnit (Bf B).det := by
  have : (Bf B).det = algebraMap F (A F) B.det := by
    rw [Bf, RingHom.map_det]; rfl
  rw [this]
  exact (isUnit_iff_ne_zero.2 h).map _
end GlobalTheory.CompanionTheory.SW.ThetaSum
