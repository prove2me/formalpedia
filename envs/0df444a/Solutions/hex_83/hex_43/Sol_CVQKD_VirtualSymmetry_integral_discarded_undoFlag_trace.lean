-- Prove2me | solution 1 for CVQKD.VirtualSymmetry.integral_discarded_undoFlag_trace
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:41.939195+00:00
-- url     : https://prove2.me/submissions/e2920256-243d-4d6e-b53b-34a0a202bada

import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
import Definitions.hex_77.hex_2a.Def_CVQKD_VirtualSymmetry_FlagUndo
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section

section
/-! Controlled changes of both continuous honest records, with exact classical
flag blocks. Reference blocks may be correlated with the Gaussian component
and have arbitrary subnormalized masses. No block trace is divided out. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

variable {J E : Type*} [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem integral_undoFlag_trace (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (f : J → Outcome n × Outcome n → HermitianTC E)
    (hf : ∀ j, Integrable (fun z => realTrace (f j z)) (volume.prod volume)) :
    (∫ z, realTrace (undoFlag n U f z) ∂volume.prod volume) =
      ∫ z, realTrace (flaggedField f z) ∂volume.prod volume := by
  simp only [undoFlag_trace, flaggedField_trace]
  have hj (j : J) : Integrable (fun z => realTrace (f j (recordAction n (U j) z)))
      (volume.prod volume) :=
    (recordAction_measurePreserving n (U j)).integrable_comp_of_integrable (hf j)
  rw [integral_finsetSum Finset.univ (fun j _ => hj j),
    integral_finsetSum Finset.univ (fun j _ => hf j)]
  apply Finset.sum_congr rfl
  intro j _
  exact (recordAction_measurePreserving n (U j)).integral_comp' (fun z => realTrace (f j z))
end CVQKD.VirtualSymmetry
end

/-! Controlled changes of both continuous honest records, with exact classical
flag blocks. Reference blocks may be correlated with the Gaussian component
and have arbitrary subnormalized masses. No block trace is divided out. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory
open CVQKD
open CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {J E : Type*} [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem solution (n : ℕ) (U : J → CVQKD.Invariant.ModeUnitary n)
    (f : J → Outcome n × Outcome n → HermitianTC E)
    (hf : ∀ j, Integrable (fun z => realTrace (f j z)) (volume.prod volume)) :
    (∫ z, realTrace (discardFlag (undoFlag n U f z)) ∂volume.prod volume) =
      ∫ z, realTrace (flaggedField f z) ∂volume.prod volume := by
  simp only [discardFlag_trace]
  exact integral_undoFlag_trace n U f hf
