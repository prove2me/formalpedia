-- Prove2me | solution 1 for CVQKD.VirtualSymmetry.densityIntegral_recordAction_first
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:30.459378+00:00
-- url     : https://prove2.me/submissions/f0060bbb-6ee1-4c09-b29b-e7f72433bf0e

import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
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

/-- Changing X on each flag preserves the actual continuous Y marginal;
the target may be the complete ambient bounded-operator space. -/
private theorem integral_recordAction_first {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] (n : ℕ) (U : CVQKD.Invariant.ModeUnitary n)
    (f : Outcome n × Outcome n → B) (y : Outcome n) :
    (∫ x, f (recordAction n U (x,y)) ∂volume) =
      ∫ x, f (x, outcomeAction n U y) ∂volume := by
  exact (outcomeAction_measurePreserving n U).integral_comp
    (outcomeAction n U).toHomeomorph.measurableEmbedding
      (fun x => f (x, outcomeAction n U y))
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

theorem solution (n : ℕ) (U : CVQKD.Invariant.ModeUnitary n)
    (f : Outcome n × Outcome n → HermitianTC E) (y : Outcome n) :
    densityIntegral (fun x => f (recordAction n U (x,y))) volume =
      densityIntegral (fun x => f (x, outcomeAction n U y)) volume := by
  have h : ambientIntegral (fun x => f (recordAction n U (x,y))) volume =
      ambientIntegral (fun x => f (x, outcomeAction n U y)) volume :=
    integral_recordAction_first n U (fun z => operator (f z)) y
  simp only [densityIntegral, h]
