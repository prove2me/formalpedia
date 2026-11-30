-- Prove2me | solution 1 for GlobalTheory.SgInf.TruncNorm.aesm_of_continuousOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:16:30.959128+00:00
-- url     : https://prove2.me/submissions/27640ae5-9aa8-4070-aaf3-1bb3f12f2852

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_92.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFunctionalTwoSided
import Theorems.hex_75.hex_fd.Thm_GlobalTheory_SgInf_TruncNorm_ae_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.TruncNorm
variable {k r : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.SgInf.TruncNorm
theorem _root_.solution {X : Type*} [NormedAddCommGroup X] {S : Set (Mat k r)}
    (hS : IsClosedSub k r S) {μ : Measure (Mt k r)} (hμ : IsHaarOn S μ) {F : Mat k r → X}
    (hF : ContinuousOn F S) : AEStronglyMeasurable (fun s : Mt k r => F (Matrix.of s)) μ := by
  have hcl : IsClosed (X := Mt k r) S := hS.2.1
  have hF' : ContinuousOn (X := Mt k r) (fun s : Mt k r => F (Matrix.of s)) S := hF
  have := hF'.aestronglyMeasurable (μ := μ) hcl.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem (ae_mem hμ)] at this
end GlobalTheory.SgInf.TruncNorm
