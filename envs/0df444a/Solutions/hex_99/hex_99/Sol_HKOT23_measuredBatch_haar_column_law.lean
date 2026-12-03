-- Prove2me | solution 1 for HKOT23.measuredBatch_haar_column_law
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:12:28.544832+00:00
-- url     : https://prove2.me/submissions/62cdeb50-50d2-4834-b4b8-561c33d6a27c

import Definitions.hex_83.hex_a7.Def_HKOT23Verified_Def_HKOT23_MeasuredEnsembles
import Definitions.hex_e4.hex_b8.Def_HKOT23Verified_HKOT23HaarReference
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_47.hex_e6.Thm_HKOT23_measuredPairLaw_probability
import Theorems.hex_cf.hex_6a.Thm_HKOT23_measuredPair_haar_column_law
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory

namespace HKOT23

theorem measuredColumn_continuous (d : ℕ) :
    Continuous (fun z : Matrix.unitaryGroup (Fin d) ℂ × Fin d =>
      fun i => z.1.val i z.2) := by
  apply continuous_prod_of_discrete_right.mpr
  intro j
  exact continuous_pi (fun i => (continuous_apply j).comp
    ((continuous_apply i).comp continuous_subtype_val))





end HKOT23

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23
end HKOT23
open HKOT23

theorem solution {d : ℕ} (hd : 0 < d)
    (H : IncoherentPurity.Adaptive.HaarBasis d)
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (m : ℕ) :
    (HKOT23.measuredBatchLaw m (HKOT23.haarReferenceLaw H) u).map
      (fun x : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d =>
        fun t i => (x t).1.val i (x t).2) =
      Measure.pi (fun _ : Fin m => IncoherentPurity.Adaptive.uniformLaw H
        (Matrix.vecMulVec u.ofLp (star u.ofLp))) := by
  let C := fun z : Matrix.unitaryGroup (Fin d) ℂ × Fin d => fun i => z.1.val i z.2
  have hC : Measurable C := (HKOT23.measuredColumn_continuous d).measurable
  letI : IsProbabilityMeasure H.law := H.probability
  letI : IsProbabilityMeasure (HKOT23.haarReferenceLaw H) := HKOT23.transportBorelMeasure_probability H.law
  letI := HKOT23.measuredPairLaw_probability (HKOT23.haarReferenceLaw H) u hu
  letI : IsProbabilityMeasure ((HKOT23.measuredPairLaw (HKOT23.haarReferenceLaw H) u).map C) :=
    Measure.isProbabilityMeasure_map hC.aemeasurable
  change (Measure.pi (fun _ : Fin m => HKOT23.measuredPairLaw (HKOT23.haarReferenceLaw H) u)).map
    (fun x t => C (x t))=_
  rw [Measure.pi_map_pi (fun _ : Fin m => hC.aemeasurable)]
  have he : (HKOT23.measuredPairLaw (HKOT23.haarReferenceLaw H) u).map C =
      IncoherentPurity.Adaptive.uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp)) :=
    HKOT23.measuredPair_haar_column_law hd H u hu
  simp only [he]
