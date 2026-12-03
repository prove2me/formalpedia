-- Prove2me | solution 1 for HKOT23.BHH.placedHaarMoment_fixed_iff
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:00:27.924999+00:00
-- url     : https://prove2.me/submissions/d4d62db6-b17b-4281-8874-3dc6c6419d88

import Definitions.hex_b9.hex_3c.Def_HKOT23Verified_HKOT23CanonicalHaar
import Definitions.hex_40.hex_fc.Def_HKOT23Verified_HKOT23HaarMomentProjection
import Definitions.hex_7a.hex_66.Def_HKOT23Verified_HKOT23LocalCircuitFeatures
import Definitions.hex_52.hex_37.Def_HKOT23Verified_HKOT23LocalEmbeddingHom
import Definitions.hex_43.hex_9a.Def_HKOT23Verified_HKOT23LocalStepLaw
import Definitions.hex_42.hex_66.Def_HKOT23Verified_HKOT23PlacedHaarProjection
import Definitions.hex_73.hex_7f.Def_HKOT23Verified_HKOT23TPEContraction
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_b2.hex_0c.Thm_HKOT23_BHH_haar_average_fixed_iff
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1))
    (k : ℕ) (x : EuclideanSpace ℂ (HKOT23.MomentIndex (2^b) k)) :
    HKOT23.BHH.placedHaarMoment hb edge k x=x ↔
      ∀ U : Matrix.unitaryGroup (Fin 4) ℂ,
        HKOT23.unitaryMomentMap (2^b) k (HKOT23.BHH.localEmbeddedUnitary hb edge U) x=x := by
  letI : IsProbabilityMeasure (QAlgorithms.Schur.unitaryHaar 4) := HKOT23.BHH.canonicalHaar_probability 4
  letI : Measure.IsMulLeftInvariant (QAlgorithms.Schur.unitaryHaar 4) := HKOT23.BHH.canonicalHaar_leftInvariant 4
  letI : CompleteSpace (EuclideanSpace ℂ (HKOT23.MomentIndex (2^b) k)) :=
    inferInstanceAs (CompleteSpace (PiLp 2 (fun _ : HKOT23.MomentIndex (2^b) k => ℂ)))
  letI : CompleteSpace (EuclideanSpace ℂ (HKOT23.MomentIndex (2^b) k) →L[ℂ]
      EuclideanSpace ℂ (HKOT23.MomentIndex (2^b) k)) :=
    ContinuousLinearMap.instCompleteSpace (σ := RingHom.id ℂ)
  let T := (HKOT23.BHH.unitaryMomentHom (2^b) k).comp (HKOT23.BHH.localEmbeddingHom hb edge)
  have hi : Integrable T (QAlgorithms.Schur.unitaryHaar 4) :=
    ((HKOT23.unitaryMomentMap_continuous (2^b) k).comp
      (HKOT23.BHH.localEmbeddedUnitary_continuous hb edge)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  exact HKOT23.BHH.haar_average_fixed_iff (QAlgorithms.Schur.unitaryHaar 4) T hi x
