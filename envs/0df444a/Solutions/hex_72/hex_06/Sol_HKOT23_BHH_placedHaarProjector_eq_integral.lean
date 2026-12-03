-- Prove2me | solution 1 for HKOT23.BHH.placedHaarProjector_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:00:28.851753+00:00
-- url     : https://prove2.me/submissions/dd3ae4fc-2df3-4f03-ae22-9ed84f1fded4

import Definitions.hex_b9.hex_3c.Def_HKOT23Verified_HKOT23CanonicalHaar
import Definitions.hex_7a.hex_66.Def_HKOT23Verified_HKOT23LocalCircuitFeatures
import Definitions.hex_43.hex_9a.Def_HKOT23Verified_HKOT23LocalStepLaw
import Definitions.hex_6c.hex_4c.Def_HKOT23Verified_HKOT23PhysicalMomentPlacement
import Definitions.hex_42.hex_66.Def_HKOT23Verified_HKOT23PlacedHaarProjection
import Definitions.hex_73.hex_7f.Def_HKOT23Verified_HKOT23TPEContraction
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace HKOT23.BHH



theorem matrixCoordinatesCLM_apply {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) :
    matrixCoordinatesCLM I ((Matrix.toEuclideanCLM (𝕜 := ℂ)) A)=A :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm_apply_apply A



















end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory QAlgorithms QuantumLTF.Membership

namespace HKOT23.BHH





theorem placedMoment_integrable {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1)) (k : ℕ) :
    Integrable (fun U : Matrix.unitaryGroup (Fin 4) ℂ =>
      HKOT23.unitaryMomentMap (2^b) k (localEmbeddedUnitary hb edge U))
      (QAlgorithms.Schur.unitaryHaar 4) := by
  letI : IsProbabilityMeasure (QAlgorithms.Schur.unitaryHaar 4) := canonicalHaar_probability 4
  exact ((HKOT23.unitaryMomentMap_continuous (2^b) k).comp
    (localEmbeddedUnitary_continuous hb edge)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)







end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
theorem solution {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1)) (k : ℕ) :
    HKOT23.BHH.placedHaarProjector hb edge k=
      ∫ U : Matrix.unitaryGroup (Fin 4) ℂ,
        HKOT23.tpeMomentMatrix (k := k) (HKOT23.BHH.localEmbeddedUnitary hb edge U).val
          ∂QAlgorithms.Schur.unitaryHaar 4 := by
  let L := HKOT23.BHH.matrixCoordinatesCLM (HKOT23.MomentIndex (2^b) k)
  change L (∫ U : Matrix.unitaryGroup (Fin 4) ℂ,
    HKOT23.unitaryMomentMap (2^b) k (HKOT23.BHH.localEmbeddedUnitary hb edge U)
      ∂QAlgorithms.Schur.unitaryHaar 4)=_
  calc
    _ = ∫ U : Matrix.unitaryGroup (Fin 4) ℂ,
        L (HKOT23.unitaryMomentMap (2^b) k (HKOT23.BHH.localEmbeddedUnitary hb edge U))
          ∂QAlgorithms.Schur.unitaryHaar 4 :=
      (L.integral_comp_comm (HKOT23.BHH.placedMoment_integrable hb edge k)).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall
      (fun U => HKOT23.BHH.matrixCoordinatesCLM_apply _))
