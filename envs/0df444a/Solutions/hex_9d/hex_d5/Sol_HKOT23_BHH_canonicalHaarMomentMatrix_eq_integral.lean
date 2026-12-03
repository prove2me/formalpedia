-- Prove2me | solution 1 for HKOT23.BHH.canonicalHaarMomentMatrix_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T21:59:08.166032+00:00
-- url     : https://prove2.me/submissions/2123e728-6b61-4f02-b75b-5525d3830e2e

import Definitions.hex_b9.hex_3c.Def_HKOT23Verified_HKOT23CanonicalHaar
import Definitions.hex_29.hex_ae.Def_HKOT23Verified_HKOT23HaarMomentPositivity
import Definitions.hex_6c.hex_4c.Def_HKOT23Verified_HKOT23PhysicalMomentPlacement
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

namespace HKOT23















theorem unitaryMomentMap_integrable (d k : ℕ)
    (μ : MeasureTheory.Measure (Matrix.unitaryGroup (Fin d) ℂ))
    [MeasureTheory.IsFiniteMeasure μ] : MeasureTheory.Integrable (unitaryMomentMap d k) μ :=
  (unitaryMomentMap_continuous d k).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)



end HKOT23

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
theorem solution (d k : ℕ) :
    HKOT23.BHH.canonicalHaarMomentMatrix d k=
      ∫ U : Matrix.unitaryGroup (Fin d) ℂ,HKOT23.tpeMomentMatrix (k := k) U.val
        ∂QAlgorithms.Schur.unitaryHaar d := by
  letI : IsProbabilityMeasure (QAlgorithms.Schur.unitaryHaar d) := HKOT23.BHH.canonicalHaar_probability d
  let L := HKOT23.BHH.matrixCoordinatesCLM (HKOT23.MomentIndex d k)
  change L (∫ U : Matrix.unitaryGroup (Fin d) ℂ,HKOT23.unitaryMomentMap d k U
    ∂QAlgorithms.Schur.unitaryHaar d)=_
  calc
    _ = ∫ U : Matrix.unitaryGroup (Fin d) ℂ,L (HKOT23.unitaryMomentMap d k U)
        ∂QAlgorithms.Schur.unitaryHaar d :=
      (L.integral_comp_comm (HKOT23.unitaryMomentMap_integrable d k _)).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall
      (fun U => HKOT23.BHH.matrixCoordinatesCLM_apply _))
