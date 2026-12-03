-- Prove2me | solution 1 for HKOT23.BHH.pureHaar_tensor_trace_one
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:05:39.722447+00:00
-- url     : https://prove2.me/submissions/8d919f8d-a5d4-4286-b224-5e31f1699721

import Definitions.hex_f6.hex_bf.Def_HKOT23Verified_HKOT23BHHTracePermutationSum
import Definitions.hex_5f.hex_33.Def_HKOT23Verified_HKOT23HaarSymmetricNormalizer
import Definitions.hex_0d.hex_bb.Def_HKOT23Verified_HKOT23PureHaarSupport
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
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
import Theorems.hex_a9.hex_00.Thm_HKOT23_GKKT_pureHaar_unit_support
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
attribute [local instance] HKOT23.GKKT.pureHaarSourceMeasurable
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis pureHaar outer tensorPower permutationOp)



theorem pureHaar_probability {d : ℕ} (hd : 0 < d) (H : HaarBasis d) :
    IsProbabilityMeasure (pureHaar H) := by
  letI : IsProbabilityMeasure H.law := H.probability
  have hc : Continuous (fun U : IncoherentPurity.Adaptive.Unitary d =>
      fun i => U.val i ⟨0,hd⟩) :=
    continuous_pi (fun i => (continuous_apply (⟨0,hd⟩ : Fin d)).comp
      ((continuous_apply i).comp continuous_subtype_val))
  rw [pureHaar,dif_pos hd]
  apply Measure.isProbabilityMeasure_map
  exact hc.measurable.aemeasurable



end HKOT23.BHH

end
section
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.GKKT

theorem pureDensity_trace {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) (hz : ‖z‖=1) :
    Matrix.trace (Matrix.vecMulVec z.ofLp (star z.ofLp))=1 := by
  rw [Matrix.trace_vecMulVec]
  change inner ℂ z z=1
  rw [inner_self_eq_norm_sq_to_K,hz]
  norm_num











end HKOT23.GKKT

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (HaarBasis pureHaar)






/-- Continuous observables are integrable under the pure-state Haar law,
since the law is the image of the compact unitary group. -/
theorem integrable_pureHaar_continuous {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : (Fin d → ℂ) → E} (hf : Continuous f) : Integrable f (pureHaar H) := by
  letI : IsProbabilityMeasure H.law := H.probability
  have hc : Continuous (fun U : IncoherentPurity.Adaptive.Unitary d =>
    fun i => U.val i ⟨0,hd⟩) := by
    exact continuous_pi (fun i => (continuous_apply (⟨0,hd⟩ : Fin d)).comp
      ((continuous_apply i).comp continuous_subtype_val))
  rw [pureHaar,dif_pos hd]
  apply (integrable_map_measure (μ := H.law) hf.aestronglyMeasurable hc.measurable.aemeasurable).mpr
  exact (hf.comp hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end HKOT23.GKKT

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis pureHaar outer tensorPower permutationOp)





theorem pureHaar_tensor_integrable {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (r : ℕ) (i j : Fin r → Fin d) :
    Integrable (fun v => tensorPower (outer v) r i j) (pureHaar H) := by
  apply GKKT.integrable_pureHaar_continuous hd H
  unfold tensorPower outer
  fun_prop









end HKOT23.BHH

end
section
set_option autoImplicit false
open scoped ComplexOrder

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (tensorPower)



theorem tensorPower_trace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (r : ℕ) :
    Matrix.trace (tensorPower A r)=(Matrix.trace A)^r := by
  classical
  exact (Fintype.sum_pow (fun i => A i i) r).symm





end HKOT23.GKKT

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis pureHaar outer tensorPower permutationOp)
attribute [local instance] HKOT23.GKKT.pureHaarSourceMeasurable
theorem solution {d : ℕ} (hd : 0 < d) (H : HaarBasis d) (r : ℕ) :
    (HKOT23.BHH.pureHaarTensorMatrix H r).trace=1 := by
  classical
  letI := HKOT23.BHH.pureHaar_probability hd H
  change (∑ i,∫ v,tensorPower (outer v) r i i ∂pureHaar H)=1
  rw [← integral_finsetSum _ (fun i _ => HKOT23.BHH.pureHaar_tensor_integrable hd H r i i)]
  have he : (fun v => ∑ i,tensorPower (outer v) r i i)=ᵐ[pureHaar H] (fun _ => (1:ℂ)) := by
    filter_upwards [HKOT23.GKKT.pureHaar_unit_support hd H] with v hv
    change (tensorPower (outer v) r).trace=1
    rw [HKOT23.GKKT.tensorPower_trace]
    have ht : (outer v).trace=1 := HKOT23.GKKT.pureDensity_trace (WithLp.toLp 2 v) hv
    rw [ht,one_pow]
  rw [integral_congr_ae he,integral_const,probReal_univ,one_smul]
