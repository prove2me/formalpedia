-- Prove2me | solution 1 for HKOT23.BHH.pureHaar_moments_of_unitary_commutant_span
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:07:34.940159+00:00
-- url     : https://prove2.me/submissions/973ea58f-57ae-45da-ae38-5fdae0322e86

import Definitions.hex_5f.hex_33.Def_HKOT23Verified_HKOT23HaarSymmetricNormalizer
import Definitions.hex_0d.hex_bb.Def_HKOT23Verified_HKOT23PureHaarSupport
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
import Theorems.hex_31.hex_3c.Thm_HKOT23_BHH_permutation_span_trace_one
import Theorems.hex_33.hex_a9.Thm_HKOT23_BHH_pureHaar_tensor_permutation_fixed
import Theorems.hex_bb.hex_57.Thm_HKOT23_BHH_pureHaar_tensor_trace_one
import Theorems.hex_f7.hex_22.Thm_HKOT23_BHH_pureHaar_tensor_unitary_commutes
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
attribute [local instance] HKOT23.GKKT.pureHaarSourceMeasurable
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







/-- Reduction of the full pure-Haar moment identity to its sole remaining
Schur--Weyl membership obligation. All analytic normalization and scalar
factors are proved locally. This is a conditional lemma, not a proof of
the outstanding commutant membership. -/
theorem pureHaar_moments_of_permutation_span {d : ℕ} (hd : 0 < d)
    (H : HaarBasis d) (r : ℕ)
    (hspan : pureHaarTensorMatrix H r ∈ Submodule.span ℂ (Set.range (permutationOp d r))) :
    (∀ i j,Integrable (fun v => tensorPower (outer v) r i j) (pureHaar H)) ∧
      pureHaarTensorMatrix H r=
        (1/(∏ j : Fin r,((d:ℝ)+(j:ℕ)))) • ∑ π : Equiv.Perm (Fin r),permutationOp d r π := by
  exact ⟨pureHaar_tensor_integrable hd H r,
    permutation_span_trace_one hd r _ hspan (pureHaar_tensor_permutation_fixed hd H r)
      (pureHaar_tensor_trace_one hd H r)⟩

end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis pureHaar outer tensorPower permutationOp)
attribute [local instance] HKOT23.GKKT.pureHaarSourceMeasurable

theorem solution {d : ℕ} (hd : 0 < d)
    (H : HaarBasis d) (r : ℕ)
    (hSW : ∀ M : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ,
      (∀ U : IncoherentPurity.Adaptive.Unitary d,tensorPower U.val r*M=M*tensorPower U.val r) →
        M ∈ Submodule.span ℂ (Set.range (permutationOp d r))) :
    (∀ i j,Integrable (fun v => tensorPower (outer v) r i j) (pureHaar H)) ∧
      HKOT23.BHH.pureHaarTensorMatrix H r=
        (1/(∏ j : Fin r,((d:ℝ)+(j:ℕ)))) • ∑ π : Equiv.Perm (Fin r),permutationOp d r π := by
  apply HKOT23.BHH.pureHaar_moments_of_permutation_span hd H r
  exact hSW _ (HKOT23.BHH.pureHaar_tensor_unitary_commutes hd H r)
