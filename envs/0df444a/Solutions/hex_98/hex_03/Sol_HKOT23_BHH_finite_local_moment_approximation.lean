-- Prove2me | solution 1 for HKOT23.BHH.finite_local_moment_approximation
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-11-29T23:25:28.495597+00:00
-- url     : https://prove2.me/submissions/9d461c72-d2d2-4112-8c15-2cb9c917f27e

import Definitions.hex_47.hex_38.Def_HKOT23Verified_HKOT23LocalMomentFeatureModel
import Definitions.hex_06.hex_ec.Def_HKOT23Verified_HKOT23LocalMomentFeatures
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8e.hex_bb.Thm_HKOT23_BHH_finite_linear_feature_expectation_approximation
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HKOT23.BHH





theorem localFeatureIndex_card (d t : ℕ) :
    Fintype.card (LocalFeatureIndex d t)=(t+1)^(2*d^2) := by
  simp only [LocalFeatureIndex,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  rw [← pow_add]
  congr 1
  ring

theorem localFeatureSpace_real_finrank (d t : ℕ) :
    Module.finrank ℝ (LocalFeatureIndex d t → ℂ)=2*(t+1)^(2*d^2) := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (LocalFeatureIndex d t → ℂ)]
  have hc : Module.finrank ℂ (LocalFeatureIndex d t → ℂ)=Fintype.card (LocalFeatureIndex d t) := by simp
  rw [Complex.finrank_real_complex,hc,localFeatureIndex_card]



theorem product_eq_exponent_counts {A : Type*} [Fintype A] [DecidableEq A]
    {r t : ℕ} (hr : r ≤ t) (indices : Fin r → A) (z : A → ℂ) :
    (∏ q, z (indices q))=∏ a, (z a)^(monomialCounts hr indices a:ℕ) := by
  simpa only [Finset.prod_const,monomialCounts] using
    (Finset.prod_fiberwise' Finset.univ indices z).symm

/-- Every paired tensor monomial of degree at most t is exactly one
coordinate of the polynomial-size feature vector. -/
theorem localMomentFeatures_evaluate {d r t : ℕ} (hr : r ≤ t)
    (A : Matrix (Fin d) (Fin d) ℂ)
    (left right : Fin r → Fin d × Fin d) :
    localMomentFeatures d t A (monomialCounts hr left,monomialCounts hr right)=
      ∏ q, A (left q).1 (left q).2*star (A (right q).1 (right q).2) := by
  rw [localMomentFeatures,Finset.prod_mul_distrib,
    ← product_eq_exponent_counts hr left,← product_eq_exponent_counts hr right]

theorem localMomentFeatures_continuous (d t : ℕ) :
    Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ => localMomentFeatures d t U.val) := by
  have he (i j : Fin d) : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ => U.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  apply continuous_pi
  intro e
  exact (continuous_finsetProd _ (fun a _ => (he a.1 a.2).pow (e.1 a:ℕ))).mul
    (continuous_finsetProd _ (fun a _ => (he a.1 a.2).star.pow (e.2 a:ℕ)))

end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HKOT23.BHH



theorem paired_moment_feature_entry (d t k : ℕ) (hk : k+1 ≤ t)
    (A : Matrix (Fin d) (Fin d) ℂ) (x y : HKOT23.MomentIndex d k) :
    localMomentFeatures d t A (pairedMomentFeatureIndex d t k hk x y)=
      HKOT23.tpeMomentMatrix (k := k) A x y := by
  rw [pairedMomentFeatureIndex,localMomentFeatures_evaluate]
  simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,HKOT23.tpeMomentMatrix,Matrix.of_apply]





theorem momentFeatureLinear_apply (d t k : ℕ) (hk : k+1 ≤ t)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    momentFeatureLinear d t k hk (localMomentFeatures d t U.val)=HKOT23.unitaryMomentMap d k U := by
  apply congrArg (Matrix.toEuclideanCLM (n := HKOT23.MomentIndex d k) (𝕜 := ℂ))
  ext x y
  exact paired_moment_feature_entry d t k hk U.val x y





theorem momentFeatureFamilyLinear_apply (d t : ℕ) (U : Matrix.unitaryGroup (Fin d) ℂ)
    (k : Fin t) :
    momentFeatureFamilyLinear d t (localMomentFeatures d t U.val) k=HKOT23.unitaryMomentMap d k U :=
  momentFeatureLinear_apply d t k (by omega) U

end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution (d t : ℕ)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ]
    (eps : ℝ) (heps : 0 < eps) :
    ∃ N : ℕ, 0 < N ∧ N ≤ 2*(t+1)^(2*d^2)+1 ∧
      ∃ gates : Fin N → Matrix.unitaryGroup (Fin d) ℂ, ∃ w : Fin N → ℝ,
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i=1) ∧
        ∀ k : Fin t, ‖(∑ i, w i • HKOT23.unitaryMomentMap d k (gates i))-
          HKOT23.averagedMoment d k μ‖ < eps := by
  let f := fun U : Matrix.unitaryGroup (Fin d) ℂ => HKOT23.BHH.localMomentFeatures d t U.val
  let L := (HKOT23.BHH.momentFeatureFamilyLinear d t).restrictScalars ℝ
  have hf : Integrable f μ := (HKOT23.BHH.localMomentFeatures_continuous d t).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hLf (U : Matrix.unitaryGroup (Fin d) ℂ) (k : Fin t) :
      L (f U) k=HKOT23.unitaryMomentMap d k U := HKOT23.BHH.momentFeatureFamilyLinear_apply d t U k
  have hi : Integrable (fun U => L (f U)) μ :=
    (L.continuous.comp (HKOT23.BHH.localMomentFeatures_continuous d t)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨N,hN,hcard,gates,w,hw,hsum,herr⟩ :=
    HKOT23.BHH.finite_linear_feature_expectation_approximation μ f hf L eps heps
  rw [HKOT23.BHH.localFeatureSpace_real_finrank] at hcard
  refine ⟨N,hN,hcard,gates,w,hw,hsum,?_⟩
  intro k
  letI : CompleteSpace (EuclideanSpace ℂ (HKOT23.MomentIndex d k)) :=
    inferInstanceAs (CompleteSpace (PiLp 2 (fun _ : HKOT23.MomentIndex d k => ℂ)))
  letI : CompleteSpace (EuclideanSpace ℂ (HKOT23.MomentIndex d k) →L[ℂ]
      EuclideanSpace ℂ (HKOT23.MomentIndex d k)) :=
    ContinuousLinearMap.instCompleteSpace (σ := RingHom.id ℂ)
  have hproj : (∫ U, L (f U) ∂μ) k=HKOT23.averagedMoment d k μ := by
    have he := ((ContinuousLinearMap.proj k : HKOT23.BHH.LocalMomentFamily d t →L[ℝ]
      (EuclideanSpace ℂ (HKOT23.MomentIndex d k) →L[ℂ]
        EuclideanSpace ℂ (HKOT23.MomentIndex d k))).integral_comp_comm hi).symm
    calc
      _ = ∫ U, (L (f U)) k ∂μ := he
      _ = _ := by simp_rw [hLf]; rfl
  have hb := (norm_le_pi_norm ((∑ i, w i • L (f (gates i)))-(∫ U, L (f U) ∂μ)) k).trans_lt herr
  simpa only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,hLf,hproj] using hb
