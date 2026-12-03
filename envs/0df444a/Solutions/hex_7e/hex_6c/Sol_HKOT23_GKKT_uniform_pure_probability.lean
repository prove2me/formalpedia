-- Prove2me | solution 1 for HKOT23.GKKT.uniform_pure_probability
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:07:53.282149+00:00
-- url     : https://prove2.me/submissions/61bc8f35-3843-41f4-ad1d-07de6bf02aa7

import Definitions.hex_83.hex_a7.Def_HKOT23Verified_Def_HKOT23_MeasuredEnsembles
import Definitions.hex_57.hex_ca.Def_HKOT23Verified_HKOT23HaarColumnIntegrals
import Definitions.hex_0d.hex_bb.Def_HKOT23Verified_HKOT23PureHaarSupport
import Definitions.hex_72.hex_ae.Def_HKOT23Verified_HKOT23UniformLawProbability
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
import Theorems.hex_29.hex_54.Thm_HKOT23_GKKT_haarBasis_column_law
import Theorems.hex_33.hex_56.Thm_HKOT23_GKKT_integrable_uniformLaw_continuous
import Theorems.hex_20.hex_df.Thm_HKOT23_GKKT_uniform_pure_expectation
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
import Theorems.hex_b5.hex_7a.Thm_section5_unitary_act_norm
attribute [local instance] HKOT23.GKKT.pureHaarSourceMeasurable
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (HaarBasis pureHaar)



/-- Integrating any continuous column observable is independent of which
column was chosen. -/
theorem haar_column_integral {d : ℕ} (hd : 0 < d) (H : HaarBasis d) (j : Fin d)
    {f : (Fin d → ℂ) → ℂ} (hf : Continuous f) :
    (∫ U, f (fun i => U.val i j) ∂H.law)=(∫ v, f v ∂pureHaar H) := by
  have hc : Continuous (fun U : IncoherentPurity.Adaptive.Unitary d => fun i => U.val i j) :=
    continuous_pi (fun i => (continuous_apply j).comp
      ((continuous_apply i).comp continuous_subtype_val))
  rw [← haarBasis_column_law hd H j]
  exact (integral_map hc.measurable.aemeasurable hf.aestronglyMeasurable).symm

/-- Summing the Born-weighted column observable over measurement outcomes
produces the d-weighted pure-Haar integral in the uniform POVM. -/
theorem haar_born_column_integral_sum {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (u : EuclideanSpace ℂ (Fin d)) {f : (Fin d → ℂ) → ℂ} (hf : Continuous f) :
    (∑ j : Fin d, ∫ U,
      Complex.normSq (inner ℂ (WithLp.toLp 2 (fun i => U.val i j)) u) •
        f (fun i => U.val i j) ∂H.law) =
      (d:ℝ) • (∫ v, Complex.normSq (inner ℂ (WithLp.toLp 2 v) u) • f v ∂pureHaar H) := by
  have hg : Continuous (fun v : Fin d → ℂ =>
      Complex.normSq (inner ℂ (WithLp.toLp 2 v) u) • f v) := by fun_prop
  simp_rw [haar_column_integral hd H _ hg]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  exact_mod_cast (rfl : (d:ℕ) • (∫ v, Complex.normSq
    (inner ℂ (WithLp.toLp 2 v) u) • f v ∂pureHaar H)=_)

end HKOT23.GKKT

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (HaarBasis pureHaar uniformLaw outer)





/-- The source's equivalence of a Haar-random orthonormal-basis measurement
and the uniform POVM, expressed as equality of actual Born expectations.
The basis outcome has its projective Born weight, not an independent label. -/
theorem haar_basis_outcome_expectation {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (u : EuclideanSpace ℂ (Fin d)) {f : (Fin d → ℂ) → ℂ} (hf : Continuous f) :
    (∑ j : Fin d, ∫ U,
      Complex.normSq ((U.val).conjTranspose.mulVec u.ofLp j) •
        f (fun i => U.val i j) ∂H.law) =
      (∫ v, f v ∂uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp))) := by
  have hw (U : IncoherentPurity.Adaptive.Unitary d) (j : Fin d) :
      (U.val).conjTranspose.mulVec u.ofLp j =
        inner ℂ (WithLp.toLp 2 (fun i => U.val i j)) u := by
    simp [Matrix.mulVec,Matrix.conjTranspose_apply,EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct,mul_comm]
  simp_rw [hw]
  rw [haar_born_column_integral_sum hd H u hf,uniform_pure_expectation H u hf]

end HKOT23.GKKT

end
section
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Matrix

namespace HKOT23.PureTomography

theorem unitary_born_sum {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (u : EuclideanSpace ℂ I) (hu : ‖u‖=1) :
    (∑ i, Complex.normSq ((U *ᵥ u.ofLp) i))=1 := by
  have he := EuclideanSpace.norm_sq_eq (act U u)
  erw [section5_unitary_act_norm U hU u, hu, one_pow] at he
  simpa only [act, WithLp.ofLp_toLp, Complex.normSq_eq_norm_sq] using he.symm















end HKOT23.PureTomography

end
section
set_option autoImplicit false
open MeasureTheory

namespace HKOT23



theorem singleBornWeight_sum {d : ℕ} (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1)
    (U : Matrix.unitaryGroup (Fin d) ℂ) : ∑ j, singleBornWeight u (U,j)=1 := by
  exact PureTomography.unitary_born_sum _ (by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mem U.property) u hu





end HKOT23

end
section
set_option autoImplicit false
open MeasureTheory

namespace HKOT23

theorem singleBornWeight_continuous {d : ℕ} (u : EuclideanSpace ℂ (Fin d)) :
    Continuous (singleBornWeight u) := by
  apply continuous_prod_of_discrete_right.mpr
  intro j
  have he (i j : Fin d) : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      (U : Matrix (Fin d) (Fin d) ℂ) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  unfold singleBornWeight
  simp only [Matrix.mulVec,Matrix.conjTranspose_apply,dotProduct]
  apply Complex.continuous_normSq.comp
  exact continuous_finsetSum _ (fun i _ => (he _ _).star.mul continuous_const)







end HKOT23

end
set_option autoImplicit false
open MeasureTheory
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open IncoherentPurity.Adaptive (HaarBasis uniformLaw)
attribute [local instance] HKOT23.GKKT.pureHaarSourceMeasurable

theorem solution {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) :
    IsProbabilityMeasure (uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp))) := by
  let μ := uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp))
  letI : IsProbabilityMeasure H.law := H.probability
  have hfinite : IsFiniteMeasure μ :=
    (integrable_const_iff_isFiniteMeasure (by norm_num : (1:ℝ) ≠ 0)).mp
      (HKOT23.GKKT.integrable_uniformLaw_continuous hd H u (g := fun _ => (1:ℝ)) continuous_const)
  letI : IsFiniteMeasure μ := hfinite
  have he := HKOT23.GKKT.haar_basis_outcome_expectation hd H u (f := fun _ => (1:ℂ)) continuous_const
  change (∑ j : Fin d,∫ U : IncoherentPurity.Adaptive.Unitary d,
    HKOT23.singleBornWeight u (U,j) • (1:ℂ) ∂H.law)=(∫ _v,(1:ℂ) ∂μ) at he
  have hi (j : Fin d) : Integrable
      (fun U : IncoherentPurity.Adaptive.Unitary d => HKOT23.singleBornWeight u (U,j) • (1:ℂ)) H.law := by
    have hc : Continuous (fun U : IncoherentPurity.Adaptive.Unitary d =>
        HKOT23.singleBornWeight u (U,j) • (1:ℂ)) :=
      ((HKOT23.singleBornWeight_continuous u).comp (continuous_id.prodMk continuous_const)).smul continuous_const
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum (U : IncoherentPurity.Adaptive.Unitary d) :
      (∑ j : Fin d,HKOT23.singleBornWeight u (U,j) • (1:ℂ))=1 := by
    simp only [Complex.real_smul,mul_one]
    rw [← Complex.ofReal_sum,HKOT23.singleBornWeight_sum u hu U,Complex.ofReal_one]
  have hleft : (∑ j : Fin d,∫ U : IncoherentPurity.Adaptive.Unitary d,
      HKOT23.singleBornWeight u (U,j) • (1:ℂ) ∂H.law)=1 := by
    rw [← integral_finsetSum _ (fun j _ => hi j)]
    simp only [hsum,integral_const,probReal_univ,one_smul]
  have hreal : μ.real Set.univ=1 := by
    have hh := congrArg Complex.re (he.symm.trans hleft)
    simpa using hh
  constructor
  exact (ENNReal.toReal_eq_one_iff _).mp hreal
