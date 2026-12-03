-- Prove2me | solution 1 for HKOT23.measuredPair_haar_expectation
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:09:01.161191+00:00
-- url     : https://prove2.me/submissions/340403ce-6a48-45dd-a140-a99804ada9f0

import Definitions.hex_83.hex_a7.Def_HKOT23Verified_Def_HKOT23_MeasuredEnsembles
import Definitions.hex_57.hex_ca.Def_HKOT23Verified_HKOT23HaarColumnIntegrals
import Definitions.hex_e4.hex_b8.Def_HKOT23Verified_HKOT23HaarReference
import Definitions.hex_0d.hex_bb.Def_HKOT23Verified_HKOT23PureHaarSupport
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
import Theorems.hex_20.hex_df.Thm_HKOT23_GKKT_uniform_pure_expectation
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
open MeasureTheory

namespace HKOT23

/-- Transporting a measure between equal Borel presentations preserves
all Bochner integrals, not only its probability normalization. -/
theorem integral_transportBorelMeasure {α E : Type*} [TopologicalSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m₁ m₂ : MeasurableSpace α} [@BorelSpace α _ m₁] [@BorelSpace α _ m₂]
    (μ : @Measure α m₁) (f : α → E) :
    (∫ x, f x ∂transportBorelMeasure (m₁ := m₁) (m₂ := m₂) μ)=(∫ x, f x ∂μ) := by
  have hms : m₁=m₂ := (@BorelSpace.measurable_eq α _ m₁ _).trans
    (@BorelSpace.measurable_eq α _ m₂ _).symm
  subst m₂
  simp only [transportBorelMeasure,Measure.map_id]

end HKOT23

end
section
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

end
section
attribute [local instance] HKOT23.GKKT.pureHaarSourceMeasurable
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

end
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
section
set_option autoImplicit false
open MeasureTheory

namespace HKOT23

theorem singleBornWeight_measurable {d : ℕ} (u : EuclideanSpace ℂ (Fin d)) :
    Measurable (singleBornWeight u) := by
  apply measurable_from_prod_countable_left
  intro j
  have he (i j : Fin d) : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      (U : Matrix (Fin d) (Fin d) ℂ) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  apply Continuous.measurable
  unfold singleBornWeight
  simp only [Matrix.mulVec,Matrix.conjTranspose_apply,dotProduct]
  apply Complex.continuous_normSq.comp
  exact continuous_finsetSum _ (fun i _ => (he _ _).star.mul continuous_const)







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
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23
end HKOT23
open HKOT23

theorem solution {d : ℕ} (hd : 0 < d)
    (H : IncoherentPurity.Adaptive.HaarBasis d) (u : EuclideanSpace ℂ (Fin d))
    {f : (Fin d → ℂ) → ℂ} (hf : Continuous f) :
    (∫ z : Matrix.unitaryGroup (Fin d) ℂ × Fin d, f (fun i => z.1.val i z.2)
      ∂HKOT23.measuredPairLaw (HKOT23.haarReferenceLaw H) u) =
      (∫ v, f v ∂IncoherentPurity.Adaptive.uniformLaw H
        (Matrix.vecMulVec u.ofLp (star u.ofLp))) := by
  letI : IsProbabilityMeasure H.law := H.probability
  letI : IsProbabilityMeasure (HKOT23.haarReferenceLaw H) := HKOT23.transportBorelMeasure_probability H.law
  let F := fun z : Matrix.unitaryGroup (Fin d) ℂ × Fin d =>
    HKOT23.singleBornWeight u z • f (fun i => z.1.val i z.2)
  have hF : Continuous F := (HKOT23.singleBornWeight_continuous u).smul
    (hf.comp (HKOT23.measuredColumn_continuous d))
  have hFi : Integrable F ((HKOT23.haarReferenceLaw H).prod Measure.count) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold HKOT23.measuredPairLaw
  rw [integral_withDensity_eq_integral_toReal_smul
    (HKOT23.singleBornWeight_measurable u).ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have heq : (fun z : Matrix.unitaryGroup (Fin d) ℂ × Fin d =>
      (ENNReal.ofReal (HKOT23.singleBornWeight u z)).toReal • f (fun i => z.1.val i z.2))=F := by
    funext z
    have hw : 0 ≤ HKOT23.singleBornWeight u z := Complex.normSq_nonneg _
    rw [ENNReal.toReal_ofReal hw]
  rw [heq,integral_prod F hFi]
  simp only [integral_count]
  have hIj (j : Fin d) : Integrable (fun U => F (U,j)) (HKOT23.haarReferenceLaw H) :=
    (hF.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ (fun j _ => hIj j)]
  simp_rw [HKOT23.haarReferenceLaw,HKOT23.integral_transportBorelMeasure]
  exact HKOT23.GKKT.haar_basis_outcome_expectation hd H u hf
