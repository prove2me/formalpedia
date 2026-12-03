-- Prove2me | solution 1 for HKOT23.GKKT.uniform_operator_concentration
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:20:05.022154+00:00
-- url     : https://prove2.me/submissions/36d0a7c1-e5e6-45c2-8ae5-96e347e574af

import Definitions.hex_ae.hex_d4.Def_HKOT23Verified_Def_HKOT23_GKKTScalar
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
import Theorems.hex_a4.hex_0d.Thm_HKOT23_GKKT_exists_quarter_sphere_net
import Theorems.hex_33.hex_56.Thm_HKOT23_GKKT_integrable_uniformLaw_continuous
import Theorems.hex_6e.hex_c3.Thm_HKOT23_GKKT_quarter_net_operator_bound
import Theorems.hex_24.hex_02.Thm_HKOT23_GKKT_scalar_bernstein_two_sided
import Theorems.hex_7e.hex_6c.Thm_HKOT23_GKKT_uniform_pure_probability
import Theorems.hex_83.hex_6e.Thm_HKOT23_GKKT_uniform_scalar_mean_zero
import Theorems.hex_75.hex_23.Thm_HKOT23_GKKT_uniform_scalar_moments
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false

namespace HKOT23.GKKT

/-- A quarter-net of the complex unit sphere in dimension d has at most
9^(2d) points; the exponent uses its real dimension. -/
theorem exists_complex_quarter_net (d : ℕ) :
    ∃ N : Finset (EuclideanSpace ℂ (Fin d)), (∀ z ∈ N, ‖z‖=1) ∧
      (∀ y : EuclideanSpace ℂ (Fin d), ‖y‖=1 → ∃ z ∈ N, ‖y-z‖ ≤ 1/4) ∧
      N.card ≤ 9^(2*d) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℂ (Fin d))=2*d := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin d))]
    simp
  simpa only [hdim] using (exists_quarter_sphere_net (E := EuclideanSpace ℂ (Fin d)))

end HKOT23.GKKT

end
section
set_option autoImplicit false
open InnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace HKOT23

theorem toEuclideanCLM_vecMulVec {d : ℕ}
    (u v : EuclideanSpace ℂ (Fin d)) :
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ))
      (Matrix.vecMulVec u.ofLp (star v.ofLp)) = rankOne ℂ u v := by
  ext x i
  change ((Matrix.vecMulVec u.ofLp (star v.ofLp)).mulVec x.ofLp) i =
    ((inner ℂ v x) • u).ofLp i
  simp [Matrix.vecMulVec,Matrix.mulVec,dotProduct,EuclideanSpace.inner_eq_star_dotProduct,
    Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]



set_option backward.isDefEq.respectTransparency false in
theorem trace_vecMulVec_mul {d : ℕ} (u v : EuclideanSpace ℂ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace (Matrix.vecMulVec u.ofLp (star v.ofLp)*A) =
      inner ℂ v ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) A u) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.vecMulVec,
    Matrix.of_apply,EuclideanSpace.inner_eq_star_dotProduct,Matrix.ofLp_toEuclideanCLM,
    Matrix.mulVec,dotProduct,Pi.star_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end HKOT23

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







theorem pureDensity_pair_trace {d : ℕ} (v z : EuclideanSpace ℂ (Fin d)) :
    Matrix.trace (Matrix.vecMulVec v.ofLp (star v.ofLp)*
      Matrix.vecMulVec z.ofLp (star z.ofLp))=(Complex.normSq (inner ℂ z v):ℂ) := by
  rw [HKOT23.trace_vecMulVec_mul,HKOT23.toEuclideanCLM_vecMulVec,
    InnerProductSpace.rankOne_apply,inner_smul_right,← inner_conj_symm v z,Complex.mul_conj]



end HKOT23.GKKT

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped MatrixOrder ComplexOrder

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (outer pureHaar uniformLaw HaarBasis)





/-- In particular all absolute scalar moments in GKKT20 Lemma 4 are integrable. -/
theorem uniform_scalar_abs_power_integrable {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (u z : EuclideanSpace ℂ (Fin d)) (p : ℕ) :
    Integrable (fun v => |scalarObservation u z (WithLp.toLp 2 v)|^p)
      (uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp))) := by
  apply integrable_uniformLaw_continuous hd H u
  unfold scalarObservation
  fun_prop

end HKOT23.GKKT

end
section
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder MatrixOrder

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (uniformLaw HaarBasis State)



/-- All distributional hypotheses for GKKT20's scalar Bernstein step,
proved for the actual uniform POVM on a pure input, without a concentration
or moment-bound premise. -/
theorem uniform_scalar_bernstein_hypotheses {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (u z : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (hz : ‖z‖=1) :
    IsProbabilityMeasure (uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp))) ∧
    Integrable (fun v => scalarObservation u z (WithLp.toLp 2 v))
      (uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp))) ∧
    (∫ v, scalarObservation u z (WithLp.toLp 2 v)
      ∂uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp)))=0 ∧
    ∀ p : ℕ, 2 ≤ p →
      Integrable (fun v => |scalarObservation u z (WithLp.toLp 2 v)|^p)
        (uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp))) ∧
      (∫ v, |scalarObservation u z (WithLp.toLp 2 v)|^p
        ∂uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp))) ≤
        27*(6:ℝ)^(p-2)*(p.factorial:ℝ) := by
  refine ⟨uniform_pure_probability hd H u hu,?_,
    uniform_scalar_mean_zero hd H u z hu hz,?_⟩
  · apply integrable_uniformLaw_continuous hd H u
    unfold scalarObservation
    fun_prop
  · intro p hp
    exact ⟨uniform_scalar_abs_power_integrable hd H u z p,
      uniform_scalar_moments hd H u z hu hz p hp⟩

end HKOT23.GKKT

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (outer pureHaar uniformLaw HaarBasis shadow State)



theorem normSq_inner_comm {d : ℕ} (u z : EuclideanSpace ℂ (Fin d)) :
    Complex.normSq (inner ℂ u z)=Complex.normSq (inner ℂ z u) := by
  rw [← inner_conj_symm z u,Complex.normSq_conj]

theorem scalarObservation_shadow {d : ℕ} (u z : EuclideanSpace ℂ (Fin d))
    (hz : ‖z‖=1) (v : Fin d → ℂ) :
    scalarObservation u z (WithLp.toLp 2 v) =
      (Matrix.trace (shadow v*Matrix.vecMulVec z.ofLp (star z.ofLp))).re-
        Complex.normSq (inner ℂ u z) := by
  change _ = (Matrix.trace ((((d:ℝ)+1) • Matrix.vecMulVec v (star v)-1)*
    Matrix.vecMulVec z.ofLp (star z.ofLp))).re-_
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.trace_sub,Matrix.trace_smul,
    Matrix.one_mul,pureDensity_trace z hz,
    pureDensity_pair_trace (WithLp.toLp 2 v) z,Complex.sub_re]
  simp only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.one_re,mul_zero,sub_zero,scalarObservation]
  rw [normSq_inner_comm z (WithLp.toLp 2 v)]
  ring



end HKOT23.GKKT

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (outer shadow prelim)

theorem prelim_isHermitian {d n : ℕ} (x : Fin n → (Fin d → ℂ)) :
    (prelim x).IsHermitian := by
  unfold prelim
  apply Matrix.IsHermitian.smul
  · change Matrix.conjTranspose (∑ i, shadow (x i))=∑ i, shadow (x i)
    rw [Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact ((Matrix.posSemidef_vecMulVec_self_star (x i)).isHermitian.smul
      (IsSelfAdjoint.all ((d:ℝ)+1))).sub Matrix.isHermitian_one
  · exact IsSelfAdjoint.all _

theorem quadratic_eq_trace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (z : EuclideanSpace ℂ (Fin d)) :
    (inner ℂ z ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d) A) z)).re =
      (Matrix.trace (A*Matrix.vecMulVec z.ofLp (star z.ofLp))).re := by
  rw [Matrix.trace_mul_comm,HKOT23.trace_vecMulVec_mul]

theorem prelim_error_quadratic {d n : ℕ} (hn : 0 < n)
    (u z : EuclideanSpace ℂ (Fin d)) (hz : ‖z‖=1) (x : Fin n → (Fin d → ℂ)) :
    (inner ℂ z ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d)
      (prelim x-Matrix.vecMulVec u.ofLp (star u.ofLp))) z)).re =
      (1/(n:ℝ))*∑ i, scalarObservation u z (WithLp.toLp 2 (x i)) := by
  rw [quadratic_eq_trace,Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re,
    pureDensity_pair_trace u z,Complex.ofReal_re,normSq_inner_comm z u]
  simp_rw [scalarObservation_shadow u z hz]
  simp only [prelim,Matrix.smul_mul,Matrix.sum_mul,Matrix.trace_smul,Matrix.trace_sum,
    Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,Complex.re_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  field_simp
  <;> ring

end HKOT23.GKKT

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open IncoherentPurity.Adaptive (uniformLaw HaarBasis prelim)

theorem solution {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1)
    (n : ℕ) (hn : 0 < n) (eps : ℝ) (heps : 0 < eps) :
    (Measure.pi (fun _ : Fin n => uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp)))).real
      {x | eps < ‖prelim x-Matrix.vecMulVec u.ofLp (star u.ofLp)‖} ≤
      2*(9:ℝ)^(2*d)*Real.exp (-(n:ℝ)*eps^2/(432+24*eps)) := by
  classical
  let μ := uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp))
  have hh0 := HKOT23.GKKT.uniform_scalar_bernstein_hypotheses hd H u u hu hu
  letI : IsProbabilityMeasure μ := hh0.1
  let ν := Measure.pi (fun _ : Fin n => μ)
  let A := fun x : Fin n → (Fin d → ℂ) => prelim x-Matrix.vecMulVec u.ofLp (star u.ofLp)
  let q := fun (z : EuclideanSpace ℂ (Fin d)) (x : Fin n → (Fin d → ℂ)) =>
    (inner ℂ z ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d) (A x)) z)).re
  let F := fun z => {x | eps/2 ≤ |q z x|}
  obtain ⟨N,hunit,hcover,hcard⟩ := HKOT23.GKKT.exists_complex_quarter_net d
  have hA (x) : (A x).IsHermitian := (HKOT23.GKKT.prelim_isHermitian x).sub
    (Matrix.posSemidef_vecMulVec_self_star _).isHermitian
  have hsubset : {x | eps < ‖A x‖} ⊆ ⋃ z ∈ N, F z := by
    intro x hx
    have hex : ∃ z ∈ N, x ∈ F z := by
      by_contra! hnone
      have hb : ∀ z ∈ (N : Set (EuclideanSpace ℂ (Fin d))), |q z x| ≤ eps/2 := by
        intro z hz
        exact (not_le.mp (hnone z hz)).le
      have hb' := HKOT23.GKKT.quarter_net_operator_bound hd (A x) (hA x) N hunit hcover (eps/2) hb
      change eps < ‖A x‖ at hx
      linarith
    exact Set.mem_iUnion.mpr ⟨hex.choose,Set.mem_iUnion.mpr
      ⟨hex.choose_spec.1,hex.choose_spec.2⟩⟩
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hTail (z : EuclideanSpace ℂ (Fin d)) (hz : z ∈ N) :
      ν.real (F z) ≤ 2*Real.exp (-(n:ℝ)*eps^2/(432+24*eps)) := by
    have hh := HKOT23.GKKT.uniform_scalar_bernstein_hypotheses hd H u z hu (hunit z hz)
    have hY : Continuous (fun v : Fin d → ℂ => HKOT23.GKKT.scalarObservation u z (WithLp.toLp 2 v)) := by
      unfold HKOT23.GKKT.scalarObservation
      fun_prop
    have hExp : ∀ t : ℝ, Integrable (fun v => Real.exp
        |t*HKOT23.GKKT.scalarObservation u z (WithLp.toLp 2 v)|) μ := by
      intro t
      exact HKOT23.GKKT.integrable_uniformLaw_continuous hd H u
        (Real.continuous_exp.comp (continuous_const.mul hY).abs)
    have ht := HKOT23.GKKT.scalar_bernstein_two_sided μ _ hY.measurable hh.2.2.1
      (fun p hp => (hh.2.2.2 p hp).2) hExp n hn ((n:ℝ)*(eps/2))
      (mul_pos hnR (by positivity))
    have hevent : F z = {x | (n:ℝ)*(eps/2) ≤
        |∑ i, HKOT23.GKKT.scalarObservation u z (WithLp.toLp 2 (x i))|} := by
      ext x
      change eps/2 ≤ |q z x| ↔ _
      dsimp only [q,A]
      rw [HKOT23.GKKT.prelim_error_quadratic hn u z (hunit z hz),abs_mul,
        abs_of_pos (one_div_pos.mpr hnR),one_div_mul_eq_div,le_div_iff₀ hnR]
      rw [mul_comm (eps/2)]
      rfl
    rw [hevent]
    have he : -((n:ℝ)*(eps/2))^2/(108*(n:ℝ)+12*((n:ℝ)*(eps/2))) =
        -(n:ℝ)*eps^2/(432+24*eps) := by
      field_simp
      <;> ring
    simpa only [he] using ht
  calc
    _ ≤ ν.real (⋃ z ∈ N, F z) := measureReal_mono hsubset (measure_ne_top ν _)
    _ ≤ ∑ z ∈ N, ν.real (F z) := measureReal_biUnion_finset_le N F
    _ ≤ ∑ _z ∈ N, 2*Real.exp (-(n:ℝ)*eps^2/(432+24*eps)) :=
      Finset.sum_le_sum (fun z hz => hTail z hz)
    _ ≤ _ := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      have hc : (N.card:ℝ) ≤ (9:ℝ)^(2*d) := by exact_mod_cast hcard
      nlinarith [mul_le_mul_of_nonneg_right hc
        (show 0 ≤ 2*Real.exp (-(n:ℝ)*eps^2/(432+24*eps)) by positivity)]
