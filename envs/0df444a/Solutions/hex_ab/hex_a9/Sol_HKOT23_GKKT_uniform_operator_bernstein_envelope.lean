-- Prove2me | solution 1 for HKOT23.GKKT.uniform_operator_bernstein_envelope
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:22:09.994798+00:00
-- url     : https://prove2.me/submissions/55c35375-4ba4-48a5-997a-205c3093979b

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
import Theorems.hex_33.hex_56.Thm_HKOT23_GKKT_integrable_uniformLaw_continuous
import Theorems.hex_a5.hex_41.Thm_HKOT23_GKKT_uniform_operator_concentration
import Theorems.hex_7e.hex_6c.Thm_HKOT23_GKKT_uniform_pure_probability
import Theorems.hex_83.hex_6e.Thm_HKOT23_GKKT_uniform_scalar_mean_zero
import Theorems.hex_75.hex_23.Thm_HKOT23_GKKT_uniform_scalar_moments
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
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
open MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (uniformLaw HaarBasis prelim)



/-- The rational Bernstein exponent dominates a constant multiple of
min(r^2,r), uniformly over all positive deviation sizes. -/
theorem bernstein_exponent_envelope (r : ℝ) (hr : 0 < r) :
    min (r^2) r/456 ≤ r^2/(432+24*r) := by
  apply (div_le_div_iff₀ (by norm_num : (0:ℝ) < 456) (by positivity)).mpr
  rcases le_or_gt r 1 with h | h
  · rw [min_eq_left (by nlinarith : r^2 ≤ r)]
    nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr h)]
  · rw [min_eq_right (by nlinarith : r ≤ r^2)]
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr h.le)]



end HKOT23.GKKT

end
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open IncoherentPurity.Adaptive (uniformLaw HaarBasis prelim)

theorem solution {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1)
    (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 ≤ r) :
    (Measure.pi (fun _ : Fin n => uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp)))).real
      {x | r < ‖prelim x-Matrix.vecMulVec u.ofLp (star u.ofLp)‖} ≤
      (81:ℝ)^(d+1)*Real.exp (-((n:ℝ)/456)*min (r^2) r) := by
  have hh := HKOT23.GKKT.uniform_scalar_bernstein_hypotheses hd H u u hu hu
  let μ := Measure.pi (fun _ : Fin n => uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp)))
  letI : IsProbabilityMeasure (uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp))) := hh.1
  have hc : 2*(9:ℝ)^(2*d) ≤ (81:ℝ)^(d+1) := by
    have hp : (9:ℝ)^(2*d)=(81:ℝ)^d := by rw [pow_mul]; norm_num
    rw [hp,pow_succ]
    nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 81) d]
  rcases eq_or_lt_of_le hr with rfl | hr
  · have hprob : μ.real {x | 0 < ‖prelim x-Matrix.vecMulVec u.ofLp (star u.ofLp)‖} ≤ 1 :=
      measureReal_le_one
    simpa only [zero_pow (by omega : (2:ℕ) ≠ 0),min_self,mul_zero,neg_zero,
      Real.exp_zero,mul_one] using hprob.trans (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 81))
  · have he : -(n:ℝ)*r^2/(432+24*r) ≤ -((n:ℝ)/456)*min (r^2) r := by
      have h := mul_le_mul_of_nonneg_left (HKOT23.GKKT.bernstein_exponent_envelope r hr)
        (Nat.cast_nonneg n : (0:ℝ) ≤ n)
      calc
        _ = -((n:ℝ)*(r^2/(432+24*r))) := by ring
        _ ≤ -((n:ℝ)*(min (r^2) r/456)) := neg_le_neg h
        _ = _ := by ring
    exact (HKOT23.GKKT.uniform_operator_concentration hd H u hu n hn r hr).trans
      (mul_le_mul hc (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity))
