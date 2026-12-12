-- Prove2me | solution 1 for Grothendieck.main
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T15:15:01.321805+00:00
-- url     : https://prove2.me/submissions/a7372265-ce1c-4229-8e10-18c3cc733292

import Mathlib
import Definitions.hex_55.hex_44.Def_Grothendieck_Beta
import Definitions.hex_3f.hex_f8.Def_Grothendieck_Sdp
import Definitions.hex_b1.hex_e9.Def_Grothendieck_Series
import Definitions.hex_ce.hex_87.Def_Grothendieck_Gaussian
import Theorems.hex_2b.hex_8a.Thm_Grothendieck_matrix_grothendieck_identity
import Theorems.hex_25.hex_26.Thm_Grothendieck_theta_ge_two
import Definitions.hex_b2.hex_80.Def_Grothendieck_Theta
import Theorems.hex_8f.hex_a2.Thm_Grothendieck_vector_construction

namespace Grothendieck.Inverse
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real
variable {r k : ℕ} {z w : ℂ}

theorem norm_normal {r : ℕ} {x : EuclideanSpace ℝ (Fin r)} (hx : x ≠ 0) :
    ‖Grothendieck.normalize r x‖ = 1 := by
  rw [Grothendieck.normalize,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

theorem er_one (hr : 1 ≤ r) : Er r 1 = 1 := by
  let u := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hu : ‖u‖ = 1 := by simp [u]
  have h := matrix_grothendieck_identity r 1 hr u u hu hu
  rw [real_inner_self_eq_norm_sq,hu,one_pow] at h
  let i : Fin r := ⟨0,hr⟩
  have hp : ∀ᵐ t ∂(gaussianReal 0 1), t ≠ 0 := by
    rw [ae_iff]
    simp only [not_not,Set.ofPred_eq_eq_singleton]
    exact gaussianReal_absolutelyContinuous _ one_ne_zero (measure_singleton _)
  have hp' : ∀ᵐ Z ∂(gaussianMatrix r 1), Z i 0 ≠ 0 :=
    (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin r => Measure.pi fun _ : Fin 1 => gaussianReal 0 1) i).ae
      (p := fun x => x 0 ≠ 0)
      ((Measure.quasiMeasurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0).ae (p := fun x => x ≠ 0) hp)
  letI : IsProbabilityMeasure (gaussianMatrix r 1) := by unfold gaussianMatrix; infer_instance
  rw [←h,grothendieckExpectation]
  calc
    _ = ∫ _Z, (1 : ℝ) ∂(gaussianMatrix r 1) := by
      apply integral_congr_ae
      filter_upwards [hp'] with Z hZ
      have ne : mulVecE r 1 Z u ≠ 0 := by
        intro e
        apply hZ
        have e' := congrArg (fun x : EuclideanSpace ℝ (Fin r) => x i) e
        simpa [mulVecE,u,Matrix.mulVec,dotProduct] using e'
      rw [real_inner_self_eq_norm_sq,norm_normal ne,one_pow]
    _ = 1 := by simp

theorem sums (hr : 1 ≤ r) : HasSum (ErCoeff r) 1 := by
  have h := er_one hr
  simp only [Er,one_pow,mul_one] at h
  by_cases hs : Summable (ErCoeff r)
  · exact h ▸ hs.hasSum
  rw [tsum_eq_zero_of_not_summable hs] at h
  exact (zero_ne_one h).elim

theorem rising_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < risingFact a k :=
  Finset.prod_pos fun i _ => by positivity

theorem coeff_pos (hr : 1 ≤ r) (k : ℕ) : 0 < ErCoeff r k := by
  have h := Real.Gamma_pos_of_pos (show 0 < ((r : ℝ)+1)/2 by positivity)
  have h' := Real.Gamma_pos_of_pos (show 0 < (r : ℝ)/2 by positivity)
  have i := rising_pos (show 0 < (1:ℝ)/2 by norm_num) k
  have j := rising_pos (show 0 < (r:ℝ)/2+1 by positivity) k
  unfold ErCoeff Cr
  positivity

theorem bound (hr : 1 ≤ r) (k : ℕ) (hz : ‖z‖ ≤ 1) :
    ‖(ErCoeff r k : ℂ) * z ^ (2*k+1)‖ ≤ ErCoeff r k := by
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (coeff_pos hr k).le]
  exact mul_le_of_le_one_right (coeff_pos hr k).le (pow_le_one₀ (norm_nonneg _) hz)

theorem er_summable (hr : 1 ≤ r) (hz : ‖z‖ ≤ 1) :
    Summable fun k => (ErCoeff r k : ℂ) * z ^ (2*k+1) :=
  (sums hr).summable.of_norm_bounded (fun k => bound hr k hz)

theorem er_cont (hr : 1 ≤ r) : ContinuousOn (ErComplex r) (Metric.closedBall 0 1) :=
  continuousOn_tsum (f := fun k z => (ErCoeff r k : ℂ) * z ^ (2*k+1))
    (fun _ => by fun_prop) (sums hr).summable
    (fun k z hz => bound hr k (by simpa using hz))

theorem er_real (r : ℕ) (x : ℝ) : ErComplex r x = (Er r x : ℂ) := by
  simp [ErComplex,Er,Complex.ofReal_tsum]

theorem er_zero (r : ℕ) : ErComplex r 0 = 0 := by simp [ErComplex]

theorem er_odd (r : ℕ) (z : ℂ) : ErComplex r (-z) = -ErComplex r z := by
  simp [ErComplex,pow_add,pow_mul,tsum_neg]

end
end Grothendieck.Inverse

namespace Grothendieck.Inverse
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real
variable {r k : ℕ} {z w : ℂ}

def d (r k : ℕ) := ErCoeff r k * (2*(k : ℝ)+1)

theorem dp (hr : 1 ≤ r) (k : ℕ) : 0 < d r k :=
  mul_pos (coeff_pos hr _) (by positivity)

theorem down (hr : 1 ≤ r) : Antitone (d r) := by
  apply antitone_nat_of_succ_le
  intro k
  have h : d r (k+1) = d r k *
      (((k:ℝ)+1/2) * (k+3/2) / ((k+1) * (k+r/2+1))) := by
    have l := rising_pos (show 0 < (r:ℝ)/2+1 by positivity) k
    have b := Nat.factorial_pos k
    simp only [d,ErCoeff,Nat.factorial_succ,Nat.cast_add,Nat.cast_one,Nat.cast_mul,
      risingFact,Finset.prod_range_succ]
    unfold risingFact at l
    field_simp
    <;> ring
  rw [h]
  apply mul_le_of_le_one_right (dp hr _).le
  rw [div_le_one (by positivity)]
  have ir : (1 : ℝ) ≤ r := by exact_mod_cast hr
  nlinarith [mul_nonneg (show 0 ≤ (k:ℝ) by positivity) (sub_nonneg.mpr ir)]

def term (r k : ℕ) (z : ℂ) := (d r k : ℂ) * (z^2)^k

theorem dsumm (hr : 1 ≤ r) (hz : ‖z‖ < 1) : Summable fun k => term r k z := by
  have hg := summable_geometric_of_lt_one (sq_nonneg ‖z‖)
    (show ‖z‖^2 < 1 by nlinarith [norm_nonneg z])
  apply (hg.mul_left (d r 0)).of_norm_bounded
  intro k
  rw [term,norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_of_nonneg (dp hr _).le]
  exact mul_le_mul_of_nonneg_right (down hr (Nat.zero_le _)) (by positivity)

theorem derivative (hr : 1 ≤ r) (hz : ‖z‖ < 1) :
    HasDerivAt (ErComplex r) (∑' k, term r k z) z := by
  obtain ⟨R,zr,ro⟩ := exists_between hz
  have pr := lt_of_le_of_lt (norm_nonneg z) zr
  have hg := summable_geometric_of_lt_one (sq_nonneg R) (show R^2 < 1 by nlinarith)
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun k z => (ErCoeff r k : ℂ) * z ^ (2*k+1)) (g' := term r)
    (t := Metric.ball (0:ℂ) R) (y₀ := z) (hg.mul_left (d r 0))
    Metric.isOpen_ball (convex_ball _ _).isPreconnected ?_ ?_
    (by simpa using zr) (er_summable hr hz.le) (by simpa using zr)
  · intro k y _
    convert! ((hasDerivAt_id' y).pow (2*k+1)).const_mul (ErCoeff r k : ℂ) using 1
    simp [term,d,pow_mul,mul_assoc]
  · intro k y hy
    have ry : ‖y‖ < R := by simpa using hy
    rw [term,norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_of_nonneg (dp hr _).le]
    exact mul_le_mul (down hr (Nat.zero_le _)) (by gcongr) (by positivity) (dp hr _).le

theorem bound_diff (hr : 1 ≤ r) (hz : ‖z‖ < 1) :
    ‖(1-z^2)*deriv (ErComplex r) z - (d r 0:ℂ)‖ < d r 0 := by
  have hs := dsumm hr hz
  have tail := (summable_nat_add_iff 1).mpr hs
  let f := fun k => term r (k+1) z - z^2 * term r k z
  have hf : Summable f := tail.sub (hs.mul_left _)
  have e : (1-z^2)*deriv (ErComplex r) z - (d r 0:ℂ) = ∑' k, f k := by
    rw [(derivative hr hz).deriv,tail.tsum_sub (hs.mul_left (z^2)),tsum_mul_left]
    have h := hs.tsum_eq_zero_add
    rw [show term r 0 z = (d r 0:ℂ) by simp [term]] at h
    linear_combination h
  rw [e]
  apply lt_of_le_of_lt (b := ‖z‖^2 * d r 0)
  · apply le_trans (norm_tsum_le_tsum_norm hf.norm)
    apply le_of_tendsto (hf.norm.hasSum.tendsto_sum_nat)
    filter_upwards with n
    calc
      _ ≤ ∑ k ∈ Finset.range n, ‖z‖^2 * (d r k - d r (k+1)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have ek : f k = -((d r k - d r (k+1):ℝ):ℂ) * z^2 * (z^2)^k := by
          simp [f,term,pow_succ]; ring
        rw [ek,norm_mul,norm_mul,norm_neg,Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr (down hr (Nat.le_succ _))),norm_pow,norm_pow,norm_pow,
          mul_comm (d r k - d r (k+1))]
        exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _)
          (sub_nonneg.mpr (down hr (Nat.le_succ _))))
          (pow_le_one₀ (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hz.le))
      _ ≤ _ := by
        rw [←Finset.mul_sum,Finset.sum_range_sub']
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (dp hr _).le) (sq_nonneg _)
  · exact mul_lt_of_lt_one_left (dp hr _) (by nlinarith [norm_nonneg z])

theorem real_pos (hr : 1 ≤ r) (hz : ‖z‖ < 1) :
    0 < ((1-z^2)*deriv (ErComplex r) z).re := by
  have h := (Complex.abs_re_le_norm _).trans_lt (bound_diff hr hz)
  rw [Complex.sub_re,Complex.ofReal_re] at h
  linarith [(abs_lt.mp h).1]

end
end Grothendieck.Inverse

namespace Grothendieck.Inverse
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real
variable {r k : ℕ} {z w : ℂ}

def strip (w : ℂ) := |w.im| < π/2
def point (w : ℂ) := (Complex.exp w - 1) / (Complex.exp w + 1)

theorem exp_pos (hw : strip w) : 0 < (Complex.exp w).re := by
  rw [Complex.exp_re]
  have h := abs_lt.mp hw
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1],h.2⟩)

theorem den (hw : strip w) : Complex.exp w + 1 ≠ 0 := by
  intro h
  have e := congrArg Complex.re h
  simp only [Complex.add_re,Complex.one_re,Complex.zero_re] at e
  linarith [exp_pos hw]

theorem interior_pt (hw : strip w) : ‖point w‖ < 1 := by
  rw [point,norm_div,div_lt_one (norm_pos_iff.mpr (den hw))]
  have h : Complex.normSq (Complex.exp w - 1) < Complex.normSq (Complex.exp w + 1) := by
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
      Complex.one_re,Complex.one_im]
    nlinarith [exp_pos hw]
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at h
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h

theorem all_pt (hz : ‖z‖ < 1) : ∃ w, strip w ∧ point w = z := by
  have nz : 1-z ≠ 0 := sub_ne_zero.mpr (fun e => by rw [←e,norm_one] at hz; exact hz.false)
  let a := (1+z)/(1-z)
  have pos : 0 < a.re := by
    have b : Complex.normSq z < 1 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg z]
    unfold a
    rw [Complex.div_re,←add_div]
    apply div_pos _ (Complex.normSq_pos.mpr nz)
    simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im]
    rw [Complex.normSq_apply] at b
    nlinarith
  have na : a ≠ 0 := fun h => by rw [h,Complex.zero_re] at pos; exact pos.false
  refine ⟨Complex.log a,by unfold strip; rw [Complex.log_im]; exact Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl pos),?_⟩
  rw [point,Complex.exp_log na]
  have e : a+1 ≠ 0 := by
    intro h
    have e := congrArg Complex.re h
    simp at e
    linarith
  rw [div_eq_iff e]
  unfold a
  field_simp
  ring

theorem point_deriv (hw : strip w) : HasDerivAt point ((1-(point w)^2)/2) w := by
  have h := Complex.hasDerivAt_exp w
  convert! (h.sub_const 1).div (h.add_const 1) (den hw) using 1
  rw [point]
  have hne := den hw
  field_simp
  ring

theorem segment {t : ℝ} (hz : strip z) (hw : strip w) (ht : t ∈ Icc (0:ℝ) 1) :
    strip (z + (t:ℂ) * (w-z)) := by
  have a := abs_lt.mp hz
  have b := abs_lt.mp hw
  unfold strip
  simp only [Complex.add_im,Complex.mul_im,Complex.sub_im,Complex.ofReal_im,
    Complex.ofReal_re,zero_mul,add_zero]
  apply abs_lt.mpr
  constructor
  · nlinarith [ht.1,ht.2,mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr a.1.le),
      mul_nonneg ht.1 (sub_nonneg.mpr b.1.le)]
  · nlinarith [ht.1,ht.2,mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr a.2.le),
      mul_nonneg ht.1 (sub_nonneg.mpr b.2.le)]

theorem injective_disk (hr : 1 ≤ r) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    (e : ErComplex r z = ErComplex r w) : z = w := by
  obtain ⟨a,ha,rfl⟩ := all_pt hz
  obtain ⟨b,hb,rfl⟩ := all_pt hw
  by_cases eq : b = a
  · rw [eq]
  let f := fun t : ℂ => ErComplex r (point (a+t*(b-a))) / (b-a)
  let g := fun t : ℝ => (f t).re
  have p : ∀ t ∈ Icc (0:ℝ) 1, ∃ u : ℝ, HasDerivAt g u t ∧ 0 < u := by
    intro t ht
    have strip' := segment ha hb ht
    have pt := interior_pt strip'
    have df := (derivative hr pt).differentiableAt.hasDerivAt
    have pth := (((hasDerivAt_id' (t:ℂ)).mul_const (b-a)).const_add a)
    have h1 : HasDerivAt f (((1-(point (a+t*(b-a)))^2) *
        deriv (ErComplex r) (point (a+t*(b-a)))) / 2) t := by
      convert! ((df.comp (t:ℂ) ((point_deriv strip').comp (t:ℂ) pth)).div_const (b-a)) using 1
      have ne := sub_ne_zero.mpr eq
      field_simp
    refine ⟨_,h1.real_of_complex,?_⟩
    rw [Complex.div_ofNat_re]
    exact half_pos (real_pos hr pt)
  have mono : StrictMonoOn g (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · intro t ht
      exact (p t ht).choose_spec.1.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨u,hu,uh⟩ := p t (interior_subset ht)
      exact hu.deriv.symm ▸ uh
  have h := mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  simp [g,f,e] at h

end
end Grothendieck.Inverse

namespace Grothendieck.Inverse
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real
variable {r k : ℕ} {z w : ℂ}

abbrev D := Metric.ball (0:ℂ) 1
abbrev B := Metric.closedBall (0:ℂ) 1
abbrev U (r : ℕ) := ErComplex r '' D
def inv (r : ℕ) := Function.invFunOn (ErComplex r) D

theorem memD : z ∈ D ↔ ‖z‖ < 1 := by simp [D]
theorem memB : z ∈ B ↔ ‖z‖ ≤ 1 := by simp [B]

theorem nz (hr : 1 ≤ r) (hz : z ∈ D) : deriv (ErComplex r) z ≠ 0 := by
  intro h
  have p := real_pos hr (memD.mp hz)
  simp [h] at p

theorem strict (hr : 1 ≤ r) (hz : z ∈ D) :
    HasStrictDerivAt (ErComplex r) (deriv (ErComplex r) z) z := by
  have h : DifferentiableOn ℂ (ErComplex r) D := fun _ hw =>
    (derivative hr (memD.mp hw)).differentiableAt.differentiableWithinAt
  exact (h.analyticAt (Metric.isOpen_ball.mem_nhds hz)).hasStrictDerivAt

theorem openU (hr : 1 ≤ r) : IsOpen (U r) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z,hz,rfl⟩
  rw [←(strict hr hz).map_nhds_eq (nz hr hz),mem_map]
  exact mem_of_superset (Metric.isOpen_ball.mem_nhds hz) (subset_preimage_image _ _)

theorem cancel (hr : 1 ≤ r) (hz : z ∈ D) : inv r (ErComplex r z) = z := by
  obtain ⟨hi,he⟩ := Function.invFunOn_pos (f := ErComplex r) ⟨z,hz,rfl⟩
  exact injective_disk hr (memD.mp hi) (memD.mp hz) he

theorem undo (hw : w ∈ U r) : inv r w ∈ D ∧ ErComplex r (inv r w) = w :=
  Function.invFunOn_pos hw

theorem inv_cont (hr : 1 ≤ r) (hw : w ∈ U r) : ContinuousAt (inv r) w := by
  obtain ⟨z,hz,rfl⟩ := hw
  rw [ContinuousAt,cancel hr hz,←(strict hr hz).map_nhds_eq (nz hr hz),tendsto_map'_iff]
  refine tendsto_id.congr' ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with t ht
  exact (cancel hr ht).symm

theorem inv_diff (hr : 1 ≤ r) (hw : w ∈ U r) : DifferentiableAt ℂ (inv r) w :=
  (HasDerivAt.of_local_left_inverse (inv_cont hr hw) (strict hr (undo hw).1).hasDerivAt
    (nz hr (undo hw).1) (by filter_upwards [(openU hr).mem_nhds hw] with y hy using
      (undo hy).2)).differentiableAt

theorem exterior (hr : 1 ≤ r) (hz : ‖z‖ = 1) : ErComplex r z ∉ U r := by
  intro hu
  have hz' := memB.mpr hz.le
  haveI : NeBot (𝓝[D] z) := mem_closure_iff_nhdsWithin_neBot.mp
    (by rw [D,closure_ball _ one_ne_zero];exact hz')
  have h := (inv_cont hr hu).tendsto.comp
    ((er_cont hr z hz').mono (show D ⊆ B from Metric.ball_subset_closedBall)).tendsto
  have t : Tendsto (inv r ∘ ErComplex r) (𝓝[D] z) (𝓝 z) := by
    refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (cancel hr ht).symm
  have e := tendsto_nhds_unique t h
  exact (memD.mp (undo hu).1).ne (e ▸ hz)

theorem param (hz : ‖z‖ = 1) :
    ∃ t ∈ Icc (0:ℝ) (2*π), Complex.exp (Complex.I * t) = z := by
  have e : Complex.exp ((z.arg:ℂ)*Complex.I) = z := by
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
  rcases le_or_gt 0 z.arg with l|l
  · exact ⟨z.arg,⟨l,by linarith [Complex.arg_le_pi z,Real.pi_pos]⟩,by rw [mul_comm,e]⟩
  refine ⟨z.arg+2*π,⟨by linarith [Complex.neg_pi_lt_arg z,Real.pi_pos],by linarith⟩,?_⟩
  push_cast
  rw [mul_comm,add_mul,Complex.exp_periodic _,e]

theorem lowest (hr : 1 ≤ r) : ∃ z : ℂ, ‖z‖ = 1 ∧ cr r = ‖ErComplex r z‖ ∧
    ∀ w : ℂ, ‖w‖ = 1 → cr r ≤ ‖ErComplex r w‖ := by
  let S := Metric.sphere (0:ℂ) 1
  have hs : S.Nonempty := ⟨1,by simp [S]⟩
  obtain ⟨x,hx,min⟩ := (isCompact_sphere (0:ℂ) 1).exists_isMinOn hs
    ((er_cont hr).norm.mono Metric.sphere_subset_closedBall)
  have xx : ‖x‖ = 1 := by simpa using hx
  have low : ∀ w : ℂ, ‖w‖ = 1 → ‖ErComplex r x‖ ≤ ‖ErComplex r w‖ :=
    fun w hw => min (show w ∈ S by simpa [S] using hw)
  have cc : cr r = ‖ErComplex r x‖ := by
    unfold cr
    apply IsLeast.csInf_eq
    constructor
    · obtain ⟨t,ht,rfl⟩ := param xx
      exact ⟨t,ht,rfl⟩
    · rintro _ ⟨t,ht,rfl⟩
      exact low _ (by simp [Complex.norm_exp])
  exact ⟨x,xx,cc,by rw [cc]; exact low⟩

theorem cr_pos (hr : 1 ≤ r) : 0 < cr r := by
  obtain ⟨z,hz,e,_⟩ := lowest hr
  rw [e]
  apply norm_pos_iff.mpr
  intro h
  exact exterior hr hz ⟨0,by simp [D],by rw [er_zero,h]⟩

theorem covers (hr : 1 ≤ r) : Metric.ball (0:ℂ) (cr r) ⊆ U r := by
  have c := ((isCompact_closedBall (0:ℂ) 1).image_of_continuousOn (er_cont hr)).isClosed
  apply IsPreconnected.subset_left_of_subset_union (openU hr) c.isOpen_compl
    (disjoint_compl_right.mono_left (image_mono Metric.ball_subset_closedBall)) _
    ⟨0,Metric.mem_ball_self (cr_pos hr),0,by simp [D],er_zero r⟩ (convex_ball _ _).isPreconnected
  intro y hy
  by_cases h : y ∈ ErComplex r '' B
  · obtain ⟨x,hx,rfl⟩ := h
    rcases (memB.mp hx).eq_or_lt with e|l
    · obtain ⟨_,_,_,low⟩ := lowest hr
      exact ((low x e).not_gt (by simpa using hy)).elim
    · exact .inl ⟨x,memD.mpr l,rfl⟩
  exact .inr h

end
end Grothendieck.Inverse

namespace Grothendieck.Inverse
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real
variable {r k : ℕ} {z w : ℂ}

theorem inv_odd (hr : 1 ≤ r) (hw : w ∈ U r) : inv r (-w) = -inv r w := by
  obtain ⟨x,hx,rfl⟩ := hw
  rw [cancel hr hx,←er_odd,cancel hr (by simpa [D] using hx)]

theorem conjugate (r : ℕ) (x : ℂ) :
    ErComplex r (starRingEnd ℂ x) = starRingEnd ℂ (ErComplex r x) := by
  simp [ErComplex,Complex.conj_tsum]

theorem real_inv (hr : 1 ≤ r) {x : ℝ} (hx : (x:ℂ) ∈ U r) :
    inv r x = (ErInv r x:ℂ) := by
  obtain ⟨hz,e⟩ := undo hx
  have ce : starRingEnd ℂ (inv r x) = inv r x := by
    apply injective_disk hr _ (memD.mp hz)
    · rw [conjugate,e,Complex.conj_ofReal]
    · simpa using memD.mp hz
  obtain ⟨a,ha⟩ := Complex.conj_eq_iff_real.mp ce
  rw [ha] at hz e
  have na : |a| < 1 := by simpa using memD.mp hz
  rw [er_real] at e
  obtain ⟨hh,he⟩ := Function.invFunOn_pos (s := Icc (-1:ℝ) 1) (f := Er r) (b := x)
    ⟨a,abs_le.mp na.le,Complex.ofReal_injective e⟩
  have eq : ErComplex r (ErInv r x) = x := by rw [er_real,ErInv,he]
  have la : ‖(ErInv r x:ℂ)‖ ≤ 1 := by simpa [ErInv] using abs_le.mpr hh
  rcases la.eq_or_lt with h|h
  · exact (exterior hr h (eq.symm ▸ hx)).elim
  · exact injective_disk hr (memD.mp (undo hx).1) h ((undo hx).2.trans eq.symm)

theorem iter_diff (hr : 1 ≤ r) (j : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv j (inv r)) (U r) := by
  induction j with
  | zero => simpa using (show DifferentiableOn ℂ (inv r) (U r) from
      fun _ hw => (inv_diff hr hw).differentiableWithinAt)
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact fun _ hx => ((ih.analyticAt ((openU hr).mem_nhds hx)).deriv).differentiableAt.differentiableWithinAt

theorem coeff (hr : 1 ≤ r) {x : ℝ} (hx : (x:ℂ) ∈ U r) (j : ℕ) :
    iteratedDeriv j (inv r) x = ((iteratedDeriv j (ErInv r) x : ℝ):ℂ) := by
  induction j generalizing x with
  | zero => simpa using real_inv hr hx
  | succ j ih =>
    rw [iteratedDeriv_succ,iteratedDeriv_succ]
    have hd := ((iter_diff hr j).differentiableAt ((openU hr).mem_nhds hx)).hasDerivAt
    have e : ∀ᶠ y : ℝ in 𝓝 x, ((iteratedDeriv j (ErInv r) y : ℝ):ℂ) = iteratedDeriv j (inv r) y := by
      filter_upwards [Complex.continuous_ofReal.continuousAt ((openU hr).mem_nhds hx)] with y hy
      exact (ih hy).symm
    have hd' : DifferentiableAt ℝ (iteratedDeriv j (ErInv r)) x := by
      apply HasDerivAt.differentiableAt (hd.real_of_complex.congr_of_eventuallyEq _)
      filter_upwards [e] with y hy
      rw [←hy,Complex.ofReal_re]
    exact (hd.comp_ofReal.congr_of_eventuallyEq e).unique hd'.hasDerivAt.ofReal_comp

theorem full (hr : 1 ≤ r) (hz : ‖z‖ < cr r) :
    HasSum (fun j => (invCoeff r j : ℂ) * z^j) (inv r z) := by
  have dif : DifferentiableOn ℂ (inv r) (Metric.ball 0 (cr r)) := fun _ hw =>
    (inv_diff hr (covers hr hw)).differentiableWithinAt
  have zero : ((0:ℝ):ℂ) ∈ U r := by
    rw [Complex.ofReal_zero]
    exact ⟨0,by simp [D],er_zero r⟩
  have hj (j : ℕ) : iteratedDeriv j (inv r) 0 = ((iteratedDeriv j (ErInv r) 0 : ℝ):ℂ) := by
    simpa using coeff hr zero j
  convert! Complex.hasSum_taylorSeries_on_ball dif (show z ∈ Metric.ball (0:ℂ) (cr r) by
    simpa using hz) using 1
  ext j : 1
  simp [hj,invCoeff,div_eq_mul_inv,smul_eq_mul,mul_assoc,mul_left_comm,mul_comm]

theorem odd_series (hr : 1 ≤ r) (hz : ‖z‖ < cr r) :
    HasSum (fun k : ℕ => (invCoeff r (2*k+1) : ℂ) * z^(2*k+1)) (inv r z) := by
  let f := fun j : ℕ => (invCoeff r j:ℂ) * z^j
  have h := full hr hz
  have h' := full (z := -z) hr (by simpa using hz)
  rw [inv_odd hr (covers hr (by simpa using hz))] at h'
  have he := h.summable.comp_injective (i := fun k => 2*k) (by intro i j e;dsimp at e;omega)
  have ho := h.summable.comp_injective (i := fun k => 2*k+1) (by intro i j e;dsimp at e;omega)
  change Summable (fun k => f (2*k)) at he
  change Summable (fun k => f (2*k+1)) at ho
  have he' : HasSum (fun k => (invCoeff r (2*k):ℂ)*(-z)^(2*k)) (∑' k, f (2*k)) := by
    simpa [f,pow_mul] using he.hasSum
  have ho' : HasSum (fun k => (invCoeff r (2*k+1):ℂ)*(-z)^(2*k+1)) (-∑' k, f (2*k+1)) := by
    simpa [f,pow_add,pow_mul] using ho.hasSum.neg
  have p := h.unique (HasSum.even_add_odd he.hasSum ho.hasSum)
  have q := h'.unique (HasSum.even_add_odd he' ho')
  have eq : inv r z = ∑' k, f (2*k+1) := by linear_combination (p-q)/2
  rw [eq]
  exact ho.hasSum

end
end Grothendieck.Inverse

namespace Grothendieck.Inverse
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real
variable {r k : ℕ} {z w : ℂ}
variable {s a : ℝ}
def wt (r : ℕ) (s : ℝ) (k : ℕ) := |invCoeff r (2*k+1)| * s^(2*k+1)
def piece (r : ℕ) (k : ℕ) (z : ℂ) := (invCoeff r (2*k+1):ℂ) * z^(2*k+1)
def H (r : ℕ) (z : ℂ) := ∑' k, piece r k z

theorem wt_norm (r k : ℕ) (z : ℂ) : ‖piece r k z‖ = wt r ‖z‖ k := by
  simp [piece,wt,norm_mul,norm_pow]

theorem wt_nn (r k : ℕ) (hs : 0 ≤ s) : 0 ≤ wt r s k := by unfold wt; positivity

theorem wt_le (r k : ℕ) (hs : 0 ≤ s) (ha : s ≤ a) : wt r s k ≤ wt r a k := by
  unfold wt
  gcongr

theorem abs_inside (hr : 1 ≤ r) (hs : 0 ≤ s) (l : s < cr r) : Summable (wt r s) := by
  have h : Summable fun k => piece r k s :=
    (odd_series hr (by simpa [Real.norm_of_nonneg hs] using l : ‖(s:ℂ)‖ < cr r)).summable
  simpa only [wt_norm,Complex.norm_real,Real.norm_of_nonneg hs] using h.norm

theorem pbound (r : ℕ) (hz : ‖z‖ ≤ s) (hs : Summable (wt r s)) :
    Summable (fun k => piece r k z) ∧ ‖H r z‖ ≤ betaSeries r s := by
  have b := fun k => (wt_norm r k z).le.trans (wt_le r k (norm_nonneg _) hz)
  have h : Summable (fun k => piece r k z) := hs.of_norm_bounded b
  exact ⟨h,(norm_tsum_le_tsum_norm h.norm).trans (h.norm.tsum_le_tsum b hs)⟩

theorem endpoint (hr : 1 ≤ r) (ps : 0 < s) (sc : s ≤ cr r)
    (hs : Summable (wt r s)) (one : betaSeries r s ≤ 1) (hz : ‖z‖ ≤ s) :
    ErComplex r (H r z) = z := by
  have ct : ContinuousOn (H r) (Metric.closedBall 0 s) :=
    continuousOn_tsum (f := piece r) (fun k => by unfold piece; fun_prop) hs (fun k x hx =>
      (wt_norm r k x).le.trans (wt_le r k (norm_nonneg _) (by simpa using hx)))
  have maps : MapsTo (H r) (Metric.closedBall 0 s) B :=
    fun _ hx => memB.mpr ((pbound r (by simpa using hx) hs).2.trans one)
  have hi : EqOn (ErComplex r ∘ H r) id (Metric.ball (0:ℂ) s) := by
    intro x hx
    have l := (show ‖x‖ < s by simpa using hx).trans_le sc
    have ex : H r x = inv r x := (odd_series hr l).tsum_eq
    exact (congrArg (ErComplex r) ex).trans (undo (covers hr (by simpa using l))).2
  exact hi.of_subset_closure ((er_cont hr).comp ct maps) continuousOn_id
    Metric.ball_subset_closedBall (by rw [closure_ball _ ps.ne'])
    (show z ∈ Metric.closedBall (0:ℂ) s by simpa using hz)

theorem wt_extend (hr : 1 ≤ r) (ps : 0 < s) (sc : s ≤ cr r)
    (b : ∀ x ∈ Ico (0:ℝ) s, betaSeries r x < a) :
    Summable (wt r s) ∧ betaSeries r s ≤ a := by
  have h : ∀ u : Finset ℕ, ∑ i ∈ u, wt r s i ≤ a := by
    intro u
    have step : Ico 0 s ⊆ {x | ∑ i ∈ u, wt r x i ≤ a} := by
      intro x hx
      exact ((abs_inside hr hx.1 (hx.2.trans_le sc)).sum_le_tsum u
        (fun i _ => wt_nn _ _ hx.1)).trans (b _ hx).le
    have sub := closure_minimal step (isClosed_le (by unfold wt;fun_prop) continuous_const)
    rw [closure_Ico ps.ne] at sub
    exact sub (right_mem_Icc.mpr ps.le)
  have summ := summable_of_sum_le (fun k => wt_nn r k ps.le) h
  exact ⟨summ,summ.tsum_le_of_sum_le h⟩

theorem reach_target (hr : 1 ≤ r) (ha : a ≤ 1) :
    ∃ s ∈ Icc 0 (cr r), a ≤ betaSeries r s := by
  by_contra! hn
  have p := cr_pos hr
  obtain ⟨hs,bs⟩ := wt_extend hr p le_rfl (fun x hx => hn _ (Ico_subset_Icc_self hx))
  obtain ⟨z,hz,eq,_⟩ := lowest hr
  have lt := (hn _ (right_mem_Icc.mpr p.le)).trans_le ha
  have e := endpoint hr p le_rfl hs (bs.trans ha) (le_of_eq eq.symm)
  exact exterior hr hz ⟨_,memD.mpr (((pbound r (le_of_eq eq.symm) hs).2).trans_lt lt),e⟩

end
end Grothendieck.Inverse

namespace Grothendieck.Inverse
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real
variable {r k : ℕ} {z w : ℂ}

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
abbrev goal (G : SimpleGraph V) := 1 / (thetaComplement G - 1)

theorem goal_bound (hne : ∃ u v, G.Adj u v) : 0 < goal G ∧ goal G ≤ 1 := by
  have h := theta_ge_two G hne
  have p : 0 < thetaComplement G - 1 := by linarith
  exact ⟨one_div_pos.mpr p, (div_le_one p).mpr (by linarith)⟩

theorem beta_data (hr : 1 ≤ r) (hne : ∃ u v, G.Adj u v) :
    0 < beta r G ∧ beta r G ≤ cr r ∧ Summable (wt r (beta r G)) ∧
    betaSeries r (beta r G) = goal G := by
  obtain ⟨pa,ua⟩ := goal_bound hne
  obtain ⟨s,hs,bs⟩ := reach_target hr ua
  have ss : Summable (wt r s) := by
    by_contra hn
    have z : betaSeries r s = 0 := tsum_eq_zero_of_not_summable hn
    exact (pa.trans_le bs).ne z.symm
  have ct : ContinuousOn (betaSeries r) (Icc 0 s) :=
    continuousOn_tsum (f := fun k x => wt r x k) (fun k => by unfold wt;fun_prop) ss
      (fun k x hx => by rw [Real.norm_of_nonneg (wt_nn _ _ hx.1)]; exact wt_le r k hx.1 hx.2)
  let T := Icc 0 s ∩ betaSeries r ⁻¹' Ici (goal G)
  have cl : IsClosed T := ct.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have sn : s ∈ T := ⟨right_mem_Icc.mpr hs.1,bs⟩
  have cp : IsCompact T := isCompact_Icc.of_isClosed_subset cl inter_subset_left
  obtain ⟨y,hy,min⟩ := cp.exists_isMinOn ⟨s,sn⟩ continuousOn_id
  have least : IsLeast {x | 0 ≤ x ∧ goal G ≤ betaSeries r x} y := by
    refine ⟨⟨hy.1.1,hy.2⟩,?_⟩
    intro x hx
    rcases le_total x s with l|l
    · exact min (show x ∈ T from ⟨⟨hx.1,l⟩,hx.2⟩)
    · exact hy.1.2.trans l
  have py : 0 < y := by
    refine lt_of_le_of_ne hy.1.1 ?_
    intro e
    have by0 : goal G ≤ betaSeries r y := hy.2
    rw [←e] at by0
    exact pa.not_ge (by simpa only [show betaSeries r 0 = 0 by simp [betaSeries]] using by0)
  have yc := hy.1.2.trans hs.2
  obtain ⟨sm,by'⟩ := wt_extend hr py yc (a := goal G) (fun x hx => lt_of_not_ge fun h =>
    hx.2.not_ge (least.2 (show x ∈ {x | 0 ≤ x ∧ goal G ≤ betaSeries r x} from ⟨hx.1,h⟩)))
  rw [show beta r G = y from least.csInf_eq]
  exact ⟨py,yc,sm,le_antisymm by' hy.2⟩

theorem real_inj (hr : 1 ≤ r) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (e : Er r x = Er r y) : x = y := by
  have eq : ErComplex r x = ErComplex r y := by rw [er_real,er_real,e]
  have bound : ∀ a : ℝ, |a| = 1 → Er r a = a := by
    intro a ha
    rcases eq_or_eq_neg_of_abs_eq ha with i|i
    · rw [i, er_one hr]
    · apply Complex.ofReal_injective
      rw [←er_real,i,Complex.ofReal_neg,er_odd,er_real,er_one hr]
  simp only [←Real.norm_eq_abs,←Complex.norm_real] at hx hy
  rcases hx.eq_or_lt with i|i <;> rcases hy.eq_or_lt with j|j
  · rwa [bound _ (by simpa using i),bound _ (by simpa using j)] at e
  · exact (exterior hr i ⟨_,memD.mpr j,eq.symm⟩).elim
  · exact (exterior hr j ⟨_,memD.mpr i,eq⟩).elim
  · exact Complex.ofReal_injective (injective_disk hr i j eq)

theorem beta_works (hr : 1 ≤ r) (hne : ∃ u v, G.Adj u v)
    (t : ℝ) (ht : |t| ≤ 1) :
    HasSum (fun k : ℕ => invCoeff r (2*k+1)*(t*beta r G)^(2*k+1)) (ErInv r (t*beta r G)) ∧
      Er r (ErInv r (t*beta r G)) = t * beta r G := by
  obtain ⟨bp,bc,hs,hb⟩ := beta_data hr hne
  let x := t*beta r G
  let f := fun k : ℕ => invCoeff r (2*k+1)*x^(2*k+1)
  have hx : ‖(x:ℂ)‖ ≤ beta r G := by
    rw [Complex.norm_real,Real.norm_eq_abs,show x = t * beta r G from rfl, abs_mul,abs_of_pos bp]
    exact mul_le_of_le_one_left bp.le ht
  have one := hb.le.trans (goal_bound hne).2
  have ep := endpoint hr bp bc hs one hx
  have c : ∀ k, piece r k x = (f k:ℂ) := fun k => by simp [piece,f]
  obtain ⟨sm,hz⟩ := pbound r hx hs
  have e : H r x = Complex.ofReal (∑' k, f k) := by simp only [H,c,Complex.ofReal_tsum]
  rw [e,er_real] at ep
  have ex := Complex.ofReal_injective ep
  have small : |∑' k, f k| ≤ 1 := by simpa [e] using hz.trans one
  obtain ⟨hi,ei⟩ := Function.invFunOn_pos (s := Icc (-1:ℝ) 1) (f := Er r) ⟨_,abs_le.mp small,ex⟩
  have vv := real_inj hr small (abs_le.mpr hi) (ex.trans ei.symm)
  have sm' : Summable f := Complex.summable_ofReal.mp (by simpa only [c] using sm)
  have ok := sm'.hasSum
  rw [vv] at ok
  exact ⟨ok,ei⟩

end
end Grothendieck.Inverse

namespace Grothendieck.Construct
noncomputable section
open Set Filter Topology Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {M : Matrix V V ℝ} {r : ℕ}

theorem realize (h : M.PosSemidef) :
    ∃ f : V → EuclideanSpace ℝ V, ∀ i j, inner ℝ (f i) (f j) = M i j := by
  obtain ⟨N,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  refine ⟨fun i => (EuclideanSpace.equiv V ℝ).symm (fun j => N j i),fun i j => ?_⟩
  rw [star_eq_conjTranspose,Matrix.mul_apply,PiLp.inner_apply]
  simp [mul_comm]

theorem gram_bound {a : ℝ} (h : M.PosSemidef) (diag : ∀ i, M i i = a) (i j : V) :
    |M i j| ≤ a := by
  obtain ⟨f,he⟩ := realize h
  have e : ∀ i, ‖f i‖^2 = a := fun i => by rw [←real_inner_self_eq_norm_sq, he,diag]
  have l := norm_inner_le_norm (𝕜 := ℝ) (f i) (f j)
  rw [he,Real.norm_eq_abs] at l
  exact l.trans (by nlinarith [e i,e j,sq_nonneg (‖f i‖ - ‖f j‖)])

theorem psd_closed : IsClosed {A : Matrix V V ℝ | A.PosSemidef} := by
  simp only [Matrix.posSemidef_iff_dotProduct_mulVec,Matrix.IsHermitian,Set.ofPred_and]
  apply IsClosed.inter (isClosed_eq (by fun_prop) continuous_id)
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun x => isClosed_le continuous_const ?_
  simp only [dotProduct,mulVec]
  apply continuous_finsetSum
  intro i _
  apply continuous_const.mul
  apply continuous_finsetSum
  intro j _
  exact (continuous_id.matrix_elem _ _).mul continuous_const

theorem bounded_matrices (a : ℝ) :
    IsCompact {A : Matrix V V ℝ | ∀ i j, A i j ∈ Icc (-a) a} := by
  have h : IsCompact (Set.univ.pi fun _ : V => Set.univ.pi fun _ : V => Icc (-a) a) :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
  change IsCompact {A : V → V → ℝ | ∀ i j, A i j ∈ Icc (-a) a}
  simpa only [Set.pi,Set.mem_setOf_eq,mem_univ,true_implies] using h

def feasible (G : SimpleGraph V) : Set (ℝ × Matrix V V ℝ) :=
  {q | q.2.PosSemidef ∧ (∀ u, q.2 u u = q.1 - 1) ∧ ∀ u v, G.Adj u v → q.2 u v = -1}

theorem closed_feas (G : SimpleGraph V) : IsClosed (feasible G) := by
  simp only [feasible,Set.ofPred_and]
  refine IsClosed.inter (psd_closed.preimage continuous_snd) (IsClosed.inter ?_ ?_)
  · rw [Set.ofPred_forall]
    exact isClosed_iInter (fun u => isClosed_eq (continuous_snd.matrix_elem _ _)
      (continuous_fst.sub continuous_const))
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun u => isClosed_iInter (fun v =>
      isClosed_iInter fun _ => isClosed_eq (continuous_snd.matrix_elem _ _) continuous_const))

end
end Grothendieck.Construct

namespace Grothendieck.Estimate
noncomputable section
open Set Filter Topology MeasureTheory
open Grothendieck.Inverse
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r n : ℕ}
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def toFin (x : EuclideanSpace ℝ V) : E (Fintype.card V) :=
  (EuclideanSpace.equiv _ ℝ).symm (fun i => x ((Fintype.equivFin V).symm i))

theorem toFin_inner (x y : EuclideanSpace ℝ V) :
    inner ℝ (toFin x) (toFin y) = inner ℝ x y := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  exact (Fintype.equivFin V).symm.sum_comp (fun i => inner ℝ (x i) (y i))

theorem toFin_norm (x : EuclideanSpace ℝ V) : ‖toFin x‖ = ‖x‖ := by
  have h := toFin_inner x x
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg x,norm_nonneg (toFin x)]

def draw (r : ℕ) (x : E n) (Z : Fin r → Fin n → ℝ) :=
  Grothendieck.normalize r (mulVecE r n Z x)

local instance gm (r n : ℕ) : IsProbabilityMeasure (gaussianMatrix r n) := by
  unfold gaussianMatrix; infer_instance

theorem draw_le (x : E n) (Z : Fin r → Fin n → ℝ) : ‖draw r x Z‖ ≤ 1 := by
  unfold draw
  by_cases h : mulVecE r n Z x = 0
  · simp [h,Grothendieck.normalize]
  · exact (norm_normal h).le

theorem draw_meas (x : E n) : Measurable (draw r x) := by
  have ct : Continuous (fun Z => mulVecE r n Z x) := by
    apply (EuclideanSpace.equiv (Fin r) ℝ).symm.continuous.comp
    apply continuous_pi
    intro i
    simp only [Matrix.mulVec,dotProduct,Matrix.of_apply]
    fun_prop
  unfold draw Grothendieck.normalize
  exact ct.measurable.norm.inv.smul ct.measurable

theorem draw_int (r : ℕ) (x y : E n) :
    Integrable (fun Z => inner ℝ (draw r x Z) (draw r y Z)) (gaussianMatrix r n) := by
  refine Integrable.of_bound ((draw_meas x).inner (𝕜 := ℝ) (draw_meas y)).aestronglyMeasurable 1 ?_
  filter_upwards with Z
  exact (norm_inner_le_norm _ _).trans
    (mul_le_one₀ (draw_le _ _) (norm_nonneg _) (draw_le _ _))

theorem ae_draw (hr : 1 ≤ r) (x : E n) (hx : ‖x‖ = 1) :
    ∀ᵐ Z ∂(gaussianMatrix r n), ‖draw r x Z‖ = 1 := by
  have hi := matrix_grothendieck_identity r n hr x x hx hx
  rw [real_inner_self_eq_norm_sq,hx,one_pow,er_one hr] at hi
  have e : (fun Z => inner ℝ (draw r x Z) (draw r x Z)) =ᵐ[gaussianMatrix r n]
      (fun _ => (1:ℝ)) := by
    apply (integral_eq_iff_of_ae_le (draw_int r x x) (integrable_const _) ?_).mp
    · simpa only [draw,grothendieckExpectation,integral_const,probReal_univ,one_smul] using hi
    filter_upwards with Z
    exact le_trans (le_abs_self _) ((norm_inner_le_norm (𝕜 := ℝ) (draw r x Z) (draw r x Z)).trans
      (mul_le_one₀ (draw_le _ _) (norm_nonneg _) (draw_le _ _)))
  filter_upwards [e] with Z h
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (draw r x Z)]

end
end Grothendieck.Estimate

namespace Grothendieck.Estimate
noncomputable section
open Set Filter Topology MeasureTheory
open Grothendieck.Inverse
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r n : ℕ}

variable (A : V → V → ℝ) (hA : ∀ u v, A u v = A v u)
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def part (f : V → W) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => A u v * inner ℝ (f u) (f v), fun u v => by
    dsimp only; rw [hA u v, real_inner_comm]⟩

def maj : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => |A u v|,fun u v => by dsimp only; rw [hA u v]⟩

theorem rank_le (f : V → E r) (hf : ∀ i, ‖f i‖ = 1) :
    edgeSum G A hA f ≤ sdpRank r G A hA := by
  refine le_csSup ⟨∑ e ∈ G.edgeFinset, maj A hA e,?_⟩ ⟨f,hf,rfl⟩
  rintro _ ⟨g,hg,rfl⟩
  refine Finset.sum_le_sum fun e _ => ?_
  induction e using Sym2.inductionOn with
  | _ i j =>
    change A i j * inner ℝ (g i) (g j) ≤ |A i j|
    have l := norm_inner_le_norm (𝕜 := ℝ) (g i) (g j)
    rw [hg,hg,mul_one,Real.norm_eq_abs] at l
    exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) l)

local instance prob (r n : ℕ) : IsProbabilityMeasure (gaussianMatrix r n) := gm _ _

theorem weighted (hr : 1 ≤ r) (f : V → W) (g : V → E n)
    (hg : ∀ i, ‖g i‖ = 1) (b : ℝ)
    (e : ∀ u v, G.Adj u v → Er r (inner ℝ (g u) (g v)) = b * inner ℝ (f u) (f v)) :
    b * edgeSum G A hA f ≤ sdpRank r G A hA := by
  let sample := fun Z i => draw r (g i) Z
  let val := fun d Z => part A hA (sample Z) d
  have integ : ∀ d ∈ G.edgeFinset, Integrable (val d) (gaussianMatrix r n) := by
    intro d _
    induction d using Sym2.inductionOn with
    | _ i j => exact (draw_int r (g i) (g j)).const_mul (A i j)
  have av : ∀ d ∈ G.edgeFinset, (∫ Z, val d Z ∂gaussianMatrix r n) = b * part A hA f d := by
    intro d
    induction d using Sym2.inductionOn with
    | _ i j =>
      intro hd
      have adj : G.Adj i j := SimpleGraph.mem_edgeFinset.mp hd
      change (∫ Z, A i j * inner ℝ (draw r (g i) Z) (draw r (g j) Z) ∂gaussianMatrix r n) =
        b * (A i j * inner ℝ (f i) (f j))
      rw [integral_const_mul]
      change A i j * grothendieckExpectation r n (g i) (g j) = _
      rw [matrix_grothendieck_identity r n hr _ _ (hg _) (hg _),e i j adj,mul_left_comm]
  have ae : ∀ᵐ Z ∂(gaussianMatrix r n), ∀ i, ‖sample Z i‖ = 1 :=
    ae_all_iff.mpr fun i => ae_draw hr _ (hg _)
  calc
    _ = ∫ Z, ∑ d ∈ G.edgeFinset, val d Z ∂gaussianMatrix r n := by
      rw [integral_finsetSum _ integ]
      change b * (∑ d ∈ G.edgeFinset, part A hA f d) = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun d hd => (av d hd).symm)
    _ ≤ ∫ _Z, sdpRank r G A hA ∂gaussianMatrix r n := by
      refine integral_mono_ae (integrable_finsetSum _ integ) (integrable_const _) ?_
      filter_upwards [ae] with Z hz
      exact rank_le A hA _ hz
    _ = _ := by simp

end
end Grothendieck.Estimate

namespace Grothendieck.Estimate
noncomputable section
open Set Filter Topology MeasureTheory
open Grothendieck.Inverse
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r n : ℕ}

theorem score_bound (hr : 1 ≤ r) (hne : ∃ u v, G.Adj u v)
    (A : V → V → ℝ) (hA : ∀ u v, A u v = A v u) (f : V → L2) (hf : ∀ i, ‖f i‖ = 1) :
    beta r G * edgeSum G A hA f ≤ sdpRank r G A hA := by
  obtain ⟨a,ha⟩ := Construct.realize (Matrix.posSemidef_gram ℝ f)
  simp only [Matrix.gram_apply] at ha
  have na : ∀ i, ‖a i‖ = 1 := by
    intro i
    have h := ha i i
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hf,one_pow] at h
    nlinarith [norm_nonneg (a i)]
  obtain ⟨g,hg,eg⟩ := vector_construction r hr G hne a na
  apply weighted A hA hr f (fun i => toFin (g i)) (by intro i;rw [toFin_norm,hg])
  intro i j hij
  rw [toFin_inner,eg _ _ hij,ha]

theorem result (hr : 1 ≤ r) (hne : ∃ u v, G.Adj u v) :
    grothendieckConstant r G ≤ (beta r G)⁻¹ := by
  have p := (beta_data hr hne).1
  let S := {K : ℝ | ∀ (A : V → V → ℝ) (hA : ∀ u v, A u v = A v u),
    sdpInf G A hA ≤ K * sdpRank r G A hA}
  change sInf S ≤ _
  by_cases h : BddBelow S
  · apply csInf_le h
    intro A hA
    unfold sdpInf
    let u : L2 := lp.single (E := fun _ : ℕ => ℝ) 2 0 1
    have un : ‖u‖ = 1 := by
      unfold u
      rw [lp.norm_single (by norm_num),norm_one]
    refine csSup_le ⟨_,fun _ => u,fun _ => un,rfl⟩ ?_
    rintro _ ⟨f,hf,rfl⟩
    exact (le_inv_mul_iff₀ p).mpr (score_bound hr hne A hA f hf)
  rw [Real.sInf_of_not_bddBelow h]
  exact (inv_pos.mpr p).le

end
end Grothendieck.Estimate

open Grothendieck

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hne : ∃ u v, G.Adj u v) (r : ℕ) (hr : 1 ≤ r) :
    grothendieckConstant r G ≤ (beta r G)⁻¹ := by
  exact Grothendieck.Estimate.result hr hne


