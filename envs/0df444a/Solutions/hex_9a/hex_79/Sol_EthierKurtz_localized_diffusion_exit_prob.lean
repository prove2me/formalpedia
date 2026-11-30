-- Prove2me | solution 1 for EthierKurtz.localized_diffusion_exit_prob
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:32:53.253913+00:00
-- url     : https://prove2.me/submissions/f7372b70-b448-4d00-9f09-4f1e6b6cf0d8

import Theorems.hex_d4.hex_78.Thm_EthierKurtz_isContinuousDiffusionLaw_of_bcf_tests
import Theorems.hex_13.hex_0c.Thm_EthierKurtz_LDE_path_disintegration

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace EthierKurtz.LDE

section gen
variable {d : ℕ}

lemma contDiff_fderiv_apply {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (v : EuclideanSpace ℝ (Fin d)) : ContDiff ℝ ∞ (fun y => fderiv ℝ f y v) :=
  (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

lemma gen_continuous {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : Continuous a) (hb : Continuous b)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (diffusionMatrixOperator a b f) := by
  unfold diffusionMatrixOperator
  refine Continuous.add (continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => ?_)) ?_
  · refine Continuous.mul ?_ ?_
    · exact (continuous_apply_apply i j).comp ha
    · exact (contDiff_fderiv_apply (contDiff_fderiv_apply hf _) _).continuous
  · have h1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
    exact h1.clm_apply hb

/-- the generator is local -/
lemma gen_congr {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hfg : ∀ x ∈ U, f x = g x) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    diffusionMatrixOperator a b f x = diffusionMatrixOperator a b g x := by
  have hev : ∀ y ∈ U, f =ᶠ[𝓝 y] g := fun y hy =>
    Filter.eventually_of_mem (hU.mem_nhds hy) hfg
  have h1 : fderiv ℝ f x = fderiv ℝ g x := (hev x hx).fderiv_eq
  have h2 : ∀ j, fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x =
      fderiv ℝ (fun y => fderiv ℝ g y (EuclideanSpace.single j 1)) x := by
    intro j
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [(hev y hy).fderiv_eq]
  unfold diffusionMatrixOperator
  simp only [h1, h2]

lemma gen_support_subset {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Function.support (diffusionMatrixOperator a b f) ⊆ tsupport f := by
  intro x hx
  by_contra hxs
  apply hx
  rw [gen_congr (g := fun _ => 0) (isClosed_tsupport f).isOpen_compl
    (fun y hy => image_eq_zero_of_notMem_tsupport hy) hxs]
  simp [diffusionMatrixOperator]

lemma gen_bounded {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : Continuous a) (hb : Continuous b)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ C, ∀ x, ‖diffusionMatrixOperator a b f x‖ ≤ C :=
  (gen_continuous ha hb hf).bounded_above_of_compact_support (hfc.mono' (gen_support_subset f))

lemma fun_bounded {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) : ∃ C, ∀ x, ‖f x‖ ≤ C :=
  hf.continuous.bounded_above_of_compact_support hfc

/-- cutoff: a smooth function supported in `ball 0 r` agreeing with `f` on `ball 0 r''`. -/
lemma exists_cutoff {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    {r'' r : ℝ} (h0 : 0 < r'') (hr : r'' < r) :
    ∃ g : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ g ∧ tsupport g ⊆ Metric.ball 0 r ∧
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r'', g x = f x := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    ⟨r'', (r'' + r) / 2, h0, by linarith⟩
  refine ⟨fun x => χ x * f x, χ.contDiff.mul hf, ?_, fun x hx => ?_⟩
  · refine (tsupport_mul_subset_left).trans ?_
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball (by simp only [χ]; linarith)
  · show χ x * f x = f x
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), one_mul]

end gen

section incr
variable {d : ℕ}

/-- martingale-problem increment along a path -/
noncomputable def incr (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (u v : ℝ≥0) : ℝ :=
  f (z v) - f (z u) - ∫ w in (u : ℝ)..(v : ℝ), diffusionMatrixOperator a b f (z w.toNNReal)

variable {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {z : ℝ≥0 → EuclideanSpace ℝ (Fin d)}

lemma incr_self (u : ℝ≥0) : incr a b f z u u = 0 := by simp [incr]

lemma cont_integrand (ha : Continuous a) (hb : Continuous b) (hf : ContDiff ℝ ∞ f)
    (hz : Continuous z) :
    Continuous (fun w : ℝ => diffusionMatrixOperator a b f (z w.toNNReal)) :=
  (gen_continuous ha hb hf).comp (hz.comp continuous_real_toNNReal)

lemma incr_add (ha : Continuous a) (hb : Continuous b) (hf : ContDiff ℝ ∞ f)
    (hz : Continuous z) (u v w : ℝ≥0) :
    incr a b f z u v + incr a b f z v w = incr a b f z u w := by
  have hc := cont_integrand ha hb hf hz
  have key := intervalIntegral.integral_add_adjacent_intervals (a := (u : ℝ)) (b := (v : ℝ))
    (c := (w : ℝ)) (μ := volume) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  simp only [incr]
  rw [← key]
  ring

lemma incr_split (ha : Continuous a) (hb : Continuous b) (hf : ContDiff ℝ ∞ f)
    (hz : Continuous z) {s t : ℝ≥0} (hst : s ≤ t) (c : ℝ≥0) :
    incr a b f z s t = incr a b f z (min s c) (min t c) + incr a b f z (max s c) (max t c) := by
  rcases le_total c s with h1 | h1
  · rw [min_eq_right h1, min_eq_right (h1.trans hst), max_eq_left h1,
      max_eq_left (h1.trans hst), incr_self, zero_add]
  rcases le_total c t with h2 | h2
  · rw [min_eq_left h1, min_eq_right h2, max_eq_right h1, max_eq_left h2,
      incr_add ha hb hf hz]
  · rw [min_eq_left h1, min_eq_left h2, max_eq_right h1, max_eq_right h2, incr_self, add_zero]

lemma incr_shift (u v c : ℝ≥0) :
    incr a b f z (u + c) (v + c) = incr a b f (fun w => z (w + c)) u v := by
  simp only [incr]
  congr 1
  rw [NNReal.coe_add, NNReal.coe_add,
    ← intervalIntegral.integral_comp_add_right (fun w : ℝ =>
      diffusionMatrixOperator a b f (z w.toNNReal)) (c : ℝ)]
  refine intervalIntegral.integral_congr fun w hw => ?_
  have hw0 : 0 ≤ w := by
    rcases Set.mem_uIcc.1 hw with h | h
    · exact le_trans (NNReal.coe_nonneg u) h.1
    · exact le_trans (NNReal.coe_nonneg v) h.1
  rw [Real.toNNReal_add hw0 (NNReal.coe_nonneg c), Real.toNNReal_coe]

lemma incr_congr {g : EuclideanSpace ℝ (Fin d) → ℝ} {z' : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ≥0} (huv : u ≤ v)
    (h : ∀ w, u ≤ w → w ≤ v → f (z w) = g (z' w) ∧
      diffusionMatrixOperator a b f (z w) = diffusionMatrixOperator a b g (z' w)) :
    incr a b f z u v = incr a b g z' u v := by
  simp only [incr]
  rw [(h v huv le_rfl).1, (h u le_rfl huv).1]
  congr 1
  refine intervalIntegral.integral_congr fun w hw => ?_
  rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 huv)] at hw
  have hw0 : 0 ≤ w := le_trans (NNReal.coe_nonneg u) hw.1
  refine (h w.toNNReal ?_ ?_).2
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hw0]; exact hw.1
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hw0]; exact hw.2

lemma incr_bound {B B' : ℝ} (hB : ∀ x, ‖f x‖ ≤ B)
    (hB' : ∀ x, ‖diffusionMatrixOperator a b f x‖ ≤ B') {u v : ℝ≥0} (T : ℝ≥0)
    (hu : u ≤ T) (hv : v ≤ T) :
    |incr a b f z u v| ≤ 2 * B + B' * T := by
  simp only [incr]
  have h1 : |∫ w in (u : ℝ)..(v : ℝ), diffusionMatrixOperator a b f (z w.toNNReal)| ≤
      B' * |(v : ℝ) - u| := by
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun w _ => hB' _
  have h2 : |(v : ℝ) - u| ≤ T := by
    rw [abs_le]; constructor <;> linarith [NNReal.coe_le_coe.2 hu, NNReal.coe_le_coe.2 hv,
      NNReal.coe_nonneg u, NNReal.coe_nonneg v]
  have hB'0 : 0 ≤ B' := le_trans (norm_nonneg _) (hB' 0)
  have e1 := hB (z v); have e2 := hB (z u)
  rw [Real.norm_eq_abs] at e1 e2
  calc _ ≤ |f (z v)| + |f (z u)| + |∫ w in (u : ℝ)..(v : ℝ),
        diffusionMatrixOperator a b f (z w.toNNReal)| := by
          have := abs_sub (f (z v) - f (z u)) (∫ w in (u : ℝ)..(v : ℝ),
            diffusionMatrixOperator a b f (z w.toNNReal))
          have := abs_sub (f (z v)) (f (z u))
          linarith
    _ ≤ B + B + B' * T := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_left h2 hB'0)
    _ = 2 * B + B' * T := by ring

end incr

section meas
variable {α : Type*} [MeasurableSpace α] {F : Type*} [NormedAddCommGroup F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

lemma measurable_path_eval {z : α → ℝ≥0 → F} (hc : ∀ x, Continuous (z x))
    (hm : ∀ u, Measurable fun x => z x u) {c : α → ℝ≥0} (hcm : Measurable c) :
    Measurable fun x => z x (c x) := by
  have : Measurable (Function.uncurry fun (u : ℝ≥0) (x : α) => z x u) :=
    measurable_uncurry_of_continuous_of_measurable (fun x => hc x) hm
  exact this.comp (hcm.prodMk measurable_id)

lemma measurable_path_integral {d : ℕ} {z : α → ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hc : ∀ x, Continuous (z x)) (hm : ∀ u, Measurable fun x => z x u)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ)
    {p q : α → ℝ} (hp : Measurable p) (hq : Measurable q) :
    Measurable fun x => ∫ w in (p x)..(q x), φ (z x w.toNNReal) := by
  have hj : Measurable (Function.uncurry fun (w : ℝ) (x : α) => φ (z x w.toNNReal)) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun x => hφ.comp ((hc x).comp continuous_real_toNNReal))
      (fun w => hφ.measurable.comp (hm _))
  have hj' : StronglyMeasurable (Function.uncurry fun (x : α) (w : ℝ) => φ (z x w.toNNReal)) :=
    (hj.comp measurable_swap).stronglyMeasurable
  let H : ℝ → α → ℝ := fun v x => ∫ w in (0 : ℝ)..v, φ (z x w.toNNReal)
  have hHm : ∀ v, Measurable (H v) := by
    intro v
    simp only [H, intervalIntegral]
    exact (hj'.integral_prod_right' (ν := volume.restrict (Set.Ioc 0 v))
      |>.measurable).sub (hj'.integral_prod_right' (ν := volume.restrict (Set.Ioc v 0))
      |>.measurable)
  have hHc : ∀ x, Continuous fun v => H v x := fun x =>
    intervalIntegral.continuous_primitive (fun p q =>
      (hφ.comp ((hc x).comp continuous_real_toNNReal)).intervalIntegrable p q) 0
  have hHj : Measurable (Function.uncurry H) :=
    measurable_uncurry_of_continuous_of_measurable hHc hHm
  have e : (fun x => ∫ w in (p x)..(q x), φ (z x w.toNNReal)) =
      fun x => H (q x) x - H (p x) x := by
    funext x
    simp only [H]
    rw [intervalIntegral.integral_interval_sub_left]
    · exact (hφ.comp ((hc x).comp continuous_real_toNNReal)).intervalIntegrable _ _
    · exact (hφ.comp ((hc x).comp continuous_real_toNNReal)).intervalIntegrable _ _
  rw [e]
  exact (hHj.comp (hq.prodMk measurable_id)).sub (hHj.comp (hp.prodMk measurable_id))

lemma measurable_incr {d : ℕ} {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : Continuous a) (hb : Continuous b)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    {z : α → ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hc : ∀ x, Continuous (z x)) (hm : ∀ u, Measurable fun x => z x u)
    {p q : α → ℝ≥0} (hp : Measurable p) (hq : Measurable q) :
    Measurable fun x => incr a b f (z x) (p x) (q x) := by
  simp only [incr]
  refine ((hf.continuous.measurable.comp (measurable_path_eval hc hm hq)).sub
    (hf.continuous.measurable.comp (measurable_path_eval hc hm hp))).sub ?_
  exact measurable_path_integral hc hm (gen_continuous ha hb hf)
    (measurable_coe_nnreal_real.comp hp) (measurable_coe_nnreal_real.comp hq)

end meas

end EthierKurtz.LDE


set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace EthierKurtz.LDE

section dyadic
variable {F : Type*} [NormedAddCommGroup F]

/-- dyadic time -/
noncomputable def dy (m k : ℕ) : ℝ≥0 := (k : ℝ≥0) / 2 ^ m

/-- grid cap -/
noncomputable def Nm (T : ℝ≥0) (m : ℕ) : ℕ := ⌈(T : ℝ) * 2 ^ m⌉₊

lemma dy_mono (m : ℕ) {k l : ℕ} (h : k ≤ l) : dy m k ≤ dy m l := by
  unfold dy; gcongr

lemma dy_two_mul (m k : ℕ) : dy (m + 1) (2 * k) = dy m k := by
  unfold dy; rw [pow_succ]; push_cast; field_simp

lemma coe_dy (m k : ℕ) : (dy m k : ℝ) = k / 2 ^ m := by simp [dy]

lemma Nm_succ (T : ℝ≥0) (m : ℕ) : Nm T (m + 1) ≤ 2 * Nm T m := by
  unfold Nm
  rw [Nat.ceil_le]; push_cast
  have := Nat.le_ceil ((T : ℝ) * 2 ^ m)
  rw [pow_succ]; nlinarith

lemma T_le_dy_Nm (T : ℝ≥0) (m : ℕ) : T ≤ dy m (Nm T m) := by
  rw [← NNReal.coe_le_coe, coe_dy, le_div_iff₀ (by positivity)]
  exact Nat.le_ceil _

lemma dy_Nm_le (T : ℝ≥0) (m : ℕ) : (dy m (Nm T m) : ℝ) ≤ T + 1 / 2 ^ m := by
  rw [coe_dy, div_le_iff₀ (by positivity), add_mul, one_div_mul_cancel (by positivity)]
  have := Nat.ceil_lt_add_one (show 0 ≤ (T : ℝ) * 2 ^ m by positivity)
  unfold Nm; linarith

open Classical in
/-- first level-`m` dyadic index at which the path has norm `≥ r'` (capped at `Nm T m`) -/
noncomputable def kst (y : ℝ≥0 → F) (r' : ℝ) (T : ℝ≥0) (m : ℕ) : ℕ :=
  Nat.find (⟨Nm T m, Or.inr le_rfl⟩ : ∃ k, r' ≤ ‖y (dy m k)‖ ∨ Nm T m ≤ k)

/-- level-`m` dyadic exit time -/
noncomputable def rhom (y : ℝ≥0 → F) (r' : ℝ) (T : ℝ≥0) (m : ℕ) : ℝ≥0 := dy m (kst y r' T m)

/-- dyadic exit time (capped at `T`) -/
noncomputable def rho (y : ℝ≥0 → F) (r' : ℝ) (T : ℝ≥0) : ℝ≥0 := ⨅ m, rhom y r' T m

variable {y : ℝ≥0 → F} {r' : ℝ} {T : ℝ≥0}

lemma kst_spec (m : ℕ) : r' ≤ ‖y (dy m (kst y r' T m))‖ ∨ Nm T m ≤ kst y r' T m := by
  classical
  unfold kst; convert Nat.find_spec (⟨Nm T m, Or.inr le_rfl⟩ : ∃ k, r' ≤ ‖y (dy m k)‖ ∨ Nm T m ≤ k)

lemma kst_le_of {m k : ℕ} (h : r' ≤ ‖y (dy m k)‖ ∨ Nm T m ≤ k) : kst y r' T m ≤ k := by
  classical
  unfold kst; convert Nat.find_min' (⟨Nm T m, Or.inr le_rfl⟩ : ∃ k, r' ≤ ‖y (dy m k)‖ ∨ Nm T m ≤ k) h

lemma lt_kst_iff {m k : ℕ} : k < kst y r' T m ↔ ∀ j ≤ k, ‖y (dy m j)‖ < r' ∧ j < Nm T m := by
  constructor
  · intro hk j hj
    by_contra hc
    rw [not_and_or, not_lt, not_lt] at hc
    exact absurd (kst_le_of hc) (by omega)
  · intro h
    by_contra hc
    rw [not_lt] at hc
    have := h _ hc
    rcases kst_spec (y := y) (r' := r') (T := T) m with h1 | h1
    · linarith [this.1]
    · omega

lemma kst_le_Nm (m : ℕ) : kst y r' T m ≤ Nm T m := kst_le_of (Or.inr le_rfl)

lemma kst_succ_le (m : ℕ) : kst y r' T (m + 1) ≤ 2 * kst y r' T m := by
  apply kst_le_of
  rw [dy_two_mul]
  rcases kst_spec (y := y) (r' := r') (T := T) m with h | h
  · exact Or.inl h
  · exact Or.inr ((Nm_succ T m).trans (by omega))

lemma rhom_antitone : Antitone (rhom y r' T) := by
  refine antitone_nat_of_succ_le fun m => ?_
  unfold rhom
  calc dy (m + 1) (kst y r' T (m + 1)) ≤ dy (m + 1) (2 * kst y r' T m) := dy_mono _ (kst_succ_le m)
    _ = dy m (kst y r' T m) := dy_two_mul _ _

lemma tendsto_rhom : Tendsto (rhom y r' T) atTop (𝓝 (rho y r' T)) :=
  tendsto_atTop_ciInf rhom_antitone ⟨0, fun _ _ => bot_le⟩

lemma rho_le_rhom (m : ℕ) : rho y r' T ≤ rhom y r' T m :=
  ciInf_le ⟨0, fun _ _ => bot_le⟩ m

lemma rhom_le (m : ℕ) : rhom y r' T m ≤ dy m (Nm T m) := dy_mono _ (kst_le_Nm m)

lemma rho_le_T : rho y r' T ≤ T := by
  rw [← NNReal.coe_le_coe]
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have h1 := NNReal.coe_le_coe.2 ((rho_le_rhom (y := y) (r' := r') (T := T) m).trans (rhom_le m))
  have h2 := dy_Nm_le T m
  rw [one_div_pow] at hm
  have : (1 : ℝ) / 2 ^ m = (1 / 2) ^ m := by rw [one_div_pow]
  linarith

lemma norm_le_of_lt_rho (hy : Continuous y) {u : ℝ≥0} (hu : u < rho y r' T) : ‖y u‖ ≤ r' := by
  by_contra hc
  rw [not_le] at hc
  have hopen : IsOpen {v : ℝ≥0 | r' < ‖y v‖} := isOpen_lt continuous_const (continuous_norm.comp hy)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen u hc
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  set k := ⌊(u : ℝ) * 2 ^ m⌋₊ with hk
  have hv1 : dy m k ≤ u := by
    rw [← NNReal.coe_le_coe, coe_dy, div_le_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)
  have hv2 : (u : ℝ) - dy m k < δ := by
    rw [coe_dy]
    have h1 := Nat.lt_floor_add_one ((u : ℝ) * 2 ^ m)
    have h2 : (u : ℝ) - k / 2 ^ m < 1 / 2 ^ m := by
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ (by positivity)]; linarith
    rw [one_div_pow] at hm
    have : (1 : ℝ) / 2 ^ m = (1 / 2) ^ m := by rw [one_div_pow]
    linarith
  have hmem : dy m k ∈ Metric.ball u δ := by
    rw [Metric.mem_ball, NNReal.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hv1))]
    exact hv2
  have hk' := kst_le_of (T := T) (Or.inl (hball hmem).le)
  have : rhom y r' T m ≤ u := (dy_mono m hk').trans hv1
  exact absurd ((rho_le_rhom m).trans this) (not_le.2 hu)

lemma norm_le_of_le_rho (hy : Continuous y) (hpos : 0 < rho y r' T) {u : ℝ≥0}
    (hu : u ≤ rho y r' T) : ‖y u‖ ≤ r' := by
  rcases hu.lt_or_eq with hu | hu
  · exact norm_le_of_lt_rho hy hu
  · subst hu
    have hne : (𝓝[<] rho y r' T).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
    have ht : Tendsto (fun v => ‖y v‖) (𝓝[<] rho y r' T) (𝓝 ‖y (rho y r' T)‖) :=
      ((continuous_norm.comp hy).tendsto _).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto ht (eventually_nhdsWithin_of_forall fun v hv => norm_le_of_lt_rho hy hv)

lemma le_norm_rho (hy : Continuous y) (hT : rho y r' T < T) : r' ≤ ‖y (rho y r' T)‖ := by
  have ht : Tendsto (fun m => ‖y (rhom y r' T m)‖) atTop (𝓝 ‖y (rho y r' T)‖) :=
    ((continuous_norm.comp hy).tendsto _).comp tendsto_rhom
  refine ge_of_tendsto ht ?_
  filter_upwards [tendsto_rhom.eventually (gt_mem_nhds hT)] with m hm
  rcases kst_spec (y := y) (r' := r') (T := T) m with h | h
  · exact h
  · exfalso
    have := (dy_mono m h).trans_lt hm
    exact absurd (T_le_dy_Nm T m) (not_le.2 this)

end dyadic

section dmeas
variable {Λ : Type*} [MeasurableSpace Λ] {d : ℕ}
  {Y : ℝ≥0 → Λ → EuclideanSpace ℝ (Fin d)}

lemma measurable_kst (hY : ∀ t, Measurable (Y t)) (r' : ℝ) (T : ℝ≥0) (m : ℕ) :
    Measurable fun l => kst (fun t => Y t l) r' T m := by
  classical
  unfold kst
  refine measurable_find _ fun k => ?_
  exact (measurableSet_le measurable_const ((hY _).norm)).union (MeasurableSet.const _)

lemma measurable_rhom (hY : ∀ t, Measurable (Y t)) (r' : ℝ) (T : ℝ≥0) (m : ℕ) :
    Measurable fun l => rhom (fun t => Y t l) r' T m :=
  (measurable_from_nat (f := dy m)).comp (measurable_kst hY r' T m)

lemma measurable_rho (hY : ∀ t, Measurable (Y t)) (r' : ℝ) (T : ℝ≥0) :
    Measurable fun l => rho (fun t => Y t l) r' T :=
  measurable_of_tendsto_metrizable (fun m => measurable_rhom hY r' T m)
    (tendsto_pi_nhds.2 fun _ => tendsto_rhom)

end dmeas

end EthierKurtz.LDE


set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace EthierKurtz.LDE

section helpers
variable {α : Type*} [MeasurableSpace α]

lemma int_zero_of_lim {μ : Measure α} [IsFiniteMeasure μ] {F : ℕ → α → ℝ} {f : α → ℝ} (C : ℝ)
    (hm : ∀ n, AEStronglyMeasurable (F n) μ) (hb : ∀ n x, |F n x| ≤ C)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (h0 : ∀ n, ∫ x, F n x ∂μ = 0) : ∫ x, f x ∂μ = 0 := by
  have := tendsto_integral_of_dominated_convergence (fun _ => C) hm (integrable_const C)
    (fun n => Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb n x) hl
  simp only [h0] at this
  exact (tendsto_nhds_unique this tendsto_const_nhds).symm.symm

lemma prod_bcf_bound {E : Type*} [TopologicalSpace E] {k : ℕ} (h : Fin k → BoundedContinuousFunction E ℝ)
    (x : Fin k → E) : |∏ i, h i (x i)| ≤ ∏ i, ‖h i‖ := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => by
    rw [← Real.norm_eq_abs]; exact (h i).norm_coe_le_norm _)

lemma prod_bcf_nonneg {E : Type*} [TopologicalSpace E] {k : ℕ}
    (h : Fin k → BoundedContinuousFunction E ℝ) : 0 ≤ ∏ i, ‖h i‖ :=
  Finset.prod_nonneg fun i _ => norm_nonneg _

end helpers

section part1
variable {Λ : Type*} [MeasurableSpace Λ] {d : ℕ}
  {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : Measure Λ} [IsProbabilityMeasure Q] {Y : ℝ≥0 → Λ → EuclideanSpace ℝ (Fin d)}
  {g : EuclideanSpace ℝ (Fin d) → ℝ}

/-- ramp approximations of the indicator of the open ball -/
noncomputable def psiF (r' : ℝ) (n : ℕ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  min 1 (max 0 (((n : ℝ) + 1) * (r' - ‖y‖)))

lemma psiF_cont (r' : ℝ) (n : ℕ) : Continuous (psiF (d := d) r' n) := by
  unfold psiF; fun_prop

lemma psiF_bound (r' : ℝ) (n : ℕ) (y : EuclideanSpace ℝ (Fin d)) : ‖psiF r' n y‖ ≤ 1 := by
  unfold psiF
  rw [Real.norm_eq_abs, abs_le]; constructor
  · exact le_trans (by norm_num) (le_min (by norm_num) (le_max_left _ _))
  · exact min_le_left _ _

noncomputable def psi (r' : ℝ) (n : ℕ) : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (psiF r' n) (psiF_cont r' n) 1 (psiF_bound r' n)

lemma tendsto_psi (r' : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n => psi r' n y) atTop (𝓝 (if ‖y‖ < r' then 1 else 0)) := by
  simp only [psi, BoundedContinuousFunction.coe_ofNormedAddCommGroup, psiF]
  split_ifs with h
  · have hpos : 0 < r' - ‖y‖ := by linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (r' - ‖y‖))
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
    have : 1 ≤ ((n : ℝ) + 1) * (r' - ‖y‖) := by
      rw [div_lt_iff₀ hpos] at hN
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    show (1 : ℝ) = min 1 (max 0 (((n : ℝ) + 1) * (r' - ‖y‖)))
    rw [max_eq_right (by linarith), min_eq_left this]
  · rw [not_lt] at h
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    show (0 : ℝ) = min 1 (max 0 (((n : ℝ) + 1) * (r' - ‖y‖)))
    rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)), min_eq_right
      (by norm_num)]

/-- martingale identity with extra indicator tests of the open ball -/
lemma mart_indicator (ha : Continuous a) (hb : Continuous b)
    (hYm : ∀ t, Measurable (Y t)) (hYc : ∀ l, Continuous fun t => Y t l)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hmg : ∀ s t : ℝ≥0, s ≤ t → ∀ (k : ℕ) (q : Fin k → ℝ≥0), (∀ i, q i ≤ s) →
      ∀ h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
      ∫ l, incr a b g (fun u => Y u l) s t * ∏ i, h i (Y (q i) l) ∂Q = 0)
    (r' : ℝ) {s t : ℝ≥0} (hst : s ≤ t) {k : ℕ} (q : Fin k → ℝ≥0) (hq : ∀ i, q i ≤ s)
    (h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ)
    {n : ℕ} (p : Fin n → ℝ≥0) (hp : ∀ j, p j ≤ s) :
    ∫ l, incr a b g (fun u => Y u l) s t * ((∏ i, h i (Y (q i) l)) *
      ∏ j, (if ‖Y (p j) l‖ < r' then (1 : ℝ) else 0)) ∂Q = 0 := by
  obtain ⟨B, hB⟩ := fun_bounded hg hgc
  obtain ⟨B', hB'⟩ := gen_bounded (a := a) (b := b) ha hb hg hgc
  have hmI : Measurable fun l => incr a b g (fun u => Y u l) s t :=
    measurable_incr ha hb hg hYc (fun u => hYm u) measurable_const measurable_const
  refine int_zero_of_lim ((2 * B + B' * t) * ∏ i, ‖h i‖)
    (F := fun N l => incr a b g (fun u => Y u l) s t * ((∏ i, h i (Y (q i) l)) *
      ∏ j, psi r' N (Y (p j) l))) ?_ ?_ ?_ ?_
  · intro N
    refine (hmI.mul ((Finset.measurable_prod _ fun i _ =>
      (h i).continuous.measurable.comp (hYm _)).mul (Finset.measurable_prod _ fun j _ =>
      (psi r' N).continuous.measurable.comp (hYm _)))).aestronglyMeasurable
  · intro N l
    rw [abs_mul, abs_mul]
    have h1 := incr_bound (z := fun u => Y u l) hB hB' t hst le_rfl
    have h2 := prod_bcf_bound h (fun i => Y (q i) l)
    have h3 : |∏ j, psi r' N (Y (p j) l)| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun j _ => by
        rw [← Real.norm_eq_abs]; exact psiF_bound r' N _)
    have h4 := prod_bcf_nonneg h
    calc _ ≤ (2 * B + B' * t) * ((∏ i, ‖h i‖) * 1) := by
          gcongr
          · exact le_trans (abs_nonneg _) h1
    _ = _ := by ring
  · refine Eventually.of_forall fun l => ?_
    refine tendsto_const_nhds.mul (tendsto_const_nhds.mul ?_)
    exact tendsto_finset_prod _ fun j _ => tendsto_psi r' _
  · intro N
    have := hmg s t hst (k + n) (Fin.append q p) (fun i => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simpa using hq i
      · simpa using hp j) (Fin.append h (fun _ => psi r' N))
    rw [← this]
    congr 1; funext l
    rw [Fin.prod_univ_add]
    simp

end part1

end EthierKurtz.LDE


set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace EthierKurtz.LDE

section part1b
variable {Λ : Type*} [MeasurableSpace Λ] {d : ℕ}
  {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : Measure Λ} [IsProbabilityMeasure Q] {Y : ℝ≥0 → Λ → EuclideanSpace ℝ (Fin d)}
  {g : EuclideanSpace ℝ (Fin d) → ℝ}

lemma telescope (ha : Continuous a) (hb : Continuous b) (hg : ContDiff ℝ ∞ g)
    {z : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hz : Continuous z) (c : ℕ → ℝ≥0) (N : ℕ) :
    ∀ K : ℕ, ∑ k ∈ Finset.range K, incr a b g z (c (min k N)) (c (min (k + 1) N)) =
      incr a b g z (c 0) (c (min K N)) := by
  intro K
  induction K with
  | zero => simp [incr_self]
  | succ K ih => rw [Finset.sum_range_succ, ih, incr_add ha hb hg hz]

/-- discrete optional stopping at the level-`m` dyadic exit time -/
lemma mart_rhom (ha : Continuous a) (hb : Continuous b)
    (hYm : ∀ t, Measurable (Y t)) (hYc : ∀ l, Continuous fun t => Y t l)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hmg : ∀ s t : ℝ≥0, s ≤ t → ∀ (k : ℕ) (q : Fin k → ℝ≥0), (∀ i, q i ≤ s) →
      ∀ h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
      ∫ l, incr a b g (fun u => Y u l) s t * ∏ i, h i (Y (q i) l) ∂Q = 0)
    (r' : ℝ) (T : ℝ≥0) (m : ℕ) {s t : ℝ≥0} (hst : s ≤ t) {k : ℕ} (q : Fin k → ℝ≥0)
    (hq : ∀ i, q i ≤ s) (h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ) :
    ∫ l, incr a b g (fun u => Y u l) (min s (rhom (fun u => Y u l) r' T m))
      (min t (rhom (fun u => Y u l) r' T m)) * ∏ i, h i (Y (q i) l) ∂Q = 0 := by
  obtain ⟨B, hB⟩ := fun_bounded hg hgc
  obtain ⟨B', hB'⟩ := gen_bounded (a := a) (b := b) ha hb hg hgc
  set cl : ℕ → ℝ≥0 := fun j => max s (min t (dy m j)) with hcl
  set K := Nm T m + 1
  have hpt : ∀ l, incr a b g (fun u => Y u l) (min s (rhom (fun u => Y u l) r' T m))
      (min t (rhom (fun u => Y u l) r' T m)) = ∑ j ∈ Finset.range K,
        (if j < kst (fun u => Y u l) r' T m then (1 : ℝ) else 0) *
          incr a b g (fun u => Y u l) (cl j) (cl (j + 1)) := by
    intro l
    set N := kst (fun u => Y u l) r' T m with hN
    have e1 : ∀ j, (if j < N then (1 : ℝ) else 0) * incr a b g (fun u => Y u l) (cl j) (cl (j + 1))
        = incr a b g (fun u => Y u l) (cl (min j N)) (cl (min (j + 1) N)) := by
      intro j
      split_ifs with hj
      · rw [one_mul, min_eq_left hj.le, min_eq_left (by omega)]
      · rw [zero_mul, min_eq_right (by omega), min_eq_right (by omega), incr_self]
    simp_rw [e1]
    have hNK : N ≤ K := by
      have := kst_le_Nm (y := fun u => Y u l) (r' := r') (T := T) m
      omega
    rw [telescope ha hb hg (hYc l) cl N K, min_eq_right hNK]
    have hc0 : cl 0 = s := by simp [hcl, dy]
    rw [hc0]
    show _ = incr a b g (fun u => Y u l) s (max s (min t (rhom (fun u => Y u l) r' T m)))
    rcases le_total (rhom (fun u => Y u l) r' T m) s with h1 | h1
    · rw [min_eq_right h1, min_eq_right (h1.trans hst), max_eq_left h1,
        incr_self, incr_self]
    · rw [min_eq_left h1, max_eq_right (le_min hst h1)]
  have hint : ∀ j, Integrable (fun l => ((if j < kst (fun u => Y u l) r' T m then (1 : ℝ) else 0) *
      incr a b g (fun u => Y u l) (cl j) (cl (j + 1))) * ∏ i, h i (Y (q i) l)) Q := by
    intro j
    refine Integrable.of_bound (C := 1 * (2 * B + B' * (max s t)) * ∏ i, ‖h i‖) ?_ ?_
    · refine (Measurable.mul (Measurable.mul ?_ ?_) (Finset.measurable_prod _ fun i _ =>
        (h i).continuous.measurable.comp (hYm _))).aestronglyMeasurable
      · exact Measurable.ite (measurableSet_lt measurable_const (measurable_kst hYm r' T m))
          measurable_const measurable_const
      · exact measurable_incr ha hb hg hYc (fun u => hYm u) measurable_const measurable_const
    · refine Eventually.of_forall fun l => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have e1 : |(if j < kst (fun u => Y u l) r' T m then (1 : ℝ) else 0)| ≤ 1 := by
        split_ifs <;> simp
      have e2 := incr_bound (z := fun u => Y u l) hB hB' (max s t)
        (max_le_max le_rfl (min_le_left t (dy m j)))
        (max_le_max le_rfl (min_le_left t (dy m (j + 1))))
      have e3 := prod_bcf_bound h (fun i => Y (q i) l)
      exact mul_le_mul (mul_le_mul e1 e2 (abs_nonneg _) zero_le_one) e3 (abs_nonneg _)
        (mul_nonneg zero_le_one (le_trans (abs_nonneg _) e2))
  simp_rw [hpt, Finset.sum_mul]
  rw [integral_finset_sum _ fun j _ => hint j]
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases lt_or_ge t (dy m j) with htj | htj
  · have e1 : cl j = t := by simp [hcl, min_eq_left htj.le, max_eq_right hst]
    have e2 : cl (j + 1) = t := by
      simp [hcl, min_eq_left (htj.le.trans (dy_mono m (Nat.le_succ j))), max_eq_right hst]
    simp [e1, e2, incr_self]
  · have hind : ∀ l, (if j < kst (fun u => Y u l) r' T m then (1 : ℝ) else 0) =
        (if j < Nm T m then (1 : ℝ) else 0) *
          ∏ i : Fin (j + 1), (if ‖Y (dy m i) l‖ < r' then (1 : ℝ) else 0) := by
      intro l
      rw [Fintype.prod_boole]
      by_cases hj : j < kst (fun u => Y u l) r' T m
      · have := lt_kst_iff.1 hj
        rw [if_pos hj, if_pos (this j le_rfl).2, if_pos (fun i : Fin (j + 1) => (this i.1 (by have := i.2; omega)).1), one_mul]
      · rw [if_neg hj]
        by_cases hjN : j < Nm T m
        · rw [if_pos hjN, one_mul, if_neg]
          intro hall
          apply hj
          rw [lt_kst_iff]
          intro i hi
          exact ⟨hall ⟨i, by omega⟩, by omega⟩
        · rw [if_neg hjN, zero_mul]
    have hsj : s ≤ cl j := le_max_left _ _
    have hjj : cl j ≤ cl (j + 1) := max_le_max le_rfl (min_le_min le_rfl (dy_mono m (by omega)))
    have := mart_indicator ha hb hYm hYc hg hgc hmg r' (hsj.trans hjj |> fun _ => hjj) q
      (fun i => (hq i).trans hsj) h (fun i : Fin (j + 1) => dy m i) (fun i => by
        refine le_trans (dy_mono m (show (i : ℕ) ≤ j by have := i.2; omega)) ?_
        exact le_trans (le_min htj le_rfl) (le_max_right _ _))
    calc _ = ∫ l, (if j < Nm T m then (1 : ℝ) else 0) *
          (incr a b g (fun u => Y u l) (cl j) (cl (j + 1)) * ((∏ i, h i (Y (q i) l)) *
            ∏ i : Fin (j + 1), (if ‖Y (dy m i) l‖ < r' then (1 : ℝ) else 0))) ∂Q := by
          congr 1; funext l; rw [hind]; ring
      _ = 0 := by rw [integral_const_mul, this, mul_zero]

end part1b

end EthierKurtz.LDE


set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace EthierKurtz.LDE

section part1c
variable {Λ : Type*} [MeasurableSpace Λ] {d : ℕ}
  {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : Measure Λ} [IsProbabilityMeasure Q] {Y : ℝ≥0 → Λ → EuclideanSpace ℝ (Fin d)}

lemma continuous_incr_of {X : Type*} [TopologicalSpace X] (ha : Continuous a) (hb : Continuous b)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ ∞ g)
    {z : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hz : Continuous z) {p q : X → ℝ≥0}
    (hp : Continuous p) (hq : Continuous q) :
    Continuous fun c => incr a b g z (p c) (q c) := by
  have hc := cont_integrand (f := g) ha hb hg hz
  have hprim : Continuous fun x : ℝ => ∫ w in (0 : ℝ)..x,
      diffusionMatrixOperator a b g (z w.toNNReal) :=
    intervalIntegral.continuous_primitive (fun u v => hc.intervalIntegrable u v) 0
  have e : (fun c => incr a b g z (p c) (q c)) = fun c => g (z (q c)) - g (z (p c)) -
      ((∫ w in (0 : ℝ)..(q c : ℝ), diffusionMatrixOperator a b g (z w.toNNReal)) -
        ∫ w in (0 : ℝ)..(p c : ℝ), diffusionMatrixOperator a b g (z w.toNNReal)) := by
    funext c
    simp only [incr]
    rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  rw [e]
  have hz' := hg.continuous.comp hz
  exact ((hz'.comp hq).sub (hz'.comp hp)).sub
    ((hprim.comp (NNReal.continuous_coe.comp hq)).sub (hprim.comp (NNReal.continuous_coe.comp hp)))

/-- optional stopping at the dyadic exit time for every compactly supported test function -/
lemma part1 (ha : Continuous a) (hb : Continuous b)
    (hYm : ∀ t, Measurable (Y t)) (hYc : ∀ l, Continuous fun t => Y t l) (r : ℝ)
    (hloc : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ f →
      tsupport f ⊆ Metric.ball 0 r →
      ∀ s t : ℝ≥0, s ≤ t → ∀ (k : ℕ) (q : Fin k → ℝ≥0), (∀ i, q i ≤ s) →
      ∀ h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
      ∫ w, (f (Y t w) - f (Y s w) -
          ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (Y u.toNNReal w)) *
        ∏ i, h i (Y (q i) w) ∂Q = 0)
    {r' : ℝ} (hr'0 : 0 < r') (hr' : r' < r) (T : ℝ≥0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    {s t : ℝ≥0} (hst : s ≤ t) {k : ℕ} (q : Fin k → ℝ≥0)
    (hq : ∀ i, q i ≤ s) (h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ) :
    ∫ l, incr a b f (fun u => Y u l) (min s (rho (fun u => Y u l) r' T))
      (min t (rho (fun u => Y u l) r' T)) * ∏ i, h i (Y (q i) l) ∂Q = 0 := by
  set r'' := (r' + r) / 2 with hr''
  have h1 : r' < r'' := by rw [hr'']; linarith
  have h2 : r'' < r := by rw [hr'']; linarith
  obtain ⟨g, hg, hgs, hgf⟩ := exists_cutoff hf (by linarith : 0 < r'') h2
  have hgc : HasCompactSupport g :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r).of_isClosed_subset (isClosed_tsupport _)
      (hgs.trans Metric.ball_subset_closedBall)
  have hmg : ∀ s t : ℝ≥0, s ≤ t → ∀ (k : ℕ) (q : Fin k → ℝ≥0), (∀ i, q i ≤ s) →
      ∀ h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
      ∫ l, incr a b g (fun u => Y u l) s t * ∏ i, h i (Y (q i) l) ∂Q = 0 :=
    fun s t hst k q hq h => hloc g hg hgs s t hst k q hq h
  -- convert to `g`
  have hconv : ∀ l, incr a b f (fun u => Y u l) (min s (rho (fun u => Y u l) r' T))
      (min t (rho (fun u => Y u l) r' T)) = incr a b g (fun u => Y u l)
        (min s (rho (fun u => Y u l) r' T)) (min t (rho (fun u => Y u l) r' T)) := by
    intro l
    set ρ := rho (fun u => Y u l) r' T with hρ
    rcases le_total ρ s with hs | hs
    · rw [min_eq_right hs, min_eq_right (hs.trans hst), incr_self, incr_self]
    · rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ ρ) with h0 | h0
      · rw [← h0, min_eq_right bot_le, min_eq_right bot_le, incr_self, incr_self]
      refine incr_congr (min_le_min_right _ hst) fun w _ hw => ?_
      have hwρ : w ≤ ρ := hw.trans (min_le_right _ _)
      have hn := norm_le_of_le_rho (hYc l) h0 hwρ
      have hmem : Y w l ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r'' := by
        rw [Metric.mem_ball, dist_zero_right]; linarith
      exact ⟨(hgf _ hmem).symm, gen_congr Metric.isOpen_ball (fun x hx => (hgf x hx).symm) hmem⟩
  simp_rw [hconv]
  obtain ⟨B, hB⟩ := fun_bounded hg hgc
  obtain ⟨B', hB'⟩ := gen_bounded (a := a) (b := b) ha hb hg hgc
  refine int_zero_of_lim ((2 * B + B' * t) * ∏ i, ‖h i‖)
    (F := fun m l => incr a b g (fun u => Y u l) (min s (rhom (fun u => Y u l) r' T m))
      (min t (rhom (fun u => Y u l) r' T m)) * ∏ i, h i (Y (q i) l)) ?_ ?_ ?_
    (fun m => mart_rhom ha hb hYm hYc hg hgc hmg r' T m hst q hq h)
  · intro m
    exact ((measurable_incr ha hb hg hYc (fun u => hYm u)
      (measurable_const.min (measurable_rhom hYm r' T m))
      (measurable_const.min (measurable_rhom hYm r' T m))).mul
      (Finset.measurable_prod _ fun i _ => (h i).continuous.measurable.comp (hYm _))).aestronglyMeasurable
  · intro m l
    rw [abs_mul]
    have e2 := incr_bound (z := fun u => Y u l) hB hB' t
      ((min_le_left s (rhom (fun u => Y u l) r' T m)).trans hst) (min_le_left t (rhom (fun u => Y u l) r' T m))
    exact mul_le_mul e2 (prod_bcf_bound h _) (abs_nonneg _) (le_trans (abs_nonneg _) e2)
  · refine Eventually.of_forall fun l => ?_
    refine Tendsto.mul ?_ tendsto_const_nhds
    have hc := continuous_incr_of (X := ℝ≥0) ha hb hg (hYc l) (p := fun c => min s c)
      (q := fun c => min t c) (continuous_const.min continuous_id) (continuous_const.min continuous_id)
    exact (hc.tendsto _).comp tendsto_rhom

end part1c

end EthierKurtz.LDE


set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace EthierKurtz.LDE

section decouple
variable {Λ : Type*} [MeasurableSpace Λ] {d : ℕ}

lemma integral_fst_compProd {Q : Measure Λ} [IsProbabilityMeasure Q]
    {β : Type*} [MeasurableSpace β] (κ : Kernel Λ β) [IsMarkovKernel κ]
    {F : Λ → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ l, |F l| ≤ C) :
    ∫ p, F p.1 ∂(Q ⊗ₘ κ) = ∫ l, F l ∂Q := by
  rw [Measure.integral_compProd]
  · simp
  · refine Integrable.of_bound (C := C) (hF.comp measurable_fst).aestronglyMeasurable ?_
    exact Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hC _

/-- decoupling through the disintegration kernel -/
lemma decouple {Q : Measure Λ} [IsProbabilityMeasure Q]
    (L' : Measure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x}) [IsProbabilityMeasure L']
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x})
    [IsMarkovKernel κ] {yh : Λ → EuclideanSpace ℝ (Fin d)} (hyh : Measurable yh)
    (hdis : (Q.map yh) ⊗ₘ κ = L'.map (fun w => (w.val 0, w)))
    {φ : Λ → ℝ} (hφ : Measurable φ) {C1 : ℝ} (hC1 : ∀ l, |φ l| ≤ C1)
    {Ψ : {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} → ℝ} (hΨ : Measurable Ψ)
    {C2 : ℝ} (hC2 : ∀ w, |Ψ w| ≤ C2)
    (horth : ∀ G : EuclideanSpace ℝ (Fin d) → ℝ, Measurable G → (∀ y, |G y| ≤ C2) →
      ∫ w, G (w.val 0) * Ψ w ∂L' = 0) :
    ∫ p, φ p.1 * Ψ p.2 ∂(Q ⊗ₘ κ.comap yh hyh) = 0 := by
  set Gf : EuclideanSpace ℝ (Fin d) → ℝ := fun y => ∫ w, Ψ w ∂κ y with hGf
  have hGm : Measurable Gf :=
    ((hΨ.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  have hGb : ∀ y, |Gf y| ≤ C2 := by
    intro y
    rw [← Real.norm_eq_abs]
    have := norm_integral_le_of_norm_le_const (μ := κ y) (C := C2)
      (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hC2 w)
    simpa using this
  have hC2' : 0 ≤ C2 := le_trans (abs_nonneg _) (hC2 ⟨fun _ => 0, continuous_const⟩)
  have hC1' : ∀ l, 0 ≤ C1 := fun l => le_trans (abs_nonneg _) (hC1 l)
  -- (i)
  have e1 : ∫ p, φ p.1 * Ψ p.2 ∂(Q ⊗ₘ κ.comap yh hyh) = ∫ l, φ l * Gf (yh l) ∂Q := by
    rw [Measure.integral_compProd]
    · congr 1; funext l
      rw [Kernel.comap_apply]; exact integral_const_mul (φ l) (fun w => Ψ w)
    · refine Integrable.of_bound (C := C1 * C2)
        ((hφ.comp measurable_fst).mul (hΨ.comp measurable_snd)).aestronglyMeasurable ?_
      exact Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hC1 _) (hC2 _) (abs_nonneg _) (hC1' p.1)
  -- (ii)
  have e2 : ∫ y, Gf y * Gf y ∂(Q.map yh) = 0 := by
    have h0 := horth Gf hGm hGb
    have hmeas : Measurable (fun w : {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} =>
        (w.val 0, w)) := ((measurable_pi_apply 0).comp measurable_subtype_coe).prodMk measurable_id
    have hint : Integrable (fun q : EuclideanSpace ℝ (Fin d) ×
        {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} => Gf q.1 * Ψ q.2)
        ((Q.map yh) ⊗ₘ κ) := by
      refine Integrable.of_bound (C := C2 * C2)
        ((hGm.comp measurable_fst).mul (hΨ.comp measurable_snd)).aestronglyMeasurable ?_
      exact Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hGb _) (hC2 _) (abs_nonneg _) hC2'
    have : ∫ q, Gf q.1 * Ψ q.2 ∂((Q.map yh) ⊗ₘ κ) = ∫ w, Gf (w.val 0) * Ψ w ∂L' := by
      rw [hdis, integral_map hmeas.aemeasurable]
      rw [← hdis]; exact hint.aestronglyMeasurable
    rw [Measure.integral_compProd hint] at this
    rw [← h0, ← this]
    congr 1; funext y
    exact (integral_const_mul (Gf y) (fun w => Ψ w)).symm
  -- (iii)
  have hint2 : Integrable (fun y => Gf y * Gf y) (Q.map yh) := by
    refine Integrable.of_bound (C := C2 * C2) (hGm.mul hGm).aestronglyMeasurable ?_
    exact Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hGb _) (hGb _) (abs_nonneg _) hC2'
  have h3 : (fun y => Gf y * Gf y) =ᵐ[Q.map yh] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun y => mul_self_nonneg _) hint2).1 e2
  have h4 : ∀ᵐ l ∂Q, Gf (yh l) = 0 := by
    have := ae_of_ae_map hyh.aemeasurable h3
    filter_upwards [this] with l hl
    exact mul_self_eq_zero.1 hl
  rw [e1]
  rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (by
    filter_upwards [h4] with l hl; simp [hl])]
  simp

end decouple

section misc

lemma prod_ite_split {k : ℕ} (p : Fin k → Prop) [DecidablePred p] (u v : Fin k → ℝ) :
    ∏ i, (if p i then u i else v i) =
      (∏ i, (if p i then u i else 1)) * ∏ i, (if p i then 1 else v i) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

lemma measurableSet_exit {d : ℕ} (r' : ℝ) (T : ℝ≥0) :
    MeasurableSet {x : {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} |
      ∃ t : ℝ≥0, t ≤ T ∧ r' ≤ ‖x.val t‖} := by
  have e : {x : {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} |
      ∃ t : ℝ≥0, t ≤ T ∧ r' ≤ ‖x.val t‖} = ⋂ n : ℕ, ⋃ m : ℕ, ⋃ k : ℕ,
      {x : {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} |
        dy m k ≤ T ∧ r' - 1 / ((n : ℝ) + 1) < ‖x.val (dy m k)‖} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · rintro ⟨t, htT, ht⟩ n
      have hopen : IsOpen {v : ℝ≥0 | r' - 1 / ((n : ℝ) + 1) < ‖x.val v‖} :=
        isOpen_lt continuous_const (continuous_norm.comp x.2)
      have hmem : t ∈ {v : ℝ≥0 | r' - 1 / ((n : ℝ) + 1) < ‖x.val v‖} := by
        show r' - 1 / ((n : ℝ) + 1) < ‖x.val t‖
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen t hmem
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨m, ⌊(t : ℝ) * 2 ^ m⌋₊, ?_⟩
      have hv1 : dy m ⌊(t : ℝ) * 2 ^ m⌋₊ ≤ t := by
        rw [← NNReal.coe_le_coe, coe_dy, div_le_iff₀ (by positivity)]
        exact Nat.floor_le (by positivity)
      have hv2 : (t : ℝ) - dy m ⌊(t : ℝ) * 2 ^ m⌋₊ < δ := by
        rw [coe_dy]
        have h1 := Nat.lt_floor_add_one ((t : ℝ) * 2 ^ m)
        have h2 : (t : ℝ) - ⌊(t : ℝ) * 2 ^ m⌋₊ / 2 ^ m < 1 / 2 ^ m := by
          rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ (by positivity)]; linarith
        rw [one_div_pow] at hm
        have : (1 : ℝ) / 2 ^ m = (1 / 2) ^ m := by rw [one_div_pow]
        linarith
      refine ⟨hv1.trans htT, hball ?_⟩
      rw [Metric.mem_ball, NNReal.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hv1))]
      exact hv2
    · intro h
      obtain ⟨t0, ht0, hmax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_isMaxOn
        (Set.nonempty_Icc.2 bot_le) (continuous_norm.comp x.2).continuousOn
      refine ⟨t0, ht0.2, ?_⟩
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨m, k, hk, hlt⟩ := h n
      have := hmax (show dy m k ∈ Set.Icc 0 T from ⟨bot_le, hk⟩)
      simp only [Set.mem_setOf_eq, Function.comp] at this
      linarith
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun k => ?_
  by_cases hk : dy m k ≤ T
  · simp only [hk, true_and]
    exact measurableSet_lt measurable_const
      (((measurable_pi_apply _).comp measurable_subtype_coe).norm)
  · simp [hk]

end misc

end EthierKurtz.LDE


set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace EthierKurtz.LDE

set_option hygiene false in
local notation "CP" => {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x}

lemma meas_ite_one_left {d k : ℕ} (h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ)
    (P : Prop) [Decidable P] (i : Fin k) : Measurable fun y => if P then (1 : ℝ) else h i y := by
  by_cases hP : P
  · simp only [hP, if_true]; exact measurable_const
  · simp only [hP, if_false]; exact (h i).continuous.measurable

lemma abs_ite_le {d k : ℕ} (h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ)
    (P : Prop) [Decidable P] (i : Fin k) (y : EuclideanSpace ℝ (Fin d)) :
    |(if P then (1 : ℝ) else h i y)| ≤ ‖h i‖ + 1 := by
  have := (h i).norm_coe_le_norm y
  rw [Real.norm_eq_abs] at this
  split_ifs <;> simp <;> linarith [norm_nonneg (h i)]

lemma abs_ite_le' {d k : ℕ} (h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ)
    (P : Prop) [Decidable P] (i : Fin k) (y : EuclideanSpace ℝ (Fin d)) :
    |(if P then h i y else (1 : ℝ))| ≤ ‖h i‖ + 1 := by
  have := (h i).norm_coe_le_norm y
  rw [Real.norm_eq_abs] at this
  split_ifs <;> simp <;> linarith [norm_nonneg (h i)]

set_option maxHeartbeats 2000000 in
theorem lde {Λ : Type*} [MeasurableSpace Λ] {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Continuous a) (hb : Continuous b)
    (hwellposed : ∀ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      ∃! Q : ProbabilityMeasure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x},
        IsContinuousDiffusionLaw a b ν
          (Q : Measure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x})
          (fun t (x : {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x}) => x.val t))
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (Q : Measure Λ) [IsProbabilityMeasure Q]
    (Y : ℝ≥0 → Λ → EuclideanSpace ℝ (Fin d))
    (hYmeas : ∀ t, Measurable (Y t)) (hYcont : ∀ w, Continuous (fun t => Y t w))
    (h0 : Measure.map (Y 0) Q = ν) (r : ℝ)
    (hloc : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ f →
      tsupport f ⊆ Metric.ball 0 r →
      ∀ s t : ℝ≥0, s ≤ t → ∀ (k : ℕ) (q : Fin k → ℝ≥0), (∀ i, q i ≤ s) →
      ∀ h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
      ∫ w, (f (Y t w) - f (Y s w) -
          ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (Y u.toNNReal w)) *
        ∏ i, h i (Y (q i) w) ∂Q = 0)
    (L : ProbabilityMeasure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x})
    (hL : IsContinuousDiffusionLaw a b ν
          (L : Measure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x})
          (fun t (x : {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x}) => x.val t))
    (r' : ℝ) (hr' : r' < r) (T : ℝ≥0) :
    Q {w | ∃ t : ℝ≥0, t ≤ T ∧ r' ≤ ‖Y t w‖} =
      (L : Measure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x})
        {x | ∃ t : ℝ≥0, t ≤ T ∧ r' ≤ ‖x.val t‖} := by
  by_cases hr'0 : r' ≤ 0
  · have e1 : {w | ∃ t : ℝ≥0, t ≤ T ∧ r' ≤ ‖Y t w‖} = Set.univ :=
      Set.eq_univ_of_forall fun w => ⟨0, bot_le, hr'0.trans (norm_nonneg _)⟩
    have e2 : {x : {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} |
        ∃ t : ℝ≥0, t ≤ T ∧ r' ≤ ‖x.val t‖} = Set.univ :=
      Set.eq_univ_of_forall fun w => ⟨0, bot_le, hr'0.trans (norm_nonneg _)⟩
    rw [e1, e2, measure_univ, measure_univ]
  rw [not_le] at hr'0
  -- the dyadic exit time and the value there
  set ρ : Λ → ℝ≥0 := fun l => rho (fun u => Y u l) r' T with hρdef
  have hρm : Measurable ρ := measurable_rho hYmeas r' T
  set yh : Λ → EuclideanSpace ℝ (Fin d) := fun l => Y (ρ l) l with hyhdef
  have hyh : Measurable yh :=
    measurable_path_eval (z := fun l u => Y u l) hYcont (fun u => hYmeas u) hρm
  let μ' : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
    ⟨Q.map yh, Measure.isProbabilityMeasure_map hyh.aemeasurable⟩
  obtain ⟨L', hL', -⟩ := hwellposed μ'
  obtain ⟨κ, hκ, hdis⟩ := EthierKurtz.LDE_path_disintegration
    (L' : Measure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x})
  have hL'0 : (L' : Measure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x}).map
      (fun w => w.val 0) = Q.map yh := hL'.2.2.1
  rw [hL'0] at hdis
  set PP := Q ⊗ₘ (κ.comap yh hyh) with hPP
  -- the pasted process
  set Z : ℝ≥0 → Λ × {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} →
      EuclideanSpace ℝ (Fin d) :=
    fun u p => Y (min u (ρ p.1)) p.1 + p.2.val (u - ρ p.1) - p.2.val 0 with hZdef
  have hZc : ∀ p, Continuous fun u => Z u p := fun p =>
    (((hYcont p.1).comp (continuous_id.min continuous_const)).add
      (p.2.2.comp (continuous_id.sub continuous_const))).sub continuous_const
  have hW : ∀ v, Measurable fun p : Λ × {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} =>
      p.2.val v := fun v => (measurable_pi_apply v).comp (measurable_subtype_coe.comp measurable_snd)
  have hZm : ∀ u, Measurable (Z u) := by
    intro u
    have h1 : Measurable fun p : Λ × {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} =>
        Y (min u (ρ p.1)) p.1 :=
      measurable_path_eval (z := fun (p : Λ × CP) (v : ℝ≥0) => Y v p.1) (fun p => hYcont p.1)
        (fun v => (hYmeas v).comp measurable_fst) (measurable_const.min (hρm.comp measurable_fst))
    have h2 : Measurable fun p : Λ × {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} =>
        p.2.val (u - ρ p.1) :=
      measurable_path_eval (z := fun (p : Λ × CP) (v : ℝ≥0) => p.2.val v) (fun p => p.2.2) hW
        (measurable_const.sub (hρm.comp measurable_fst))
    exact (h1.add h2).sub (hW 0)
  let Zc : Λ × {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} →
      {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} := fun p => ⟨fun u => Z u p, hZc p⟩
  have hZcm : Measurable Zc := Measurable.subtype_mk (measurable_pi_lambda _ hZm)
  have hZY : ∀ p u, u ≤ ρ p.1 → Z u p = Y u p.1 := by
    intro p u hu
    rw [hZdef]
    simp only [min_eq_left hu, tsub_eq_zero_of_le hu, add_sub_cancel_right]
  have hZW : ∀ p : Λ × {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x},
      p.2.val 0 = yh p.1 → ∀ v, Z (v + ρ p.1) p = p.2.val v := by
    intro p hp v
    rw [hZdef]
    simp only [min_eq_right (le_add_left le_rfl : ρ p.1 ≤ v + ρ p.1), add_tsub_cancel_right]
    rw [hp]; simp only [hyhdef]; abel
  -- the good set
  have hgood : ∀ᵐ p ∂PP, p.2.val 0 = yh p.1 := by
    have hS : MeasurableSet {q : EuclideanSpace ℝ (Fin d) ×
        {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} | ¬ q.2.val 0 = q.1} :=
      (measurableSet_eq_fun (f := fun q : EuclideanSpace ℝ (Fin d) × CP => q.2.val 0)
        (g := fun q => q.1) ((measurable_pi_apply 0).comp (measurable_subtype_coe.comp
        measurable_snd)) measurable_fst).compl
    have hS' : MeasurableSet {p : Λ × {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} |
        ¬ p.2.val 0 = yh p.1} :=
      (measurableSet_eq_fun (hW 0) (hyh.comp measurable_fst)).compl
    rw [ae_iff, hPP, Measure.compProd_apply hS']
    have e1 : ∀ l, (κ.comap yh hyh l) (Prod.mk l ⁻¹' {p : Λ ×
        {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} | ¬ p.2.val 0 = yh p.1}) =
        κ (yh l) (Prod.mk (yh l) ⁻¹' {q : EuclideanSpace ℝ (Fin d) ×
          {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} | ¬ q.2.val 0 = q.1}) := by
      intro l; rw [Kernel.comap_apply]; rfl
    simp_rw [e1]
    rw [← lintegral_map (f := fun y => κ y (Prod.mk y ⁻¹' {q : EuclideanSpace ℝ (Fin d) ×
        {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} | ¬ q.2.val 0 = q.1}))
        (Kernel.measurable_kernel_prodMk_left hS) hyh, ← Measure.compProd_apply hS, hdis,
      Measure.map_apply (show Measurable (fun w : CP => (w.val 0, w)) from
        ((measurable_pi_apply 0).comp measurable_subtype_coe).prodMk measurable_id) hS]
    simp
  -- event equivalence
  have hev : ∀ p, (∃ t : ℝ≥0, t ≤ T ∧ r' ≤ ‖Z t p‖) ↔ (∃ t : ℝ≥0, t ≤ T ∧ r' ≤ ‖Y t p.1‖) := by
    intro p
    have hρT : ρ p.1 ≤ T := rho_le_T
    constructor
    · rintro ⟨t, htT, ht⟩
      rcases le_or_gt t (ρ p.1) with h | h
      · exact ⟨t, htT, by rwa [← hZY p t h]⟩
      · exact ⟨ρ p.1, hρT, le_norm_rho (hYcont p.1) (h.trans_le htT)⟩
    · rintro ⟨t, htT, ht⟩
      rcases le_or_gt t (ρ p.1) with h | h
      · exact ⟨t, htT, by rwa [hZY p t h]⟩
      · exact ⟨ρ p.1, hρT, by
          rw [hZY p _ le_rfl]; exact le_norm_rho (hYcont p.1) (h.trans_le htT)⟩
  -- the law of the pasted process
  set QZ : Measure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} := PP.map Zc with hQZ
  haveI : IsProbabilityMeasure QZ := Measure.isProbabilityMeasure_map hZcm.aemeasurable
  have hmart : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ s t : ℝ≥0, s ≤ t → ∀ (k : ℕ) (q : Fin k → ℝ≥0), (∀ i, q i ≤ s) →
      ∀ h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
      ∫ x, incr a b f x.val s t * ∏ i, h i (x.val (q i)) ∂QZ = 0 := by
    intro f hf hfc s t hst k q hq h
    obtain ⟨B, hB⟩ := fun_bounded hf hfc
    obtain ⟨B', hB'⟩ := gen_bounded (a := a) (b := b) ha hb hf hfc
    have hHb := prod_bcf_nonneg h
    have hcm : Measurable fun x : {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} =>
        incr a b f x.val s t * ∏ i, h i (x.val (q i)) :=
      (measurable_incr ha hb hf (z := fun (x : CP) (u : ℝ≥0) => x.val u) (fun x => x.2)
        (fun u => (measurable_pi_apply u).comp measurable_subtype_coe) measurable_const
        measurable_const).mul (Finset.measurable_prod _ fun i _ =>
          (h i).continuous.measurable.comp ((measurable_pi_apply _).comp measurable_subtype_coe))
    rw [hQZ, integral_map hZcm.aemeasurable hcm.aestronglyMeasurable]
    -- split at ρ
    set A : Λ → ℝ := fun l => incr a b f (fun u => Y u l) (min s (ρ l)) (min t (ρ l)) *
      ∏ i, h i (Y (q i) l) with hAdef
    set Bf : Λ × {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} → ℝ := fun p =>
      incr a b f (fun u => Z u p) (max s (ρ p.1)) (max t (ρ p.1)) * ∏ i, h i (Z (q i) p)
      with hBdef
    have hsplit : ∀ p, incr a b f (fun u => Z u p) s t * ∏ i, h i (Z (q i) p) = A p.1 + Bf p := by
      intro p
      rw [hAdef, hBdef]
      simp only
      rw [incr_split ha hb hf (hZc p) hst (ρ p.1), add_mul]
      congr 1
      rcases le_total (ρ p.1) s with h1 | h1
      · rw [min_eq_right h1, min_eq_right (h1.trans hst), incr_self, incr_self, zero_mul, zero_mul]
      · have hc : incr a b f (fun u => Z u p) (min s (ρ p.1)) (min t (ρ p.1)) =
            incr a b f (fun u => Y u p.1) (min s (ρ p.1)) (min t (ρ p.1)) :=
          incr_congr (min_le_min_right _ hst) fun w _ hw => by
            rw [hZY p w (hw.trans (min_le_right _ _))]; exact ⟨rfl, rfl⟩
        have ht : ∏ i, h i (Z (q i) p) = ∏ i, h i (Y (q i) p.1) :=
          Finset.prod_congr rfl fun i _ => by rw [hZY p _ ((hq i).trans h1)]
        rw [hc, ht]
    have hAm : Measurable A :=
      (measurable_incr ha hb hf hYcont (fun u => hYmeas u) (measurable_const.min hρm)
        (measurable_const.min hρm)).mul (Finset.measurable_prod _ fun i _ =>
          (h i).continuous.measurable.comp (hYmeas _))
    have hAb : ∀ l, |A l| ≤ (2 * B + B' * t) * ∏ i, ‖h i‖ := by
      intro l
      rw [hAdef]; simp only; rw [abs_mul]
      have e1 := incr_bound (z := fun u => Y u l) hB hB' t ((min_le_left s (ρ l)).trans hst)
        (min_le_left t (ρ l))
      exact mul_le_mul e1 (prod_bcf_bound h _) (abs_nonneg _) (le_trans (abs_nonneg _) e1)
    have hBm : Measurable Bf :=
      (measurable_incr ha hb hf hZc (fun u => hZm u)
        (measurable_const.max (hρm.comp measurable_fst))
        (measurable_const.max (hρm.comp measurable_fst))).mul
        (Finset.measurable_prod _ fun i _ => (h i).continuous.measurable.comp (hZm _))
    have hBb : ∀ p, |Bf p| ≤ (2 * B + B' * (max t T)) * ∏ i, ‖h i‖ := by
      intro p
      rw [hBdef]; simp only; rw [abs_mul]
      have hρT : ρ p.1 ≤ T := rho_le_T
      have e1 := incr_bound (z := fun u => Z u p) hB hB' (max t T)
        (max_le_max hst hρT) (max_le_max le_rfl hρT)
      exact mul_le_mul e1 (prod_bcf_bound h _) (abs_nonneg _) (le_trans (abs_nonneg _) e1)
    rw [integral_congr_ae (Eventually.of_forall fun p => hsplit p)]
    rw [integral_add]
    rotate_left
    · exact Integrable.of_bound (C := (2 * B + B' * t) * ∏ i, ‖h i‖)
        (hAm.comp measurable_fst).aestronglyMeasurable
        (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hAb p.1)
    · exact Integrable.of_bound (C := (2 * B + B' * (max t T)) * ∏ i, ‖h i‖)
        hBm.aestronglyMeasurable
        (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hBb p)
    -- term A
    have hA0 : ∫ p, A p.1 ∂PP = 0 := by
      rw [hPP, integral_fst_compProd _ hAm hAb]
      exact part1 ha hb hYmeas hYcont r hloc hr'0 hr' T hf hst q hq h
    rw [hA0, zero_add]
    -- term B
    set Φ : ℝ≥0 → Λ × {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} → ℝ :=
      fun c p => incr a b f p.2.val (s - c) (t - c) *
        ∏ i, (if q i ≤ c then h i (Y (q i) p.1) else h i (p.2.val (q i - c))) with hΦdef
    have hBΦ : ∀ᵐ p ∂PP, Bf p = Φ (ρ p.1) p := by
      filter_upwards [hgood] with p hp
      have e1 : incr a b f (fun u => Z u p) (max s (ρ p.1)) (max t (ρ p.1)) =
          incr a b f p.2.val (s - ρ p.1) (t - ρ p.1) := by
        rw [← tsub_add_eq_max, ← tsub_add_eq_max, incr_shift]
        congr 1; funext v; exact hZW p hp v
      have e2 : ∀ i, h i (Z (q i) p) = if q i ≤ ρ p.1 then h i (Y (q i) p.1)
          else h i (p.2.val (q i - ρ p.1)) := by
        intro i; split_ifs with hi
        · rw [hZY p _ hi]
        · rw [← hZW p hp (q i - ρ p.1), tsub_add_cancel_of_le (le_of_not_ge hi)]
      rw [hBdef, hΦdef]; simp only
      rw [e1, Finset.prod_congr rfl fun i _ => e2 i]
    rw [integral_congr_ae hBΦ]
    have hΦm : ∀ c : Λ × {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} → ℝ≥0,
        Measurable c → Measurable fun p => Φ (c p) p := by
      intro c hc
      rw [hΦdef]
      refine (measurable_incr ha hb hf (z := fun (p : Λ × CP) (v : ℝ≥0) => p.2.val v) (fun p => p.2.2) hW
        (measurable_const.sub hc) (measurable_const.sub hc)).mul
        (Finset.measurable_prod _ fun i _ => ?_)
      exact Measurable.ite (measurableSet_le measurable_const hc)
        ((h i).continuous.measurable.comp ((hYmeas _).comp measurable_fst))
        ((h i).continuous.measurable.comp (measurable_path_eval (z := fun (p : Λ × CP) (v : ℝ≥0) => p.2.val v)
          (fun p => p.2.2) hW (measurable_const.sub hc)))
    have hΦb : ∀ c p, |Φ c p| ≤ (2 * B + B' * t) * ∏ i, ‖h i‖ := by
      intro c p
      rw [hΦdef]; simp only; rw [abs_mul]
      have e1 := incr_bound (z := p.2.val) (u := s - c) (v := t - c) hB hB' t (tsub_le_self.trans hst)
        tsub_le_self
      have e2 : |∏ i, (if q i ≤ c then h i (Y (q i) p.1) else h i (p.2.val (q i - c)))| ≤
          ∏ i, ‖h i‖ := by
        rw [Finset.abs_prod]
        exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => by
          split_ifs <;> (rw [← Real.norm_eq_abs]; exact (h i).norm_coe_le_norm _)
      exact mul_le_mul e1 e2 (abs_nonneg _) (le_trans (abs_nonneg _) e1)
    have hΦlim : ∀ p, Tendsto (fun m => Φ (rhom (fun u => Y u p.1) r' T m) p) atTop
        (𝓝 (Φ (ρ p.1) p)) := by
      intro p
      have hr := tendsto_rhom (y := fun u => Y u p.1) (r' := r') (T := T)
      rw [hΦdef]
      refine Tendsto.mul ?_ (tendsto_finset_prod _ fun i _ => ?_)
      · have hc := continuous_incr_of (X := ℝ≥0) ha hb hf p.2.2 (p := fun c => s - c)
          (q := fun c => t - c) (continuous_const.sub continuous_id)
          (continuous_const.sub continuous_id)
        exact (hc.tendsto _).comp hr
      · by_cases hi : q i ≤ ρ p.1
        · have : ∀ m, q i ≤ rhom (fun u => Y u p.1) r' T m := fun m => hi.trans (rho_le_rhom m)
          simp only [hi, this, if_true]; exact tendsto_const_nhds
        · have hi' : ρ p.1 < q i := not_le.1 hi
          have hev : ∀ᶠ m in atTop, ¬ q i ≤ rhom (fun u => Y u p.1) r' T m :=
            (hr.eventually (gt_mem_nhds hi')).mono fun m hm => not_le.2 hm
          rw [if_neg hi]
          refine Tendsto.congr' (hev.mono fun m hm => (if_neg hm).symm) ?_
          exact (((h i).continuous.comp (p.2.2.comp (continuous_const.sub continuous_id))).tendsto
            _).comp hr
    have hΦzero : ∀ m, ∫ p, Φ (rhom (fun u => Y u p.1) r' T m) p ∂PP = 0 := by
      intro m
      have hsum : ∀ p : Λ × {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x},
          Φ (rhom (fun u => Y u p.1) r' T m) p = ∑ j ∈ Finset.range (Nm T m + 1),
            (if kst (fun u => Y u p.1) r' T m = j then (1 : ℝ) else 0) * Φ (dy m j) p := by
        intro p
        rw [Finset.sum_eq_single (kst (fun u => Y u p.1) r' T m)]
        · simp [rhom]
        · intro j _ hj; rw [if_neg (Ne.symm hj), zero_mul]
        · intro hn; exfalso
          exact hn (Finset.mem_range.2 (Nat.lt_succ_of_le (kst_le_Nm m)))
      rw [integral_congr_ae (Eventually.of_forall hsum)]
      rw [integral_finset_sum]
      swap
      · intro j _
        refine Integrable.of_bound (C := 1 * ((2 * B + B' * t) * ∏ i, ‖h i‖)) ?_ ?_
        · exact (Measurable.mul (Measurable.ite (measurableSet_eq_fun
            ((measurable_kst hYmeas r' T m).comp measurable_fst) measurable_const)
            measurable_const measurable_const) (hΦm _ measurable_const)).aestronglyMeasurable
        · refine Eventually.of_forall fun p => ?_
          rw [Real.norm_eq_abs, abs_mul]
          refine mul_le_mul ?_ (hΦb _ _) (abs_nonneg _) zero_le_one
          split_ifs <;> simp
      refine Finset.sum_eq_zero fun j _ => ?_
      set c := dy m j with hc
      have hsplitΦ : ∀ p : Λ × {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x},
          (if kst (fun u => Y u p.1) r' T m = j then (1 : ℝ) else 0) * Φ c p =
          ((if kst (fun u => Y u p.1) r' T m = j then (1 : ℝ) else 0) *
            ∏ i, (if q i ≤ c then h i (Y (q i) p.1) else 1)) *
          (incr a b f p.2.val (s - c) (t - c) *
            ∏ i, (if q i ≤ c then 1 else h i (p.2.val (q i - c)))) := by
        intro p; rw [hΦdef]; simp only; rw [prod_ite_split]; ring
      rw [integral_congr_ae (Eventually.of_forall hsplitΦ)]
      set Hb : ℝ := ∏ i, (‖h i‖ + 1) with hHbdef
      have hHb0 : 0 ≤ Hb := Finset.prod_nonneg fun i _ => by positivity
      refine decouple (L' : Measure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x}) κ hyh
        hdis (φ := fun l => (if kst (fun u => Y u l) r' T m = j then (1 : ℝ) else 0) *
            ∏ i, (if q i ≤ c then h i (Y (q i) l) else 1)) ?_ (C1 := 1 * Hb) ?_
        (Ψ := fun w => incr a b f w.val (s - c) (t - c) *
            ∏ i, (if q i ≤ c then 1 else h i (w.val (q i - c)))) ?_
        (C2 := (2 * B + B' * t) * Hb) ?_ ?_
      · exact (Measurable.ite (measurableSet_eq_fun (measurable_kst hYmeas r' T m)
          measurable_const) measurable_const measurable_const).mul
          (Finset.measurable_prod _ fun i _ => Measurable.ite (MeasurableSet.const _)
            ((h i).continuous.measurable.comp (hYmeas _)) measurable_const)
      · intro l
        rw [abs_mul]
        refine mul_le_mul ?_ ?_ (abs_nonneg _) zero_le_one
        · split_ifs <;> simp
        · rw [Finset.abs_prod]
          exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => abs_ite_le' h _ i _
      · exact (measurable_incr ha hb hf (z := fun (w : CP) (v : ℝ≥0) => w.val v) (fun w => w.2)
          (fun v => (measurable_pi_apply v).comp measurable_subtype_coe) measurable_const
          measurable_const).mul (Finset.measurable_prod _ fun i _ =>
            (meas_ite_one_left h _ i).comp ((measurable_pi_apply _).comp measurable_subtype_coe))
      · intro w
        rw [abs_mul]
        have e1 := incr_bound (z := w.val) (u := s - c) (v := t - c) hB hB' t (tsub_le_self.trans hst)
          tsub_le_self
        refine mul_le_mul e1 ?_ (abs_nonneg _) (le_trans (abs_nonneg _) e1)
        rw [Finset.abs_prod]
        exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => abs_ite_le h _ i _
      · intro G hG hGb
        have := hL'.2.2.2 f hf hfc (s - c) (t - c) (tsub_le_tsub_right hst c) (k + 1)
          (Fin.cons 0 fun i => q i - c)
          (fun i => Fin.cases (by simp) (fun i => by simpa using tsub_le_tsub_right (hq i) c) i)
          (Fin.cons G fun i y => if q i ≤ c then 1 else h i y)
          (fun i => Fin.cases ⟨hG, _, hGb⟩
            (fun i => ⟨meas_ite_one_left h _ i, ‖h i‖ + 1, abs_ite_le h _ i⟩) i)
        rw [← this]
        congr 1; funext w
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, incr]
        ring
    exact int_zero_of_lim ((2 * B + B' * t) * ∏ i, ‖h i‖)
      (F := fun m p => Φ (rhom (fun u => Y u p.1) r' T m) p)
      (fun m => (hΦm _ ((measurable_rhom hYmeas r' T m).comp measurable_fst)).aestronglyMeasurable)
      (fun m p => hΦb _ p) (Eventually.of_forall hΦlim) hΦzero
  -- characterize the law of the pasted process
  have h0Z : Measure.map (fun x : {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} =>
      x.val 0) QZ = (ν : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [hQZ, Measure.map_map (g := fun x : CP => x.val 0)
      ((measurable_pi_apply 0).comp measurable_subtype_coe) hZcm]
    have e : ((fun x : {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} => x.val 0) ∘ Zc) =
        (Y 0) ∘ Prod.fst := by
      funext p; exact hZY p 0 bot_le
    rw [e, ← Measure.map_map (hYmeas 0) measurable_fst]
    have : PP.map Prod.fst = Q := by rw [hPP]; exact Measure.fst_compProd _ _
    rw [this, h0]
  have hQZlaw : IsContinuousDiffusionLaw a b (ν : Measure (EuclideanSpace ℝ (Fin d))) QZ
      (fun t (x : {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x}) => x.val t) :=
    EthierKurtz.isContinuousDiffusionLaw_of_bcf_tests a b ha hb (ν : Measure _) QZ
      (fun t x => x.val t) (fun t => (measurable_pi_apply t).comp measurable_subtype_coe)
      (fun x => x.2) h0Z (fun f hf hfc s t hst k q hq h => hmart f hf hfc s t hst k q hq h)
  obtain ⟨L0, -, huniq⟩ := hwellposed ν
  have e1 : (⟨QZ, inferInstance⟩ :
      ProbabilityMeasure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x}) = L0 :=
    huniq _ hQZlaw
  have e2 : L = L0 := huniq _ hL
  have hLQ : (L : Measure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x}) = QZ := by
    rw [e2, ← e1]; rfl
  rw [hLQ, hQZ, Measure.map_apply hZcm (measurableSet_exit r' T)]
  have hset : Zc ⁻¹' {x : {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} |
      ∃ t : ℝ≥0, t ≤ T ∧ r' ≤ ‖x.val t‖} =
      Prod.fst ⁻¹' {w | ∃ t : ℝ≥0, t ≤ T ∧ r' ≤ ‖Y t w‖} := by
    ext p; exact hev p
  rw [hset]
  let Yp : Λ → {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} :=
    fun l => ⟨fun t => Y t l, hYcont l⟩
  have hYp : Measurable Yp := Measurable.subtype_mk (measurable_pi_lambda _ hYmeas)
  have hA' := (measurableSet_exit (d := d) r' T).preimage hYp
  have e : Yp ⁻¹' {x : CP | ∃ t : ℝ≥0, t ≤ T ∧ r' ≤ ‖x.val t‖} =
      {w | ∃ t : ℝ≥0, t ≤ T ∧ r' ≤ ‖Y t w‖} := by
    ext w; simp only [Set.mem_preimage, Set.mem_setOf_eq, Yp]
  have hA : MeasurableSet {w | ∃ t : ℝ≥0, t ≤ T ∧ r' ≤ ‖Y t w‖} := e ▸ hA'
  rw [← Measure.fst_apply hA, hPP, Measure.fst_compProd]

end EthierKurtz.LDE

open EthierKurtz in
theorem solution {Λ : Type*} [MeasurableSpace Λ] {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Continuous a) (hb : Continuous b)
    (hwellposed : ∀ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      ∃! Q : ProbabilityMeasure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x},
        IsContinuousDiffusionLaw a b ν
          (Q : Measure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x})
          (fun t (x : {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x}) => x.val t))
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (Q : Measure Λ) [IsProbabilityMeasure Q]
    (Y : ℝ≥0 → Λ → EuclideanSpace ℝ (Fin d))
    (hYmeas : ∀ t, Measurable (Y t)) (hYcont : ∀ w, Continuous (fun t => Y t w))
    (h0 : Measure.map (Y 0) Q = ν) (r : ℝ)
    (hloc : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ f →
      tsupport f ⊆ Metric.ball 0 r →
      ∀ s t : ℝ≥0, s ≤ t → ∀ (k : ℕ) (q : Fin k → ℝ≥0), (∀ i, q i ≤ s) →
      ∀ h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
      ∫ w, (f (Y t w) - f (Y s w) -
          ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (Y u.toNNReal w)) *
        ∏ i, h i (Y (q i) w) ∂Q = 0)
    (L : ProbabilityMeasure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x})
    (hL : IsContinuousDiffusionLaw a b ν
          (L : Measure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x})
          (fun t (x : {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x}) => x.val t))
    (r' : ℝ) (hr' : r' < r) (T : ℝ≥0) :
    Q {w | ∃ t : ℝ≥0, t ≤ T ∧ r' ≤ ‖Y t w‖} =
      (L : Measure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x})
        {x | ∃ t : ℝ≥0, t ≤ T ∧ r' ≤ ‖x.val t‖} := by
  exact EthierKurtz.LDE.lde a b ha hb hwellposed ν Q Y hYmeas hYcont h0 r hloc L hL r' hr' T
