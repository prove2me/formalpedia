-- Prove2me | solution 1 for Peng1990.SMP.ito_condExp_cov
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:22:15.66066+00:00
-- url     : https://prove2.me/submissions/0e26c363-d038-4b67-8c7b-aee6ce848b13

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc
import Theorems.hex_f7.hex_cd.Thm_Peng1990_SMP_bm_increment_law
import Theorems.hex_3f.hex_a8.Thm_Peng1990_SMP_bm_indep_increment
import Theorems.hex_1a.hex_09.Thm_Peng1990_SMP_simple_add
import Theorems.hex_15.hex_55.Thm_Peng1990_SMP_simple_condExp_cov
import Theorems.hex_a6.hex_f7.Thm_Peng1990_SMP_simple_condExp_increment
import Theorems.hex_1a.hex_53.Thm_Peng1990_SMP_simple_dense
import Theorems.hex_37.hex_1d.Thm_Peng1990_SMP_simple_eval_progressive
import Theorems.hex_bf.hex_d2.Thm_Peng1990_SMP_simple_integral_memLp
import Theorems.hex_a0.hex_c1.Thm_Peng1990_SMP_simple_isometry
import Theorems.hex_25.hex_01.Thm_Peng1990_SMP_simple_moment
import Theorems.hex_a0.hex_b3.Thm_Peng1990_SMP_simple_progressive_version

section
open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix

namespace Peng1990.SMP.ItoAux

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

noncomputable def pm (P : Measure Ω) (t : ℝ≥0) : Measure (ℝ × Ω) :=
  (volume.restrict (Set.Icc (0 : ℝ) t)).prod P

theorem prog_aesm {E : Type*} [TopologicalSpace E] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {F : ℝ≥0 → Ω → E} (hF : IsStronglyProgressive 𝓕 F) (t : ℝ≥0) :
    AEStronglyMeasurable (fun q : ℝ × Ω => F q.1.toNNReal q.2) (pm P t) := by
  have h := hF t
  let φ : ℝ × Ω → Set.Iic t × Ω := fun q => (⟨min q.1.toNNReal t, Set.mem_Iic.2 (min_le_right _ _)⟩, q.2)
  have hφ : @Measurable _ _ _ (Subtype.instMeasurableSpace.prod (𝓕 t)) φ := by
    refine @Measurable.prodMk _ _ _ _ Subtype.instMeasurableSpace (𝓕 t) _ _ ?_ ?_
    · exact (measurable_fst.real_toNNReal.min measurable_const).subtype_mk
    · exact Measurable.mono measurable_snd le_rfl (𝓕.le t)
  have hs : StronglyMeasurable (fun q => F (φ q).1 (φ q).2) := h.comp_measurable hφ
  refine hs.aestronglyMeasurable.congr ?_
  have : ∀ᵐ q ∂(pm P t), q.1 ∈ Set.Icc (0 : ℝ) t :=
    (Measure.quasiMeasurePreserving_fst).ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [this] with q hq
  have : min q.1.toNNReal t = q.1.toNNReal := by
    apply min_eq_left
    rw [Real.toNNReal_le_iff_le_coe]; exact hq.2
  simp only [φ, this]

theorem nested_eq (P : Measure Ω) [SFinite P] (t : ℝ≥0) (G : ℝ × Ω → ℝ≥0∞)
    (hG : AEMeasurable G (pm P t)) :
    ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) t, G (s, ω) ∂volume ∂P = ∫⁻ q, G q ∂(pm P t) :=
  (lintegral_prod_symm G hG).symm

theorem lint_sq_eq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] (μ : Measure α)
    (f : α → E) : ∫⁻ a, ‖f a‖ₑ ^ 2 ∂μ = eLpNorm f 2 μ ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem prog_sub {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {F G : ℝ≥0 → Ω → E} (hF : IsStronglyProgressive 𝓕 F) (hG : IsStronglyProgressive 𝓕 G) :
    IsStronglyProgressive 𝓕 (fun s ω => F s ω - G s ω) := fun i => (hF i).sub (hG i)

theorem prog_add {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {F G : ℝ≥0 → Ω → E} (hF : IsStronglyProgressive 𝓕 F) (hG : IsStronglyProgressive 𝓕 G) :
    IsStronglyProgressive 𝓕 (fun s ω => F s ω + G s ω) := fun i => (hF i).add (hG i)

theorem prog_N2_eq {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [SFinite P] {F : ℝ≥0 → Ω → E} (hF : IsStronglyProgressive 𝓕 F) (t : ℝ≥0) :
    ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) t, ‖F s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P =
      eLpNorm (fun q : ℝ × Ω => F q.1.toNNReal q.2) 2 (pm P t) ^ 2 := by
  rw [nested_eq P t (fun q => ‖F q.1.toNNReal q.2‖ₑ ^ 2)
    ((prog_aesm hF t).enorm.pow_const 2), lint_sq_eq]

theorem tendsto_sq_iff (a : ℕ → ℝ≥0∞) :
    Tendsto (fun m => a m ^ 2) atTop (𝓝 0) ↔ Tendsto a atTop (𝓝 0) := by
  constructor
  · intro h
    have hc : Continuous (fun x : ℝ≥0∞ => x ^ (1 / 2 : ℝ)) :=
      ENNReal.continuous_rpow_const
    have := (hc.tendsto 0).comp h
    simp only [Function.comp_def] at this
    convert this using 2 with m
    · rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    · simp
  · intro h
    have := ((ENNReal.continuous_pow 2).tendsto 0).comp h
    simpa [Function.comp_def] using this

theorem tendsto_of_le_add {a b c : ℕ → ℝ≥0∞} (ha : Tendsto a atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 0)) (h : ∀ m, c m ≤ a m + b m) : Tendsto c atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using ha.add hb)
    (fun _ => zero_le) h

noncomputable def zeroSI (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) :
    SimpleIntegrand 𝓕 P T where
  r := 1
  t := fun i => if i = 0 then 0 else T
  mono := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  start := by simp
  finish := by simp
  ξ := fun _ _ => 0
  meas := fun _ => stronglyMeasurable_const
  sq := by simp

@[simp] theorem zeroSI_eval (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) (s : ℝ≥0)
    (ω : Ω) : (zeroSI 𝓕 P T).eval s ω = 0 := by
  simp [SimpleIntegrand.eval, zeroSI]

@[simp] theorem zeroSI_integral (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : (zeroSI 𝓕 P T).integral W t ω = 0 := by
  simp [SimpleIntegrand.integral, zeroSI]

theorem simple_integral_measurable {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {W : ℝ≥0 → Ω → ℝ} (hW : ∀ t, Measurable (W t)) (G : SimpleIntegrand 𝓕 P T) (u : ℝ≥0) :
    Measurable (G.integral W u) := by
  unfold SimpleIntegrand.integral
  refine Finset.measurable_sum _ (fun i _ => ?_)
  exact ((G.meas i).mono (𝓕.le _)).measurable.mul ((hW _).sub (hW _))

theorem simple_integral_zero {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    (W : ℝ≥0 → Ω → ℝ) (G : SimpleIntegrand 𝓕 P T) (ω : Ω) : G.integral W 0 ω = 0 := by
  simp [SimpleIntegrand.integral]

theorem L2F_eLp {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [SFinite P] {T : ℝ≥0} {F : ℝ≥0 → Ω → E} (hL : L2F 𝓕 P T F) :
    eLpNorm (fun q : ℝ × Ω => F q.1.toNNReal q.2) 2 (pm P T) < ⊤ := by
  have h := hL.2
  rw [prog_N2_eq hL.1 T] at h
  by_contra hc
  rw [not_lt, top_le_iff] at hc
  simp [hc] at h

theorem lint_pow_eq {α ε : Type*} [MeasurableSpace α] [ENorm ε] (μ : Measure α)
    (f : α → ε) (n : ℕ) (hn : n ≠ 0) :
    ∫⁻ a, ‖f a‖ₑ ^ n ∂μ = eLpNorm f n μ ^ n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by exact_mod_cast hn) (by simp),
    ENNReal.toReal_natCast, ← ENNReal.rpow_natCast (_ ^ (1 / (n : ℝ))), ← ENNReal.rpow_mul,
    one_div_mul_cancel hn', ENNReal.rpow_one]
  simp_rw [ENNReal.rpow_natCast]

theorem lt_top_of_pow {x : ℝ≥0∞} {n : ℕ} (hn : n ≠ 0) (h : x ^ n < ⊤) : x < ⊤ := by
  by_contra hc
  rw [not_lt, top_le_iff] at hc
  simp [hc, hn] at h

theorem tendsto_pow_iff (a : ℕ → ℝ≥0∞) {n : ℕ} (hn : n ≠ 0) :
    Tendsto (fun m => a m ^ n) atTop (𝓝 0) ↔ Tendsto a atTop (𝓝 0) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  constructor
  · intro h
    have hc : Continuous (fun x : ℝ≥0∞ => x ^ (1 / (n : ℝ))) := ENNReal.continuous_rpow_const
    have := (hc.tendsto 0).comp h
    simp only [Function.comp_def] at this
    convert this using 2 with m
    · rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel hn'.ne',
        ENNReal.rpow_one]
    · rw [ENNReal.zero_rpow_of_pos (one_div_pos.2 hn')]
  · intro h
    have := ((ENNReal.continuous_pow n).tendsto 0).comp h
    simpa [Function.comp_def, hn] using this

theorem rpow_half_sq (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

theorem le_of_sq_le_mul {a b c : ℝ≥0∞} (h : a ^ 2 ≤ c * b ^ 2) : a ≤ c ^ (1 / 2 : ℝ) * b := by
  have := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rwa [rpow_half_sq, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), rpow_half_sq] at this

theorem eq_of_sq_eq {a b : ℝ≥0∞} (h : a ^ 2 = b ^ 2) : a = b := by
  rw [← rpow_half_sq a, h, rpow_half_sq]

theorem int_mul_self {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) : ∫ a, f a * f a ∂μ = (eLpNorm f 2 μ ^ 2).toReal := by
  rw [← lint_sq_eq, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun a => mul_self_nonneg _)
    (hf.mul hf)]
  congr 1
  refine lintegral_congr fun a => ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq]

theorem int_abs_pow {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (n : ℕ) (hn : n ≠ 0) :
    ∫ a, |f a| ^ n ∂μ = (eLpNorm f n μ ^ n).toReal := by
  rw [← lint_pow_eq μ f n hn, integral_eq_lintegral_of_nonneg_ae (f := fun a => |f a| ^ n)
    (ae_of_all _ fun a => by positivity) ((continuous_abs.comp_aestronglyMeasurable hf).pow n)]
  congr 1
  refine lintegral_congr fun a => ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]

theorem moment_real_eq {P : Measure Ω} {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) {k : ℕ}
    (hk : 1 ≤ k) :
    (∫ ω, |f ω| ^ (2 * k) ∂P) ^ (1 / (k : ℝ)) =
      (eLpNorm f ((2 * k : ℕ) : ℝ≥0∞) P ^ 2).toReal := by
  have h2k : 2 * k ≠ 0 := by omega
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [int_abs_pow hf (2 * k) h2k, ENNReal.toReal_rpow, ← ENNReal.rpow_natCast _ (2 * k),
    ← ENNReal.rpow_mul]
  congr 1
  rw [show ((2 * k : ℕ) : ℝ) * (1 / (k : ℝ)) = ((2 : ℕ) : ℝ) by push_cast; field_simp,
    ENNReal.rpow_natCast]

theorem holder2 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => f x * g x) 1 μ ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
  have := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := 2) (q := 2) (r := 1) hf hg
    (fun x y : ℝ => x * y) 1 (ae_of_all _ fun x => by rw [one_mul, nnnorm_mul])
  simpa using this

theorem prod_L1 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    {fs gs : ℕ → α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hfs : ∀ m, MemLp (fs m) 2 μ)
    (hgs : ∀ m, MemLp (gs m) 2 μ)
    (cf : Tendsto (fun m => eLpNorm (fun x => fs m x - f x) 2 μ) atTop (𝓝 0))
    (cg : Tendsto (fun m => eLpNorm (fun x => gs m x - g x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun m => eLpNorm (fun x => fs m x * gs m x - f x * g x) 1 μ) atTop (𝓝 0) := by
  have key : ∀ m, eLpNorm (fun x => fs m x * gs m x - f x * g x) 1 μ ≤
      eLpNorm (fun x => fs m x - f x) 2 μ * (eLpNorm (fun x => gs m x - g x) 2 μ +
        eLpNorm g 2 μ) + eLpNorm f 2 μ * eLpNorm (fun x => gs m x - g x) 2 μ := by
    intro m
    have e : (fun x => fs m x * gs m x - f x * g x) =
        (fun x => (fs m x - f x) * gs m x) + fun x => f x * (gs m x - g x) := by
      funext x; simp only [Pi.add_apply]; ring
    have ha : AEStronglyMeasurable (fun x => fs m x - f x) μ := (hfs m).1.sub hf.1
    have hb : AEStronglyMeasurable (fun x => gs m x - g x) μ := (hgs m).1.sub hg.1
    rw [e]
    refine (eLpNorm_add_le (ha.mul (hgs m).1) (hf.1.mul hb) le_rfl).trans (add_le_add ?_ ?_)
    · refine (holder2 ha (hgs m).1).trans ?_
      gcongr
      calc eLpNorm (gs m) 2 μ = eLpNorm ((fun x => gs m x - g x) + g) 2 μ := by
            congr 1; funext x; simp
        _ ≤ _ := eLpNorm_add_le hb hg.1 one_le_two
    · exact holder2 hf.1 hb
  have hG : eLpNorm g 2 μ ≠ ⊤ := hg.2.ne
  have hF : eLpNorm f 2 μ ≠ ⊤ := hf.2.ne
  have h1 : Tendsto (fun m => eLpNorm (fun x => gs m x - g x) 2 μ + eLpNorm g 2 μ) atTop
      (𝓝 (0 + eLpNorm g 2 μ)) := cg.add tendsto_const_nhds
  have h2 := ENNReal.Tendsto.mul cf (Or.inr (by simpa using hG)) h1 (Or.inr ENNReal.zero_ne_top)
  have h3 := ENNReal.Tendsto.const_mul cg (Or.inr hF)
  have hu := h2.add h3
  simp only [zero_mul, mul_zero, add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => zero_le) key

theorem int_conv_of_L1 {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℝ}
    {Fs : ℕ → α → ℝ} (hF : Integrable F μ) (hFs : ∀ m, Integrable (Fs m) μ)
    (h : Tendsto (fun m => eLpNorm (fun x => Fs m x - F x) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ a, Fs m a ∂μ) atTop (𝓝 (∫ a, F a ∂μ)) := by
  refine tendsto_integral_of_L1 F hF.1 (Eventually.of_forall hFs) ?_
  simpa [eLpNorm_one_eq_lintegral_enorm] using h

theorem condExp_lim {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {m : MeasurableSpace α} {X Y : α → ℝ} {Xs Ys : ℕ → α → ℝ}
    (hX : Integrable X μ) (hY : Integrable Y μ) (hXs : ∀ n, Integrable (Xs n) μ)
    (hYs : ∀ n, Integrable (Ys n) μ)
    (cX : Tendsto (fun n => eLpNorm (fun x => Xs n x - X x) 1 μ) atTop (𝓝 0))
    (cY : Tendsto (fun n => eLpNorm (fun x => Ys n x - Y x) 1 μ) atTop (𝓝 0))
    (h : ∀ n, μ[Xs n | m] =ᵐ[μ] μ[Ys n | m]) : μ[X | m] =ᵐ[μ] μ[Y | m] := by
  have key : ∀ n, eLpNorm (μ[X | m] - μ[Y | m]) 1 μ ≤
      eLpNorm (fun x => Xs n x - X x) 1 μ + eLpNorm (fun x => Ys n x - Y x) 1 μ := by
    intro n
    have e1 : μ[Xs n - X | m] =ᵐ[μ] μ[Xs n | m] - μ[X | m] := condExp_sub (hXs n) hX m
    have e2 : μ[Ys n - Y | m] =ᵐ[μ] μ[Ys n | m] - μ[Y | m] := condExp_sub (hYs n) hY m
    have e3 : μ[X | m] - μ[Y | m] =ᵐ[μ] μ[Ys n - Y | m] - μ[Xs n - X | m] := by
      filter_upwards [e1, e2, h n] with ω h1 h2 h3
      simp only [Pi.sub_apply] at h1 h2 ⊢
      rw [h1, h2, h3]; ring
    rw [eLpNorm_congr_ae e3]
    refine (eLpNorm_sub_le (MeasureTheory.integrable_condExp (m := m) (μ := μ)
      (f := Ys n - Y)).1 (MeasureTheory.integrable_condExp (m := m) (μ := μ)
      (f := Xs n - X)).1 le_rfl).trans ?_
    rw [add_comm]
    exact add_le_add (eLpNorm_condExp_le_eLpNorm _ le_rfl)
      (eLpNorm_condExp_le_eLpNorm _ le_rfl)
  have hz : eLpNorm (μ[X | m] - μ[Y | m]) 1 μ = 0 := by
    have hlim : Tendsto (fun n => eLpNorm (fun x => Xs n x - X x) 1 μ +
        eLpNorm (fun x => Ys n x - Y x) 1 μ) atTop (𝓝 0) := by simpa using cX.add cY
    exact nonpos_iff_eq_zero.1 (ge_of_tendsto' hlim key)
  rw [eLpNorm_eq_zero_iff ((MeasureTheory.integrable_condExp (m := m) (μ := μ) (f := X)).1.sub
    (MeasureTheory.integrable_condExp (m := m) (μ := μ) (f := Y)).1) one_ne_zero] at hz
  filter_upwards [hz] with ω hω
  simpa [sub_eq_zero] using hω

theorem sub_conv {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    {fs gs : ℕ → α → ℝ} (hfs : ∀ n, AEStronglyMeasurable (fs n) μ)
    (hgs : ∀ n, AEStronglyMeasurable (gs n) μ) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ)
    (cf : Tendsto (fun n => eLpNorm (fun ω => fs n ω - f ω) 2 μ) atTop (𝓝 0))
    (cg : Tendsto (fun n => eLpNorm (fun ω => gs n ω - g ω) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun ω => (fs n ω - gs n ω) - (f ω - g ω)) 2 μ) atTop
      (𝓝 0) := by
  refine tendsto_of_le_add cf cg (fun n => ?_)
  calc eLpNorm (fun ω => (fs n ω - gs n ω) - (f ω - g ω)) 2 μ
      = eLpNorm ((fun ω => fs n ω - f ω) - fun ω => gs n ω - g ω) 2 μ := by
        congr 1; funext ω; simp only [Pi.sub_apply]; ring
    _ ≤ _ := eLpNorm_sub_le ((hfs n).sub hf) ((hgs n).sub hg) one_le_two

theorem pm_mono (P : Measure Ω) [SFinite P] {t T : ℝ≥0} (ht : t ≤ T) : pm P t ≤ pm P T :=
  Measure.prod_mono (Measure.restrict_mono (Set.Icc_subset_Icc le_rfl (by exact_mod_cast ht))
    le_rfl) le_rfl

theorem ioc_sub {s t T : ℝ≥0} (ht : t ≤ T) : Set.Ioc (s : ℝ) t ⊆ Set.Icc 0 T :=
  fun x hx => ⟨(NNReal.coe_nonneg s).trans hx.1.le, hx.2.trans (by exact_mod_cast ht)⟩

theorem ioc_integrable {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0} {F : ℝ × Ω → ℝ}
    (hF : Integrable F (pm P T)) {s t : ℝ≥0} (ht : t ≤ T) :
    Integrable (fun ω => ∫ r in Set.Ioc (s : ℝ) t, F (r, ω)) P := by
  have hle : (volume.restrict (Set.Ioc (s : ℝ) t)).prod P ≤ pm P T :=
    Measure.prod_mono (Measure.restrict_mono (ioc_sub ht) le_rfl) le_rfl
  exact (hF.mono_measure hle).integral_prod_right

theorem ioc_bound {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0} {F G : ℝ × Ω → ℝ}
    (hF : Integrable F (pm P T)) (hG : Integrable G (pm P T)) {s t : ℝ≥0} (ht : t ≤ T) :
    eLpNorm (fun ω => (∫ r in Set.Ioc (s : ℝ) t, F (r, ω)) - ∫ r in Set.Ioc (s : ℝ) t, G (r, ω))
      1 P ≤ eLpNorm (fun q => F q - G q) 1 (pm P T) := by
  have hle : volume.restrict (Set.Ioc (s : ℝ) t) ≤ volume.restrict (Set.Icc (0 : ℝ) T) :=
    Measure.restrict_mono (ioc_sub ht) le_rfl
  rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_one_eq_lintegral_enorm,
    ← nested_eq P T (fun q => ‖F q - G q‖ₑ) ((hF.1.sub hG.1).enorm)]
  refine lintegral_mono_ae ?_
  filter_upwards [hF.prod_left_ae, hG.prod_left_ae] with ω hFω hGω
  have e : (∫ r in Set.Ioc (s : ℝ) t, F (r, ω)) - ∫ r in Set.Ioc (s : ℝ) t, G (r, ω) =
      ∫ r in Set.Ioc (s : ℝ) t, (F (r, ω) - G (r, ω)) :=
    (integral_sub (hFω.mono_measure hle) (hGω.mono_measure hle)).symm
  rw [e]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  exact lintegral_mono' hle (fun r => le_rfl)

theorem xi_memLp {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    (G : SimpleIntegrand 𝓕 P T) (i : Fin G.r) : MemLp (G.ξ i) 2 P := by
  refine ⟨((G.meas i).mono (𝓕.le _)).aestronglyMeasurable, ?_⟩
  have h := G.sq i
  rw [lint_sq_eq] at h
  exact lt_top_of_pow two_ne_zero h

theorem eval_memLp {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0}
    (G : SimpleIntegrand 𝓕 P T) (t : ℝ≥0) :
    MemLp (fun q : ℝ × Ω => G.eval q.1.toNNReal q.2) 2 (pm P t) := by
  have hg : MemLp (fun q : ℝ × Ω => ∑ i, ‖G.ξ i q.2‖) 2 (pm P t) :=
    memLp_finsetSum _ (fun i _ => ((xi_memLp G i).norm).comp_snd _)
  refine hg.of_le (prog_aesm (simple_eval_progressive G) t) (ae_of_all _ fun q => ?_)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg (G.ξ i q.2))]
  simp only [SimpleIntegrand.eval]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  split_ifs <;> simp

theorem eval_conv_iff {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {T : ℝ≥0}
    {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyProgressive 𝓕 H) (Hs : ℕ → SimpleIntegrand 𝓕 P T) :
    Tendsto (fun m => ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
        ‖(Hs m).eval s.toNNReal ω - H s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P) atTop (𝓝 0) ↔
      Tendsto (fun m => eLpNorm (fun q : ℝ × Ω => (Hs m).eval q.1.toNNReal q.2 -
        H q.1.toNNReal q.2) 2 (pm P T)) atTop (𝓝 0) := by
  have e : ∀ m, ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
        ‖(Hs m).eval s.toNNReal ω - H s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P =
      eLpNorm (fun q : ℝ × Ω => (Hs m).eval q.1.toNNReal q.2 - H q.1.toNNReal q.2) 2
        (pm P T) ^ 2 := fun m => prog_N2_eq (prog_sub (simple_eval_progressive (Hs m)) hH) T
  simp_rw [e]
  exact tendsto_sq_iff _

theorem eval_sub_aesm {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {H : ℝ≥0 → Ω → ℝ}
    (hH : IsStronglyProgressive 𝓕 H) (G : SimpleIntegrand 𝓕 P T) (t : ℝ≥0) :
    AEStronglyMeasurable (fun q : ℝ × Ω => G.eval q.1.toNNReal q.2 - H q.1.toNNReal q.2)
      (pm P t) :=
  prog_aesm (prog_sub (simple_eval_progressive G) hH) t

theorem sub_tri {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g h : α → ℝ}
    (hf : AEStronglyMeasurable (fun x => f x - h x) μ)
    (hg : AEStronglyMeasurable (fun x => g x - h x) μ) :
    eLpNorm (fun x => f x - g x) 2 μ ≤
      eLpNorm (fun x => f x - h x) 2 μ + eLpNorm (fun x => g x - h x) 2 μ := by
  calc eLpNorm (fun x => f x - g x) 2 μ
      = eLpNorm ((fun x => f x - h x) - fun x => g x - h x) 2 μ := by
        congr 1; funext x; simp only [Pi.sub_apply]; ring
    _ ≤ _ := eLpNorm_sub_le hf hg one_le_two

theorem L2F_memLp {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {T : ℝ≥0}
    {F : ℝ≥0 → Ω → ℝ} (hL : L2F 𝓕 P T F) {t : ℝ≥0} (ht : t ≤ T) :
    MemLp (fun q : ℝ × Ω => F q.1.toNNReal q.2) 2 (pm P t) :=
  ⟨prog_aesm hL.1 t, (eLpNorm_mono_measure _ (pm_mono P ht)).trans_lt (L2F_eLp hL)⟩

theorem prog_aesm_at {E : Type*} [TopologicalSpace E] {𝓕 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {F : ℝ≥0 → Ω → E} (hF : IsStronglyProgressive 𝓕 F) (s : ℝ≥0) :
    AEStronglyMeasurable (F s) P :=
  ((hF.stronglyAdapted s).mono (𝓕.le s)).aestronglyMeasurable

theorem sm_limUnder {X : Type*} (mX : MeasurableSpace X) (f : ℕ → X → ℝ)
    (hf : ∀ n, StronglyMeasurable[mX] (f n)) :
    StronglyMeasurable[mX] (fun x => limUnder atTop (fun n => f n x)) :=
  StronglyMeasurable.limUnder hf

noncomputable def nF (P : Measure Ω) (p : ℝ≥0∞) (F : ℝ≥0 → Ω → ℝ) (s : ℝ) : ℝ≥0∞ :=
  eLpNorm (F s.toNNReal) p P

theorem nF_eq (P : Measure Ω) (F : ℝ≥0 → Ω → ℝ) (n : ℕ) (hn : n ≠ 0) (s : ℝ) :
    nF P n F s = (∫⁻ ω, ‖F s.toNNReal ω‖ₑ ^ (n : ℝ) ∂P) ^ (1 / (n : ℝ)) := by
  unfold nF
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by exact_mod_cast hn) (by simp),
    ENNReal.toReal_natCast]

theorem nF_aem {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {F : ℝ≥0 → Ω → ℝ}
    (hF : IsStronglyProgressive 𝓕 F) (n : ℕ) (hn : n ≠ 0) (t : ℝ≥0) :
    AEMeasurable (nF P n F) (volume.restrict (Set.Icc (0 : ℝ) t)) := by
  have h : AEMeasurable (fun q : ℝ × Ω => ‖F q.1.toNNReal q.2‖ₑ ^ (n : ℝ)) (pm P t) :=
    (prog_aesm hF t).enorm.pow_const _
  have h2 := (AEMeasurable.lintegral_prod_right' h).pow_const (1 / (n : ℝ))
  refine h2.congr (ae_of_all _ fun s => ?_)
  exact (nF_eq P F n hn s).symm

theorem nF_pow_eq {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {F : ℝ≥0 → Ω → ℝ}
    (hF : IsStronglyProgressive 𝓕 F) (n : ℕ) (hn : n ≠ 0) (t : ℝ≥0) :
    eLpNorm (nF P n F) n (volume.restrict (Set.Icc (0 : ℝ) t)) ^ n =
      ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) t, ‖F s.toNNReal ω‖ₑ ^ n ∂volume ∂P := by
  rw [← lint_pow_eq _ _ n hn]
  simp only [enorm_eq_self, nF, ← lint_pow_eq P _ n hn]
  exact lintegral_lintegral_swap ((prog_aesm hF t).enorm.pow_const n)

theorem nested_mono {P : Measure Ω} {t T : ℝ≥0} (ht : t ≤ T) (g : ℝ → Ω → ℝ≥0∞) :
    ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) t, g s ω ∂volume ∂P ≤
      ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, g s ω ∂volume ∂P :=
  lintegral_mono fun ω => lintegral_mono_set (Set.Icc_subset_Icc le_rfl (by exact_mod_cast ht))

theorem M_le {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {F : ℝ≥0 → Ω → ℝ}
    (hF : IsStronglyProgressive 𝓕 F) {k : ℕ} (hk : 1 ≤ k) (t : ℝ≥0) :
    eLpNorm (nF P ((2 * k : ℕ) : ℝ≥0∞) F) ((2 : ℕ) : ℝ≥0∞) (volume.restrict (Set.Icc (0 : ℝ) t))
      ≤ eLpNorm (nF P ((2 * k : ℕ) : ℝ≥0∞) F) ((2 * k : ℕ) : ℝ≥0∞)
          (volume.restrict (Set.Icc (0 : ℝ) t)) *
        (volume.restrict (Set.Icc (0 : ℝ) t)) Set.univ ^
          (1 / ((2 : ℕ) : ℝ≥0∞).toReal - 1 / ((2 * k : ℕ) : ℝ≥0∞).toReal) :=
  eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Nat.cast_le.2 (by omega))
    (nF_aem hF (2 * k) (by omega) t).aestronglyMeasurable

theorem M_const_ne_top {k : ℕ} (hk : 1 ≤ k) (t : ℝ≥0) :
    (volume.restrict (Set.Icc (0 : ℝ) t)) Set.univ ^
      (1 / ((2 : ℕ) : ℝ≥0∞).toReal - 1 / ((2 * k : ℕ) : ℝ≥0∞).toReal) ≠ ⊤ := by
  refine ENNReal.rpow_ne_top_of_nonneg ?_ ?_
  · have hk2 : ((2 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by
      push_cast
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    rw [ENNReal.toReal_natCast, ENNReal.toReal_natCast, sub_nonneg]
    exact one_div_le_one_div_of_le (by norm_num) hk2
  · simp

theorem M_triangle {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {F G : ℝ≥0 → Ω → ℝ}
    (hF : IsStronglyProgressive 𝓕 F) (hG : IsStronglyProgressive 𝓕 G) {k : ℕ} (hk : 1 ≤ k)
    (t : ℝ≥0) :
    eLpNorm (nF P ((2 * k : ℕ) : ℝ≥0∞) (fun s ω => F s ω + G s ω)) ((2 : ℕ) : ℝ≥0∞)
        (volume.restrict (Set.Icc (0 : ℝ) t)) ≤
      eLpNorm (nF P ((2 * k : ℕ) : ℝ≥0∞) F) ((2 : ℕ) : ℝ≥0∞)
          (volume.restrict (Set.Icc (0 : ℝ) t)) +
        eLpNorm (nF P ((2 * k : ℕ) : ℝ≥0∞) G) ((2 : ℕ) : ℝ≥0∞)
          (volume.restrict (Set.Icc (0 : ℝ) t)) := by
  have hpt : ∀ s, nF P ((2 * k : ℕ) : ℝ≥0∞) (fun s ω => F s ω + G s ω) s ≤
      (nF P ((2 * k : ℕ) : ℝ≥0∞) F + nF P ((2 * k : ℕ) : ℝ≥0∞) G) s := by
    intro s
    exact eLpNorm_add_le (prog_aesm_at hF _) (prog_aesm_at hG _) (by exact_mod_cast (by omega : 1 ≤ 2 * k))
  refine (eLpNorm_mono_enorm (fun s => ?_)).trans (eLpNorm_add_le
    (nF_aem hF (2 * k) (by omega) t).aestronglyMeasurable
    (nF_aem hG (2 * k) (by omega) t).aestronglyMeasurable (by norm_num))
  simpa only [enorm_eq_self] using hpt s

theorem rpow_half_pow_two (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

theorem int_nF_eq {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {F : ℝ≥0 → Ω → ℝ}
    (hF : IsStronglyProgressive 𝓕 F) {k : ℕ} (hk : 1 ≤ k) (t : ℝ≥0)
    (hfin : eLpNorm (nF P ((2 * k : ℕ) : ℝ≥0∞) F) ((2 : ℕ) : ℝ≥0∞)
      (volume.restrict (Set.Icc (0 : ℝ) t)) < ⊤) :
    ∫ s in Set.Icc (0 : ℝ) t, (∫ ω, |F s.toNNReal ω| ^ (2 * k) ∂P) ^ (1 / (k : ℝ)) =
      (eLpNorm (nF P ((2 * k : ℕ) : ℝ≥0∞) F) ((2 : ℕ) : ℝ≥0∞)
        (volume.restrict (Set.Icc (0 : ℝ) t)) ^ 2).toReal := by
  have e1 : ∀ s : ℝ, (∫ ω, |F s.toNNReal ω| ^ (2 * k) ∂P) ^ (1 / (k : ℝ)) =
      (nF P ((2 * k : ℕ) : ℝ≥0∞) F s ^ 2).toReal := fun s =>
    moment_real_eq (prog_aesm_at hF _) hk
  simp_rw [e1]
  have haem : AEMeasurable (fun s => nF P ((2 * k : ℕ) : ℝ≥0∞) F s ^ 2)
      (volume.restrict (Set.Icc (0 : ℝ) t)) :=
    (nF_aem hF (2 * k) (by omega) t).pow_const 2
  have hlint : ∫⁻ s, nF P ((2 * k : ℕ) : ℝ≥0∞) F s ^ 2 ∂(volume.restrict (Set.Icc (0 : ℝ) t)) =
      eLpNorm (nF P ((2 * k : ℕ) : ℝ≥0∞) F) ((2 : ℕ) : ℝ≥0∞)
        (volume.restrict (Set.Icc (0 : ℝ) t)) ^ 2 := by
    simpa only [enorm_eq_self] using lint_pow_eq (volume.restrict (Set.Icc (0 : ℝ) t))
      (nF P ((2 * k : ℕ) : ℝ≥0∞) F) 2 two_ne_zero
  rw [integral_toReal haem (ae_lt_top' haem (by rw [hlint]; exact (ENNReal.pow_lt_top hfin).ne)),
    hlint]

section Brownian

variable {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ}

theorem bm_coord_meas (hB : IsStdBrownian P B) (j : Fin d) (t : ℝ≥0) :
    Measurable (fun ω => B t ω j) :=
  (measurable_pi_apply j).comp (hB.meas t)

theorem memLp_mul_incr (hB : IsStdBrownian P B) (j : Fin d) {n : ℕ} (hn : n ≠ 0) {a b : ℝ≥0}
    {ξ : Ω → ℝ} (hm : StronglyMeasurable[brownianFiltration hB a] ξ) (hξ : MemLp ξ n P)
    (hab : a ≤ b) :
    MemLp (fun ω => ξ ω * (B b ω j - B a ω j)) n P := by
  refine ⟨(hm.mono ((brownianFiltration hB).le a)).aestronglyMeasurable.mul
    ((bm_coord_meas hB j b).sub (bm_coord_meas hB j a)).aestronglyMeasurable, ?_⟩
  apply lt_top_of_pow hn
  rw [← lint_pow_eq P _ n hn]
  simp_rw [enorm_mul, mul_pow]
  have hg0 : Measurable[MeasurableSpace.comap (fun ω => B b ω - B a ω) inferInstance]
      (fun ω => B b ω - B a ω) := Measurable.of_comap_le le_rfl
  have hgv : Measurable (fun v : Fin d → ℝ => ‖v j‖ₑ ^ n) :=
    ((measurable_pi_apply j).enorm).pow_const n
  have hg : Measurable[MeasurableSpace.comap (fun ω => B b ω - B a ω) inferInstance]
      (fun ω => ‖B b ω j - B a ω j‖ₑ ^ n) := hgv.comp hg0
  have hf : Measurable[brownianFiltration hB a] (fun ω => ‖ξ ω‖ₑ ^ n) :=
    (measurable_enorm.pow_const n).comp hm.measurable
  have hmul : ∫⁻ ω, ‖ξ ω‖ₑ ^ n * ‖B b ω j - B a ω j‖ₑ ^ n ∂P =
      (∫⁻ ω, ‖ξ ω‖ₑ ^ n ∂P) * ∫⁻ ω, ‖B b ω j - B a ω j‖ₑ ^ n ∂P :=
    lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      ((brownianFiltration hB).le a) ((hB.meas b).sub (hB.meas a)).comap_le
      (bm_indep_increment hB hab) hf hg
  rw [hmul]
  refine ENNReal.mul_lt_top ((lint_pow_eq P ξ n hn).trans_lt (ENNReal.pow_lt_top hξ.2)) ?_
  have hlaw := bm_increment_law hB hab j
  rw [hlaw.lintegral_comp (f := fun x : ℝ => ‖x‖ₑ ^ n) (by fun_prop)]
  have hg := memLp_id_gaussianReal' (μ := 0) (v := b - a) (n : ℝ≥0∞) (by simp)
  have := (lint_pow_eq (gaussianReal 0 (b - a)) id n hn).trans_lt (ENNReal.pow_lt_top hg.2)
  simpa using this

theorem simple_integral_memLp_pow (hB : IsStdBrownian P B) {T : ℝ≥0}
    (G : SimpleIntegrand (brownianFiltration hB) P T) (j : Fin d) (n : ℕ) (hn : n ≠ 0)
    (hξ : ∀ i, MemLp (G.ξ i) n P) (u : ℝ≥0) :
    MemLp (G.integral (fun s ω => B s ω j) u) n P := by
  have e : G.integral (fun s ω => B s ω j) u = fun ω => ∑ i, G.ξ i ω *
      (B (min (G.t i.succ) u) ω j - B (min (G.t i.castSucc) u) ω j) := rfl
  rw [e]
  refine memLp_finsetSum _ (fun i _ => ?_)
  show MemLp (fun ω => G.ξ i ω * (B (min (G.t i.succ) u) ω j - B (min (G.t i.castSucc) u) ω j))
    n P
  have hmono : G.t i.castSucc ≤ G.t i.succ := G.mono (Fin.castSucc_le_succ i)
  by_cases h : G.t i.castSucc ≤ u
  · rw [min_eq_left h]
    exact memLp_mul_incr hB j hn (G.meas i) (hξ i) (le_min hmono h)
  · push_neg at h
    rw [min_eq_right h.le, min_eq_right (h.le.trans hmono)]
    simp only [sub_self, mul_zero]
    exact memLp_const 0

theorem isom_eLp (hB : IsStdBrownian P B) {T : ℝ≥0}
    (G : SimpleIntegrand (brownianFiltration hB) P T) (j : Fin d) {t : ℝ≥0} (ht : t ≤ T) :
    eLpNorm (G.integral (fun s ω => B s ω j) t) 2 P =
      eLpNorm (fun q : ℝ × Ω => G.eval q.1.toNNReal q.2) 2 (pm P t) := by
  have h := simple_isometry hB G G j j ht
  rw [if_pos rfl] at h
  have hI := simple_integral_memLp hB G j t
  have hE := eval_memLp G t
  have h1 : ∫ ω, G.integral (fun s ω => B s ω j) t ω * G.integral (fun s ω => B s ω j) t ω ∂P
      = (eLpNorm (G.integral (fun s ω => B s ω j) t) 2 P ^ 2).toReal := int_mul_self hI.1
  have h2 : ∫ ω, ∫ s in Set.Icc (0 : ℝ) t, G.eval s.toNNReal ω * G.eval s.toNNReal ω ∂volume ∂P
      = (eLpNorm (fun q : ℝ × Ω => G.eval q.1.toNNReal q.2) 2 (pm P t) ^ 2).toReal :=
    (integral_prod_symm _ (hE.integrable_mul hE)).symm.trans (int_mul_self hE.1)
  rw [h1, h2] at h
  exact eq_of_sq_eq ((ENNReal.toReal_eq_toReal_iff' (ENNReal.pow_lt_top hI.2).ne
    (ENNReal.pow_lt_top hE.2).ne).1 h)

theorem isom_diff (hB : IsStdBrownian P B) {T : ℝ≥0}
    (G G' : SimpleIntegrand (brownianFiltration hB) P T) (j : Fin d) {t : ℝ≥0} (ht : t ≤ T) :
    eLpNorm (fun ω => G.integral (fun s ω => B s ω j) t ω -
        G'.integral (fun s ω => B s ω j) t ω) 2 P =
      eLpNorm (fun q : ℝ × Ω => G.eval q.1.toNNReal q.2 - G'.eval q.1.toNNReal q.2) 2
        (pm P t) := by
  obtain ⟨D, hDe, hDi, -⟩ := simple_add G G' (-1)
  have e1 : (fun ω => G.integral (fun s ω => B s ω j) t ω -
      G'.integral (fun s ω => B s ω j) t ω) = D.integral (fun s ω => B s ω j) t := by
    funext ω; rw [hDi]; ring
  have e2 : (fun q : ℝ × Ω => G.eval q.1.toNNReal q.2 - G'.eval q.1.toNNReal q.2) =
      fun q => D.eval q.1.toNNReal q.2 := by
    funext q; rw [hDe]; ring
  rw [e1, e2]
  exact isom_eLp hB D j ht

theorem approx_conv (hB : IsStdBrownian P B) {j : Fin d} {T : ℝ≥0} {H J : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H J)
    (Gs : ℕ → SimpleIntegrand (brownianFiltration hB) P T)
    (hG : Tendsto (fun m => eLpNorm (fun q : ℝ × Ω => (Gs m).eval q.1.toNNReal q.2 -
      H q.1.toNNReal q.2) 2 (pm P T)) atTop (𝓝 0))
    {t : ℝ≥0} (ht : t ≤ T) :
    Tendsto (fun m => eLpNorm (fun ω => (Gs m).integral (fun s ω => B s ω j) t ω - J t ω) 2 P)
      atTop (𝓝 0) := by
  obtain ⟨hL, hA, Hs, h1, h2⟩ := hJ
  rw [eval_conv_iff hL.1] at h1
  have h2 := h2 t ht
  simp_rw [lint_sq_eq, tendsto_sq_iff] at h2
  have hJm : AEStronglyMeasurable (J t) P :=
    ((hA t).mono ((brownianFiltration hB).le t)).aestronglyMeasurable
  refine tendsto_of_le_add (a := fun m => eLpNorm (fun q : ℝ × Ω => (Gs m).eval q.1.toNNReal q.2 -
      H q.1.toNNReal q.2) 2 (pm P T) + eLpNorm (fun q : ℝ × Ω => (Hs m).eval q.1.toNNReal q.2 -
      H q.1.toNNReal q.2) 2 (pm P T)) (by simpa using hG.add h1) h2 (fun m => ?_)
  beta_reduce
  have hGm := (simple_integral_measurable (bm_coord_meas hB j) (Gs m) t).aestronglyMeasurable
    (μ := P)
  have hHm := (simple_integral_measurable (bm_coord_meas hB j) (Hs m) t).aestronglyMeasurable
    (μ := P)
  have hdiff : eLpNorm (fun ω => (Gs m).integral (fun s ω => B s ω j) t ω -
      (Hs m).integral (fun s ω => B s ω j) t ω) 2 P ≤
      eLpNorm (fun q : ℝ × Ω => (Gs m).eval q.1.toNNReal q.2 - H q.1.toNNReal q.2) 2 (pm P T) +
      eLpNorm (fun q : ℝ × Ω => (Hs m).eval q.1.toNNReal q.2 - H q.1.toNNReal q.2) 2 (pm P T) := by
    rw [isom_diff hB (Gs m) (Hs m) j ht]
    have hA1 : AEStronglyMeasurable (fun q : ℝ × Ω => (Gs m).eval q.1.toNNReal q.2 -
        H q.1.toNNReal q.2) (pm P T) := eval_sub_aesm hL.1 (Gs m) T
    have hA2 : AEStronglyMeasurable (fun q : ℝ × Ω => (Hs m).eval q.1.toNNReal q.2 -
        H q.1.toNNReal q.2) (pm P T) := eval_sub_aesm hL.1 (Hs m) T
    exact (eLpNorm_mono_measure _ (pm_mono P ht)).trans
      (sub_tri (f := fun q : ℝ × Ω => (Gs m).eval q.1.toNNReal q.2)
        (g := fun q : ℝ × Ω => (Hs m).eval q.1.toNNReal q.2)
        (h := fun q : ℝ × Ω => H q.1.toNNReal q.2) hA1 hA2)
  calc eLpNorm (fun ω => (Gs m).integral (fun s ω => B s ω j) t ω - J t ω) 2 P
      = eLpNorm ((fun ω => (Gs m).integral (fun s ω => B s ω j) t ω -
          (Hs m).integral (fun s ω => B s ω j) t ω) +
          fun ω => (Hs m).integral (fun s ω => B s ω j) t ω - J t ω) 2 P := by
        congr 1; funext ω; simp only [Pi.add_apply]; ring
    _ ≤ _ := eLpNorm_add_le (hGm.sub hHm) (hHm.sub hJm) one_le_two
    _ ≤ _ := add_le_add hdiff le_rfl

theorem ito_memLp' (hB : IsStdBrownian P B) {j : Fin d} {T : ℝ≥0} {H J : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H J) {t : ℝ≥0}
    (ht : t ≤ T) : MemLp (J t) 2 P := by
  obtain ⟨hL, hA, Hs, h1, h2⟩ := hJ
  have h2 := h2 t ht
  simp_rw [lint_sq_eq, tendsto_sq_iff] at h2
  obtain ⟨m, hm⟩ := (h2.eventually (gt_mem_nhds zero_lt_one)).exists
  have hd : MemLp (fun ω => (Hs m).integral (fun s ω => B s ω j) t ω - J t ω) 2 P :=
    ⟨(simple_integral_measurable (bm_coord_meas hB j) (Hs m) t).aestronglyMeasurable.sub
      ((hA t).mono ((brownianFiltration hB).le t)).aestronglyMeasurable,
      hm.trans ENNReal.one_lt_top⟩
  have := (simple_integral_memLp hB (Hs m) j t).sub hd
  convert this using 1
  funext ω; simp

end Brownian

end Peng1990.SMP.ItoAux

namespace Peng1990.SMP

open ItoAux

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

section Generic

variable {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {W : ℝ≥0 → Ω → ℝ}
  {H H' J J' : ℝ≥0 → Ω → ℝ}

theorem ito_zero : IsItoIntegral 𝓕 P T W (fun _ _ => 0) (fun _ _ => 0) := by
  refine ⟨⟨isStronglyProgressive_const _ _, by simp⟩, fun _ => stronglyMeasurable_const,
    fun _ => zeroSI 𝓕 P T, ?_, ?_⟩
  · simp
  · intro t _; simp

theorem ito_smul (hJ : IsItoIntegral 𝓕 P T W H J) (c : ℝ) :
    IsItoIntegral 𝓕 P T W (fun s ω => c * H s ω) (fun t ω => c * J t ω) := by
  obtain ⟨hL, hA, Hs, h1, h2⟩ := hJ
  choose G hGe hGi _ using fun m => simple_add (zeroSI 𝓕 P T) (Hs m) c
  have hc : ‖c‖ₑ ^ 2 ≠ ⊤ := by simp
  refine ⟨⟨fun i => (hL.1 i).const_mul c, ?_⟩, fun i => (hA i).const_mul c, G, ?_, ?_⟩
  · simp_rw [enorm_mul, mul_pow]
    simp_rw [lintegral_const_mul' _ _ hc]
    exact ENNReal.mul_lt_top (by simp) hL.2
  · have : ∀ m, (∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
        ‖(G m).eval s.toNNReal ω - c * H s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P) =
        ‖c‖ₑ ^ 2 * ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
        ‖(Hs m).eval s.toNNReal ω - H s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P := by
      intro m
      simp_rw [hGe, zeroSI_eval, zero_add, ← mul_sub, enorm_mul, mul_pow,
        lintegral_const_mul' _ _ hc]
    simp_rw [this]
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr hc)
  · intro t ht
    have : ∀ m, (∫⁻ ω, ‖(G m).integral W t ω - c * J t ω‖ₑ ^ 2 ∂P) =
        ‖c‖ₑ ^ 2 * ∫⁻ ω, ‖(Hs m).integral W t ω - J t ω‖ₑ ^ 2 ∂P := by
      intro m
      simp_rw [hGi, zeroSI_integral, zero_add, ← mul_sub, enorm_mul, mul_pow,
        lintegral_const_mul' _ _ hc]
    simp_rw [this]
    simpa using ENNReal.Tendsto.const_mul (h2 t ht) (Or.inr hc)

theorem ito_congr (hJ : IsItoIntegral 𝓕 P T W H J) (hJ'a : StronglyAdapted 𝓕 J')
    (h : ∀ t ≤ T, J t =ᵐ[P] J' t) : IsItoIntegral 𝓕 P T W H J' := by
  obtain ⟨hL, hA, Hs, h1, h2⟩ := hJ
  refine ⟨hL, hJ'a, Hs, h1, fun t ht => ?_⟩
  convert h2 t ht using 2 with m
  refine lintegral_congr_ae ?_
  filter_upwards [h t ht] with ω hω
  rw [hω]

theorem ito_congr_integrand [SFinite P] (hJ : IsItoIntegral 𝓕 P T W H J)
    (hH' : L2F 𝓕 P T H')
    (h : ∀ᵐ q ∂((volume.restrict (Set.Icc (0 : ℝ) T)).prod P),
      H q.1.toNNReal q.2 = H' q.1.toNNReal q.2) :
    IsItoIntegral 𝓕 P T W H' J := by
  obtain ⟨hL, hA, Hs, h1, h2⟩ := hJ
  refine ⟨hH', hA, Hs, ?_, h2⟩
  convert h1 using 1
  funext m
  have he := simple_eval_progressive (Hs m)
  rw [nested_eq P T _ ((prog_aesm (prog_sub he hH'.1) T).enorm.pow_const 2),
    nested_eq P T _ ((prog_aesm (prog_sub he hL.1) T).enorm.pow_const 2)]
  refine lintegral_congr_ae ?_
  filter_upwards [h] with q hq
  simp only [hq]

theorem ito_zero_at_zero (hJ : IsItoIntegral 𝓕 P T W H J) : J 0 =ᵐ[P] 0 := by
  obtain ⟨hL, hA, Hs, h1, h2⟩ := hJ
  have h0 := h2 0 bot_le
  simp only [simple_integral_zero, zero_sub, enorm_neg] at h0
  have hz : ∫⁻ ω, ‖J 0 ω‖ₑ ^ 2 ∂P = 0 := tendsto_nhds_unique tendsto_const_nhds h0
  have hm : AEMeasurable (fun ω => ‖J 0 ω‖ₑ ^ 2) P :=
    ((hA 0).mono (𝓕.le 0)).aestronglyMeasurable.enorm.pow_const 2
  rw [lintegral_eq_zero_iff' hm] at hz
  filter_upwards [hz] with ω hω
  simpa using hω

theorem ito_add [SFinite P] (hW : ∀ t, Measurable (W t)) (hJ : IsItoIntegral 𝓕 P T W H J)
    (hJ' : IsItoIntegral 𝓕 P T W H' J') :
    IsItoIntegral 𝓕 P T W (fun s ω => H s ω + H' s ω) (fun t ω => J t ω + J' t ω) := by
  obtain ⟨hL, hA, Hs, h1, h2⟩ := hJ
  obtain ⟨hL', hA', Hs', h1', h2'⟩ := hJ'
  choose G hGe hGi _ using fun m => simple_add (Hs m) (Hs' m) 1
  have hpH := prog_aesm (P := P) hL.1 T
  have hpH' := prog_aesm (P := P) hL'.1 T
  refine ⟨⟨prog_add hL.1 hL'.1, ?_⟩, fun i => (hA i).add (hA' i), G, ?_, ?_⟩
  · rw [prog_N2_eq (prog_add hL.1 hL'.1) T]
    refine ENNReal.pow_lt_top ?_
    exact (eLpNorm_add_le hpH hpH' one_le_two).trans_lt
      (ENNReal.add_lt_top.2 ⟨L2F_eLp hL, L2F_eLp hL'⟩)
  · have hev : ∀ m, IsStronglyProgressive 𝓕 (Hs m).eval := fun m => simple_eval_progressive _
    have hev' : ∀ m, IsStronglyProgressive 𝓕 (Hs' m).eval := fun m => simple_eval_progressive _
    simp_rw [prog_N2_eq (prog_sub (hev _) hL.1) T, tendsto_sq_iff] at h1
    simp_rw [prog_N2_eq (prog_sub (hev' _) hL'.1) T, tendsto_sq_iff] at h1'
    have hGp : ∀ m, IsStronglyProgressive 𝓕 (G m).eval := fun m => simple_eval_progressive _
    simp_rw [prog_N2_eq (prog_sub (hGp _) (prog_add hL.1 hL'.1)) T, tendsto_sq_iff]
    refine tendsto_of_le_add h1 h1' (fun m => ?_)
    refine le_of_eq_of_le ?_ (eLpNorm_add_le (prog_aesm (prog_sub (hev m) hL.1) T)
      (prog_aesm (prog_sub (hev' m) hL'.1) T) one_le_two)
    congr 1
    funext q
    simp only [hGe, Pi.add_apply]
    ring
  · intro t ht
    have h2 := h2 t ht
    have h2' := h2' t ht
    simp_rw [lint_sq_eq, tendsto_sq_iff] at h2 h2' ⊢
    refine tendsto_of_le_add h2 h2' (fun m => ?_)
    refine le_of_eq_of_le ?_ (eLpNorm_add_le
      ((simple_integral_measurable hW (Hs m) t).sub
        ((hA t).mono (𝓕.le t)).measurable).aestronglyMeasurable
      ((simple_integral_measurable hW (Hs' m) t).sub
        ((hA' t).mono (𝓕.le t)).measurable).aestronglyMeasurable one_le_two)
    congr 1
    funext ω
    simp only [hGi, Pi.add_apply]
    ring

end Generic

variable {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ}
  {T : ℝ≥0} {H H' J J' : ℝ≥0 → Ω → ℝ}

theorem ito_add_B (hB : IsStdBrownian P B) {j : Fin d}
    (hJ : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H J)
    (hJ' : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H' J') :
    IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) (fun s ω => H s ω + H' s ω)
      (fun t ω => J t ω + J' t ω) :=
  ito_add (bm_coord_meas hB j) hJ hJ'

theorem ito_exists (hB : IsStdBrownian P B) (j : Fin d) (hH : L2F (brownianFiltration hB) P T H) :
    ∃ J, IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H J ∧
      IsStronglyProgressive (brownianFiltration hB) J := by
  obtain ⟨Hs, hHs⟩ := simple_dense H hH
  have hconv := (hHs 2 one_le_two hH).2
  have hconv' := (eval_conv_iff hH.1 Hs).1 hconv
  have hev : ∀ n : ℕ, ∀ᶠ m in atTop, eLpNorm (fun q : ℝ × Ω => (Hs m).eval q.1.toNNReal q.2 -
      H q.1.toNNReal q.2) 2 (pm P T) < (2⁻¹ : ℝ≥0∞) ^ n := fun n =>
    (tendsto_order.1 hconv').2 _ (ENNReal.pow_pos (by norm_num) n)
  obtain ⟨φ, hφ, hφa⟩ := extraction_forall_of_eventually hev
  have hcau : ∀ t ≤ T, ∀ N n m, N ≤ n → N ≤ m →
      eLpNorm (fun ω => (Hs (φ n)).integral (fun s ω => B s ω j) t ω -
        (Hs (φ m)).integral (fun s ω => B s ω j) t ω) 2 P < 3 * (2⁻¹ : ℝ≥0∞) ^ N := by
    intro t ht N n m hn hm
    rw [isom_diff hB (Hs (φ n)) (Hs (φ m)) j ht]
    calc eLpNorm (fun q : ℝ × Ω => (Hs (φ n)).eval q.1.toNNReal q.2 -
          (Hs (φ m)).eval q.1.toNNReal q.2) 2 (pm P t)
        ≤ eLpNorm (fun q : ℝ × Ω => (Hs (φ n)).eval q.1.toNNReal q.2 -
          (Hs (φ m)).eval q.1.toNNReal q.2) 2 (pm P T) := eLpNorm_mono_measure _ (pm_mono P ht)
      _ = eLpNorm ((fun q : ℝ × Ω => (Hs (φ n)).eval q.1.toNNReal q.2 - H q.1.toNNReal q.2) -
            fun q => (Hs (φ m)).eval q.1.toNNReal q.2 - H q.1.toNNReal q.2) 2 (pm P T) := by
          congr 1; funext q; simp only [Pi.sub_apply]; ring
      _ ≤ eLpNorm (fun q : ℝ × Ω => (Hs (φ n)).eval q.1.toNNReal q.2 - H q.1.toNNReal q.2) 2
            (pm P T) + eLpNorm (fun q : ℝ × Ω => (Hs (φ m)).eval q.1.toNNReal q.2 -
            H q.1.toNNReal q.2) 2 (pm P T) :=
          eLpNorm_sub_le (eval_sub_aesm hH.1 (Hs (φ n)) T) (eval_sub_aesm hH.1 (Hs (φ m)) T)
            one_le_two
      _ < 2⁻¹ ^ n + 2⁻¹ ^ m := ENNReal.add_lt_add (hφa n) (hφa m)
      _ ≤ 2⁻¹ ^ N + 2⁻¹ ^ N := add_le_add (pow_le_pow_right_of_le_one'
          (by norm_num) hn) (pow_le_pow_right_of_le_one' (by norm_num) hm)
      _ = 2 * 2⁻¹ ^ N := (two_mul _).symm
      _ ≤ 3 * (2⁻¹ : ℝ≥0∞) ^ N := by gcongr; norm_num
  choose I hIp hIae using fun k => simple_progressive_version hB (Hs (φ k)) j
  let J : ℝ≥0 → Ω → ℝ := fun t ω => limUnder atTop (fun k => I k t ω)
  have hJp : IsStronglyProgressive (brownianFiltration hB) J := fun i =>
    sm_limUnder (Subtype.instMeasurableSpace.prod (brownianFiltration hB i))
      (fun n (p : Set.Iic i × Ω) => I n p.1 p.2) (fun n => hIp n i)
  have hIm : ∀ k t, AEStronglyMeasurable (I k t) P := fun k t => prog_aesm_at (hIp k) t
  have hdiff : ∀ t k m, (fun ω => I k t ω - I m t ω) =ᵐ[P] fun ω =>
      (Hs (φ k)).integral (fun s ω => B s ω j) t ω -
        (Hs (φ m)).integral (fun s ω => B s ω j) t ω := by
    intro t k m
    filter_upwards [hIae k t, hIae m t] with ω h1 h2
    rw [h1, h2]
  have hBsum : ∑' N, 3 * (2⁻¹ : ℝ≥0∞) ^ N ≠ ⊤ := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    refine ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.2 ?_)
    exact (tsub_pos_of_lt (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)).ne'
  have hlim : ∀ t ≤ T, ∀ᵐ ω ∂P, Tendsto (fun k => I k t ω) atTop (𝓝 (J t ω)) := by
    intro t ht
    have := Lp.ae_tendsto_of_cauchy_eLpNorm (fun k => hIm k t) one_le_two hBsum
      (fun N n m hn hm => (eLpNorm_congr_ae (hdiff t n m)).trans_lt (hcau t ht N n m hn hm))
    filter_upwards [this] with ω ⟨l, hl⟩
    exact tendsto_nhds_limUnder ⟨l, hl⟩
  have hbound : ∀ t ≤ T, ∀ k, eLpNorm (fun ω => (Hs (φ k)).integral (fun s ω => B s ω j) t ω -
      J t ω) 2 P ≤ 3 * (2⁻¹ : ℝ≥0∞) ^ k := by
    intro t ht k
    have e : (fun ω => (Hs (φ k)).integral (fun s ω => B s ω j) t ω - J t ω) =ᵐ[P]
        fun ω => I k t ω - J t ω := by
      filter_upwards [hIae k t] with ω h; rw [h]
    rw [eLpNorm_congr_ae e]
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun m => (hIm k t).sub (hIm m t))
      (fun ω => I k t ω - J t ω) ?_).trans ?_
    · filter_upwards [hlim t ht] with ω hω
      exact tendsto_const_nhds.sub hω
    · refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
      filter_upwards [eventually_ge_atTop k] with m hm
      exact ((eLpNorm_congr_ae (hdiff t k m)).trans_lt (hcau t ht k k m le_rfl hm)).le
  refine ⟨J, ⟨hH, hJp.stronglyAdapted, fun k => Hs (φ k), ?_, ?_⟩, hJp⟩
  · exact hconv.comp hφ.tendsto_atTop
  · intro t ht
    simp_rw [lint_sq_eq, tendsto_sq_iff]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
      (hbound t ht)
    simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)) (Or.inr ENNReal.ofNat_ne_top)

theorem ito_memLp (hB : IsStdBrownian P B) {j : Fin d}
    (hJ : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H J) {t : ℝ≥0}
    (ht : t ≤ T) : MemLp (J t) 2 P :=
  ito_memLp' hB hJ ht

theorem ito_isometry (hB : IsStdBrownian P B) {j j' : Fin d}
    (hJ : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H J)
    (hJ' : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j') H' J')
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, J t ω * J' t ω ∂P =
      if j = j' then
        ∫ ω, ∫ s in Set.Icc (0 : ℝ) t, H s.toNNReal ω * H' s.toNNReal ω ∂volume ∂P
      else 0 := by
  have hJm := ito_memLp' hB hJ ht
  have hJm' := ito_memLp' hB hJ' ht
  obtain ⟨hL, hA, Hs, h1, h2⟩ := hJ
  obtain ⟨hL', hA', Gs, g1, g2⟩ := hJ'
  have c1 : Tendsto (fun m => eLpNorm (fun ω => (Hs m).integral (fun s ω => B s ω j) t ω -
      J t ω) 2 P) atTop (𝓝 0) := by
    have := h2 t ht; simp_rw [lint_sq_eq, tendsto_sq_iff] at this; exact this
  have c2 : Tendsto (fun m => eLpNorm (fun ω => (Gs m).integral (fun s ω => B s ω j') t ω -
      J' t ω) 2 P) atTop (𝓝 0) := by
    have := g2 t ht; simp_rw [lint_sq_eq, tendsto_sq_iff] at this; exact this
  have hI1 : ∀ m, MemLp ((Hs m).integral (fun s ω => B s ω j) t) 2 P := fun m =>
    simple_integral_memLp hB (Hs m) j t
  have hI2 : ∀ m, MemLp ((Gs m).integral (fun s ω => B s ω j') t) 2 P := fun m =>
    simple_integral_memLp hB (Gs m) j' t
  have hPL := prod_L1 hJm hJm' hI1 hI2 c1 c2
  have hFi : Integrable (fun ω => J t ω * J' t ω) P := hJm.integrable_mul hJm'
  have hFsi : ∀ m, Integrable (fun ω => (Hs m).integral (fun s ω => B s ω j) t ω *
      (Gs m).integral (fun s ω => B s ω j') t ω) P := fun m => (hI1 m).integrable_mul (hI2 m)
  have hconvL := int_conv_of_L1 hFi hFsi hPL
  simp_rw [simple_isometry hB _ _ j j' ht] at hconvL
  by_cases hjj : j = j'
  · simp only [if_pos hjj] at hconvL ⊢
    have hev : ∀ m, ∫ ω, ∫ s in Set.Icc (0 : ℝ) t, (Hs m).eval s.toNNReal ω *
        (Gs m).eval s.toNNReal ω ∂volume ∂P = ∫ q, (Hs m).eval q.1.toNNReal q.2 *
        (Gs m).eval q.1.toNNReal q.2 ∂(pm P t) := fun m =>
      (integral_prod_symm _ ((eval_memLp _ t).integrable_mul (eval_memLp _ t))).symm
    have hHt := L2F_memLp hL ht
    have hHt' := L2F_memLp hL' ht
    have hlimR : ∫ ω, ∫ s in Set.Icc (0 : ℝ) t, H s.toNNReal ω * H' s.toNNReal ω ∂volume ∂P =
        ∫ q, H q.1.toNNReal q.2 * H' q.1.toNNReal q.2 ∂(pm P t) :=
      (integral_prod_symm _ (hHt.integrable_mul hHt')).symm
    have d1 : Tendsto (fun m => eLpNorm (fun q : ℝ × Ω => (Hs m).eval q.1.toNNReal q.2 -
        H q.1.toNNReal q.2) 2 (pm P t)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((eval_conv_iff hL.1 Hs).1 h1) (fun _ => zero_le)
        (fun m => eLpNorm_mono_measure _ (pm_mono P ht))
    have d2 : Tendsto (fun m => eLpNorm (fun q : ℝ × Ω => (Gs m).eval q.1.toNNReal q.2 -
        H' q.1.toNNReal q.2) 2 (pm P t)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((eval_conv_iff hL'.1 Gs).1 g1) (fun _ => zero_le)
        (fun m => eLpNorm_mono_measure _ (pm_mono P ht))
    have hE1 : ∀ m, MemLp (fun q : ℝ × Ω => (Hs m).eval q.1.toNNReal q.2) 2 (pm P t) :=
      fun m => eval_memLp (Hs m) t
    have hE2 : ∀ m, MemLp (fun q : ℝ × Ω => (Gs m).eval q.1.toNNReal q.2) 2 (pm P t) :=
      fun m => eval_memLp (Gs m) t
    have hPR := prod_L1 hHt hHt' hE1 hE2 d1 d2
    have hRi : Integrable (fun q : ℝ × Ω => H q.1.toNNReal q.2 * H' q.1.toNNReal q.2)
        (pm P t) := hHt.integrable_mul hHt'
    have hRsi : ∀ m, Integrable (fun q : ℝ × Ω => (Hs m).eval q.1.toNNReal q.2 *
        (Gs m).eval q.1.toNNReal q.2) (pm P t) := fun m => (hE1 m).integrable_mul (hE2 m)
    have hR := int_conv_of_L1 hRi hRsi hPR
    rw [hlimR]
    simp_rw [hev] at hconvL
    exact tendsto_nhds_unique hconvL hR
  · simp only [if_neg hjj] at hconvL ⊢
    exact tendsto_nhds_unique hconvL tendsto_const_nhds

theorem ito_unique (hB : IsStdBrownian P B) {j : Fin d}
    (hJ : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H J)
    (hJ' : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H' J')
    (h : ∀ᵐ q ∂((volume.restrict (Set.Icc (0 : ℝ) T)).prod P),
      H q.1.toNNReal q.2 = H' q.1.toNNReal q.2) :
    ∀ t ≤ T, J t =ᵐ[P] J' t := by
  intro t ht
  have hJ0 := hJ
  obtain ⟨hL, hA, Hs, h1, h2⟩ := hJ
  have hA' := hJ'.2.1
  rw [eval_conv_iff hL.1] at h1
  have h1' : Tendsto (fun m => eLpNorm (fun q : ℝ × Ω => (Hs m).eval q.1.toNNReal q.2 -
      H' q.1.toNNReal q.2) 2 (pm P T)) atTop (𝓝 0) := by
    refine h1.congr (fun m => eLpNorm_congr_ae ?_)
    filter_upwards [h] with q hq
    rw [hq]
  have c1 := approx_conv hB hJ0 Hs h1 ht
  have c2 := approx_conv hB hJ' Hs h1' ht
  have hJm : AEStronglyMeasurable (J t) P :=
    ((hA t).mono ((brownianFiltration hB).le t)).aestronglyMeasurable
  have hJm' : AEStronglyMeasurable (J' t) P :=
    ((hA' t).mono ((brownianFiltration hB).le t)).aestronglyMeasurable
  have hlim := c1.add c2
  rw [add_zero] at hlim
  have hz : eLpNorm (fun ω => J t ω - J' t ω) 2 P = 0 := by
    refine nonpos_iff_eq_zero.1 (ge_of_tendsto' hlim fun m => ?_)
    have hIm := (simple_integral_measurable (bm_coord_meas hB j) (Hs m) t).aestronglyMeasurable
      (μ := P)
    calc eLpNorm (fun ω => J t ω - J' t ω) 2 P
        = eLpNorm ((fun ω => (Hs m).integral (fun s ω => B s ω j) t ω - J' t ω) -
            fun ω => (Hs m).integral (fun s ω => B s ω j) t ω - J t ω) 2 P := by
          congr 1; funext ω; simp only [Pi.sub_apply]; ring
      _ ≤ _ := eLpNorm_sub_le (hIm.sub hJm') (hIm.sub hJm) one_le_two
      _ = _ := add_comm _ _
  have hz' := (eLpNorm_eq_zero_iff (f := fun ω => J t ω - J' t ω) (hJm.sub hJm')
    two_ne_zero).1 hz
  filter_upwards [hz'] with ω hω
  simpa [sub_eq_zero] using hω

theorem ito_condExp_increment (hB : IsStdBrownian P B) {j : Fin d}
    (hJ : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H J)
    {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) :
    P[fun ω => J t ω - J s ω | brownianFiltration hB s] =ᵐ[P] 0 := by
  have hs : s ≤ T := hst.trans ht
  have hJt := ito_memLp' hB hJ ht
  have hJs := ito_memLp' hB hJ hs
  obtain ⟨hL, hA, Hs, h1, h2⟩ := hJ
  have ct := h2 t ht; simp_rw [lint_sq_eq, tendsto_sq_iff] at ct
  have cs := h2 s hs; simp_rw [lint_sq_eq, tendsto_sq_iff] at cs
  have hI : ∀ n u, MemLp ((Hs n).integral (fun s ω => B s ω j) u) 2 P := fun n u =>
    simple_integral_memLp hB _ j u
  have c2 := sub_conv (fun n => (hI n t).1) (fun n => (hI n s).1) hJt.1 hJs.1 ct cs
  have cX : Tendsto (fun n => eLpNorm (fun ω => ((Hs n).integral (fun s ω => B s ω j) t ω -
      (Hs n).integral (fun s ω => B s ω j) s ω) - (J t ω - J s ω)) 1 P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds c2 (fun _ => zero_le)
      (fun n => eLpNorm_le_eLpNorm_of_exponent_le one_le_two
        (((hI n t).1.sub (hI n s).1).sub (hJt.1.sub hJs.1)))
  have h0 : P[(fun _ => (0 : ℝ)) | brownianFiltration hB s] = 0 := condExp_zero
  have := condExp_lim (m := brownianFiltration hB s) (X := fun ω => J t ω - J s ω)
    (Y := fun _ => (0 : ℝ))
    (Xs := fun n ω => (Hs n).integral (fun s ω => B s ω j) t ω -
      (Hs n).integral (fun s ω => B s ω j) s ω) (Ys := fun _ _ => (0 : ℝ))
    ((hJt.sub hJs).integrable one_le_two) (integrable_zero _ _ P)
    (fun n => ((hI n t).sub (hI n s)).integrable one_le_two) (fun n => integrable_zero _ _ P)
    cX (Tendsto.congr (fun n => by simp) tendsto_const_nhds)
    (fun n => by
      refine (simple_condExp_increment hB (Hs n) j hst ht).trans ?_
      show (0 : Ω → ℝ) =ᵐ[P] P[(fun _ => (0 : ℝ)) | brownianFiltration hB s]
      rw [h0])
  refine this.trans ?_
  rw [h0]

theorem ito_condExp_cov (hB : IsStdBrownian P B) {j j' : Fin d}
    (hJ : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H J)
    (hJ' : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j') H' J')
    {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) :
    P[fun ω => (J t ω - J s ω) * (J' t ω - J' s ω) | brownianFiltration hB s] =ᵐ[P]
      P[fun ω => if j = j' then
          ∫ r in Set.Ioc (s : ℝ) t, H r.toNNReal ω * H' r.toNNReal ω else 0
        | brownianFiltration hB s] := by
  have hs : s ≤ T := hst.trans ht
  have hJt := ito_memLp' hB hJ ht
  have hJs := ito_memLp' hB hJ hs
  have hJt' := ito_memLp' hB hJ' ht
  have hJs' := ito_memLp' hB hJ' hs
  obtain ⟨hL, hA, Hs, h1, h2⟩ := hJ
  obtain ⟨hL', hA', Gs, g1, g2⟩ := hJ'
  have ct := h2 t ht; simp_rw [lint_sq_eq, tendsto_sq_iff] at ct
  have cs := h2 s hs; simp_rw [lint_sq_eq, tendsto_sq_iff] at cs
  have ct' := g2 t ht; simp_rw [lint_sq_eq, tendsto_sq_iff] at ct'
  have cs' := g2 s hs; simp_rw [lint_sq_eq, tendsto_sq_iff] at cs'
  have hI : ∀ n u, MemLp ((Hs n).integral (fun s ω => B s ω j) u) 2 P := fun n u =>
    simple_integral_memLp hB _ j u
  have hI' : ∀ n u, MemLp ((Gs n).integral (fun s ω => B s ω j') u) 2 P := fun n u =>
    simple_integral_memLp hB _ j' u
  have cf := sub_conv (fun n => (hI n t).1) (fun n => (hI n s).1) hJt.1 hJs.1 ct cs
  have cg := sub_conv (fun n => (hI' n t).1) (fun n => (hI' n s).1) hJt'.1 hJs'.1 ct' cs'
  have hfs : ∀ n, MemLp (fun ω => (Hs n).integral (fun s ω => B s ω j) t ω -
      (Hs n).integral (fun s ω => B s ω j) s ω) 2 P := fun n => (hI n t).sub (hI n s)
  have hgs : ∀ n, MemLp (fun ω => (Gs n).integral (fun s ω => B s ω j') t ω -
      (Gs n).integral (fun s ω => B s ω j') s ω) 2 P := fun n => (hI' n t).sub (hI' n s)
  have hf : MemLp (fun ω => J t ω - J s ω) 2 P := hJt.sub hJs
  have hg : MemLp (fun ω => J' t ω - J' s ω) 2 P := hJt'.sub hJs'
  have cX := prod_L1 hf hg hfs hgs cf cg
  have hXi : Integrable (fun ω => (J t ω - J s ω) * (J' t ω - J' s ω)) P :=
    hf.integrable_mul hg
  have hXsi : ∀ n, Integrable (fun ω => ((Hs n).integral (fun s ω => B s ω j) t ω -
      (Hs n).integral (fun s ω => B s ω j) s ω) * ((Gs n).integral (fun s ω => B s ω j') t ω -
      (Gs n).integral (fun s ω => B s ω j') s ω)) P := fun n =>
    (hfs n).integrable_mul (hgs n)
  by_cases hjj : j = j'
  · simp only [if_pos hjj]
    have hHT := L2F_memLp hL (le_refl T)
    have hHT' := L2F_memLp hL' (le_refl T)
    have hFi : Integrable (fun q : ℝ × Ω => H q.1.toNNReal q.2 * H' q.1.toNNReal q.2) (pm P T) :=
      hHT.integrable_mul hHT'
    have hFni : ∀ n, Integrable (fun q : ℝ × Ω => (Hs n).eval q.1.toNNReal q.2 *
        (Gs n).eval q.1.toNNReal q.2) (pm P T) := fun n =>
      (eval_memLp (Hs n) T).integrable_mul (eval_memLp (Gs n) T)
    have hE1 : ∀ n, MemLp (fun q : ℝ × Ω => (Hs n).eval q.1.toNNReal q.2) 2 (pm P T) :=
      fun n => eval_memLp (Hs n) T
    have hE2 : ∀ n, MemLp (fun q : ℝ × Ω => (Gs n).eval q.1.toNNReal q.2) 2 (pm P T) :=
      fun n => eval_memLp (Gs n) T
    have e1 := (eval_conv_iff hL.1 Hs).1 h1
    have e2 := (eval_conv_iff hL'.1 Gs).1 g1
    have cY := prod_L1 hHT hHT' hE1 hE2 e1 e2
    have cY' : Tendsto (fun n => eLpNorm (fun ω => (∫ r in Set.Ioc (s : ℝ) t,
        (Hs n).eval r.toNNReal ω * (Gs n).eval r.toNNReal ω) -
        ∫ r in Set.Ioc (s : ℝ) t, H r.toNNReal ω * H' r.toNNReal ω) 1 P) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds cY (fun _ => zero_le)
        (fun n => ioc_bound (hFni n) hFi ht)
    refine condExp_lim (m := brownianFiltration hB s)
      (X := fun ω => (J t ω - J s ω) * (J' t ω - J' s ω))
      (Y := fun ω => ∫ r in Set.Ioc (s : ℝ) t, H r.toNNReal ω * H' r.toNNReal ω)
      (Xs := fun n ω => ((Hs n).integral (fun s ω => B s ω j) t ω -
        (Hs n).integral (fun s ω => B s ω j) s ω) * ((Gs n).integral (fun s ω => B s ω j') t ω -
        (Gs n).integral (fun s ω => B s ω j') s ω))
      (Ys := fun n ω => ∫ r in Set.Ioc (s : ℝ) t,
        (Hs n).eval r.toNNReal ω * (Gs n).eval r.toNNReal ω)
      hXi (ioc_integrable hFi ht) hXsi (fun n => ioc_integrable (hFni n) ht) cX cY' (fun n => ?_)
    have := simple_condExp_cov hB (Hs n) (Gs n) j j' hst ht
    simp only [if_pos hjj] at this
    exact this
  · simp only [if_neg hjj]
    refine condExp_lim (m := brownianFiltration hB s)
      (X := fun ω => (J t ω - J s ω) * (J' t ω - J' s ω))
      (Y := fun _ => (0 : ℝ))
      (Xs := fun n ω => ((Hs n).integral (fun s ω => B s ω j) t ω -
        (Hs n).integral (fun s ω => B s ω j) s ω) * ((Gs n).integral (fun s ω => B s ω j') t ω -
        (Gs n).integral (fun s ω => B s ω j') s ω))
      (Ys := fun _ _ => (0 : ℝ)) hXi
      (integrable_zero _ _ P) hXsi (fun n => integrable_zero _ _ P) cX
      (Tendsto.congr (fun n => by simp) tendsto_const_nhds) (fun n => ?_)
    have := simple_condExp_cov hB (Hs n) (Gs n) j j' hst ht
    simp only [if_neg hjj] at this
    exact this

theorem ito_moment_aux (hB : IsStdBrownian P B) {j : Fin d}
    (hJ : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H J)
    (k : ℕ) (hk : 1 ≤ k) (hH : LmF (brownianFiltration hB) P T (2 * k) H) {t : ℝ≥0}
    (ht : t ≤ T) :
    eLpNorm (J t) ((2 * k : ℕ) : ℝ≥0∞) P ≤
      ENNReal.ofReal (momC k) ^ (1 / 2 : ℝ) *
        eLpNorm (nF P ((2 * k : ℕ) : ℝ≥0∞) H) ((2 : ℕ) : ℝ≥0∞)
          (volume.restrict (Set.Icc (0 : ℝ) t)) ∧
    eLpNorm (nF P ((2 * k : ℕ) : ℝ≥0∞) H) ((2 : ℕ) : ℝ≥0∞)
      (volume.restrict (Set.Icc (0 : ℝ) t)) < ⊤ := by
  have h2k : 2 * k ≠ 0 := by omega
  have hL2 : L2F (brownianFiltration hB) P T H := hJ.1
  have hHp := hH.1
  obtain ⟨Hs, hHs⟩ := simple_dense H hL2
  have hq2 := (hHs 2 one_le_two hL2).2
  obtain ⟨hξ, hqp⟩ := hHs (2 * k) (by omega) hH
  have hCt := M_const_ne_top hk t
  have hDp : ∀ m, IsStronglyProgressive (brownianFiltration hB)
      (fun s ω => (Hs m).eval s ω - H s ω) := fun m => prog_sub (simple_eval_progressive _) hHp
  have hMD : Tendsto (fun m => eLpNorm (nF P ((2 * k : ℕ) : ℝ≥0∞)
      (fun s ω => (Hs m).eval s ω - H s ω)) ((2 : ℕ) : ℝ≥0∞)
      (volume.restrict (Set.Icc (0 : ℝ) t))) atTop (𝓝 0) := by
    have hpD : Tendsto (fun m => eLpNorm (nF P ((2 * k : ℕ) : ℝ≥0∞)
        (fun s ω => (Hs m).eval s ω - H s ω)) ((2 * k : ℕ) : ℝ≥0∞)
        (volume.restrict (Set.Icc (0 : ℝ) t))) atTop (𝓝 0) := by
      rw [← tendsto_pow_iff _ h2k]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hqp (fun _ => zero_le)
        (fun m => ?_)
      rw [nF_pow_eq (hDp m) (2 * k) h2k t]
      exact nested_mono ht _
    have := ENNReal.Tendsto.mul_const hpD (Or.inr hCt)
    rw [zero_mul] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => zero_le)
      (fun m => M_le (hDp m) hk t)
  have hMH : eLpNorm (nF P ((2 * k : ℕ) : ℝ≥0∞) H) ((2 : ℕ) : ℝ≥0∞)
      (volume.restrict (Set.Icc (0 : ℝ) t)) < ⊤ := by
    refine (M_le hHp hk t).trans_lt (ENNReal.mul_lt_top ?_ hCt.lt_top)
    apply lt_top_of_pow h2k
    rw [nF_pow_eq hHp (2 * k) h2k t]
    exact (nested_mono ht _).trans_lt hH.2
  have hMe : ∀ m, eLpNorm (nF P ((2 * k : ℕ) : ℝ≥0∞) (Hs m).eval) ((2 : ℕ) : ℝ≥0∞)
      (volume.restrict (Set.Icc (0 : ℝ) t)) ≤
      eLpNorm (nF P ((2 * k : ℕ) : ℝ≥0∞) H) ((2 : ℕ) : ℝ≥0∞)
        (volume.restrict (Set.Icc (0 : ℝ) t)) +
      eLpNorm (nF P ((2 * k : ℕ) : ℝ≥0∞) (fun s ω => (Hs m).eval s ω - H s ω))
        ((2 : ℕ) : ℝ≥0∞) (volume.restrict (Set.Icc (0 : ℝ) t)) := by
    intro m
    have := M_triangle (P := P) hHp (hDp m) hk t
    have e : (fun s ω => H s ω + ((Hs m).eval s ω - H s ω)) = (Hs m).eval := by
      funext s ω; ring
    rw [e] at this
    exact this
  have hsimple : ∀ m, eLpNorm (nF P ((2 * k : ℕ) : ℝ≥0∞) (Hs m).eval) ((2 : ℕ) : ℝ≥0∞)
      (volume.restrict (Set.Icc (0 : ℝ) t)) < ⊤ →
      eLpNorm ((Hs m).integral (fun s ω => B s ω j) t) ((2 * k : ℕ) : ℝ≥0∞) P ^ 2 ≤
        ENNReal.ofReal (momC k) * eLpNorm (nF P ((2 * k : ℕ) : ℝ≥0∞) (Hs m).eval)
          ((2 : ℕ) : ℝ≥0∞) (volume.restrict (Set.Icc (0 : ℝ) t)) ^ 2 := by
    intro m hfin
    have hsm := simple_moment hB (Hs m) j k hk (hξ m) ht
    have hIm := simple_integral_memLp_pow hB (Hs m) j (2 * k) h2k (hξ m) t
    rw [moment_real_eq hIm.1 hk, int_nF_eq (simple_eval_progressive (Hs m)) hk t hfin] at hsm
    have hfin2 : ENNReal.ofReal (momC k) * eLpNorm (nF P ((2 * k : ℕ) : ℝ≥0∞) (Hs m).eval)
        ((2 : ℕ) : ℝ≥0∞) (volume.restrict (Set.Icc (0 : ℝ) t)) ^ 2 ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_lt_top hfin).ne
    rw [← ENNReal.toReal_le_toReal (ENNReal.pow_lt_top hIm.2).ne hfin2, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by unfold momC; positivity)]
    exact hsm
  have hconv2 := (eval_conv_iff hHp Hs).1 hq2
  have cI := approx_conv hB hJ Hs hconv2 ht
  have hJm : AEStronglyMeasurable (J t) P :=
    ((hJ.2.1 t).mono ((brownianFiltration hB).le t)).aestronglyMeasurable
  have hIm2 : ∀ m, AEStronglyMeasurable ((Hs m).integral (fun s ω => B s ω j) t) P := fun m =>
    (simple_integral_measurable (bm_coord_meas hB j) (Hs m) t).aestronglyMeasurable
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hIm2 hJm cI).exists_seq_tendsto_ae
  have hc : ENNReal.ofReal (momC k) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hβ : Tendsto (fun m => ENNReal.ofReal (momC k) ^ (1 / 2 : ℝ) *
      (eLpNorm (nF P ((2 * k : ℕ) : ℝ≥0∞) H) ((2 : ℕ) : ℝ≥0∞)
        (volume.restrict (Set.Icc (0 : ℝ) t)) +
      eLpNorm (nF P ((2 * k : ℕ) : ℝ≥0∞) (fun s ω => (Hs m).eval s ω - H s ω))
        ((2 : ℕ) : ℝ≥0∞) (volume.restrict (Set.Icc (0 : ℝ) t)))) atTop
      (𝓝 (ENNReal.ofReal (momC k) ^ (1 / 2 : ℝ) *
        eLpNorm (nF P ((2 * k : ℕ) : ℝ≥0∞) H) ((2 : ℕ) : ℝ≥0∞)
          (volume.restrict (Set.Icc (0 : ℝ) t)))) := by
    have h0 := (tendsto_const_nhds (x := eLpNorm (nF P ((2 * k : ℕ) : ℝ≥0∞) H)
      ((2 : ℕ) : ℝ≥0∞) (volume.restrict (Set.Icc (0 : ℝ) t))) (f := atTop)).add hMD
    have := ENNReal.Tendsto.const_mul h0 (Or.inr hc)
    simpa using this
  have hbd : ∀ᶠ m in atTop, eLpNorm ((Hs m).integral (fun s ω => B s ω j) t)
      ((2 * k : ℕ) : ℝ≥0∞) P ≤ ENNReal.ofReal (momC k) ^ (1 / 2 : ℝ) *
      (eLpNorm (nF P ((2 * k : ℕ) : ℝ≥0∞) H) ((2 : ℕ) : ℝ≥0∞)
        (volume.restrict (Set.Icc (0 : ℝ) t)) +
      eLpNorm (nF P ((2 * k : ℕ) : ℝ≥0∞) (fun s ω => (Hs m).eval s ω - H s ω))
        ((2 : ℕ) : ℝ≥0∞) (volume.restrict (Set.Icc (0 : ℝ) t))) := by
    filter_upwards [hMD.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with m hm
    have hfin := (hMe m).trans_lt (ENNReal.add_lt_top.2 ⟨hMH, hm⟩)
    exact (le_of_sq_le_mul (hsimple m hfin)).trans (by gcongr; exact hMe m)
  refine ⟨?_, hMH⟩
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun i => hIm2 (ns i)) (J t) hae).trans ?_
  have hβ' := hβ.comp hns.tendsto_atTop
  rw [← hβ'.liminf_eq]
  exact liminf_le_liminf (hns.tendsto_atTop.eventually hbd)

theorem ito_moment (hB : IsStdBrownian P B) {j : Fin d}
    (hJ : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H J)
    (k : ℕ) (hk : 1 ≤ k) (hH : LmF (brownianFiltration hB) P T (2 * k) H) {t : ℝ≥0}
    (ht : t ≤ T) :
    (∫ ω, |J t ω| ^ (2 * k) ∂P) ^ (1 / (k : ℝ)) ≤
      momC k * ∫ s in Set.Icc (0 : ℝ) t, (∫ ω, |H s.toNNReal ω| ^ (2 * k) ∂P) ^ (1 / (k : ℝ)) := by
  obtain ⟨hfin, hMH⟩ := ito_moment_aux hB hJ k hk hH ht
  have hJm : AEStronglyMeasurable (J t) P :=
    ((hJ.2.1 t).mono ((brownianFiltration hB).le t)).aestronglyMeasurable
  rw [moment_real_eq hJm hk, int_nF_eq hH.1 hk t hMH]
  have hsq : eLpNorm (J t) ((2 * k : ℕ) : ℝ≥0∞) P ^ 2 ≤ ENNReal.ofReal (momC k) *
      eLpNorm (nF P ((2 * k : ℕ) : ℝ≥0∞) H) ((2 : ℕ) : ℝ≥0∞)
        (volume.restrict (Set.Icc (0 : ℝ) t)) ^ 2 := by
    calc _ ≤ (ENNReal.ofReal (momC k) ^ (1 / 2 : ℝ) *
          eLpNorm (nF P ((2 * k : ℕ) : ℝ≥0∞) H) ((2 : ℕ) : ℝ≥0∞)
            (volume.restrict (Set.Icc (0 : ℝ) t))) ^ 2 := pow_le_pow_left₀ (by positivity) hfin 2
      _ = _ := by rw [mul_pow, rpow_half_pow_two]
  have hfin2 : ENNReal.ofReal (momC k) * eLpNorm (nF P ((2 * k : ℕ) : ℝ≥0∞) H)
      ((2 : ℕ) : ℝ≥0∞) (volume.restrict (Set.Icc (0 : ℝ) t)) ^ 2 ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_lt_top hMH).ne
  calc (eLpNorm (J t) ((2 * k : ℕ) : ℝ≥0∞) P ^ 2).toReal
      ≤ (ENNReal.ofReal (momC k) * eLpNorm (nF P ((2 * k : ℕ) : ℝ≥0∞) H) ((2 : ℕ) : ℝ≥0∞)
          (volume.restrict (Set.Icc (0 : ℝ) t)) ^ 2).toReal := ENNReal.toReal_mono hfin2 hsq
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by unfold momC; positivity)]

theorem ito_moment_memLp (hB : IsStdBrownian P B) {j : Fin d}
    (hJ : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H J)
    (k : ℕ) (hk : 1 ≤ k) (hH : LmF (brownianFiltration hB) P T (2 * k) H) {t : ℝ≥0}
    (ht : t ≤ T) : MemLp (J t) ((2 * k : ℕ) : ℝ≥0∞) P := by
  obtain ⟨hfin, hMH⟩ := ito_moment_aux hB hJ k hk hH ht
  refine ⟨((hJ.2.1 t).mono ((brownianFiltration hB).le t)).aestronglyMeasurable,
    hfin.trans_lt (ENNReal.mul_lt_top ?_ hMH)⟩
  exact (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top).lt_top

end Peng1990.SMP
end

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0} {H H' J J' : ℝ≥0 → Ω → ℝ}
  (hB : Peng1990.SMP.IsStdBrownian P B) {j j' : Fin d}
  (hJ : Peng1990.SMP.IsItoIntegral (Peng1990.SMP.brownianFiltration hB) P T (fun (s : ℝ≥0) (ω : Ω) => B s ω j) H J)
  (hJ' : Peng1990.SMP.IsItoIntegral (Peng1990.SMP.brownianFiltration hB) P T (fun (s : ℝ≥0) (ω : Ω) => B s ω j') H' J')
  {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) :
    P[fun ω => (J t ω - J s ω) * (J' t ω - J' s ω) | brownianFiltration hB s] =ᵐ[P]
      P[fun ω => if j = j' then
          ∫ r in Set.Ioc (s : ℝ) t, H r.toNNReal ω * H' r.toNNReal ω else 0
        | brownianFiltration hB s] := by
  apply Peng1990.SMP.ito_condExp_cov <;> assumption

