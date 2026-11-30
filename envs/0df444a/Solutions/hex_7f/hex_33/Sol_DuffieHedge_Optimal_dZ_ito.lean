-- Prove2me | solution 1 for DuffieHedge.Optimal.dZ_ito
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:00:02.751521+00:00
-- url     : https://prove2.me/submissions/cf1273e6-97f1-420c-bca3-f7eb3621850f

import Mathlib
import Definitions.hex_f3.hex_4b.Def_DuffieHedge_Optimal_Basic
import Theorems.hex_ba.hex_75.Thm_Peng1990_SMP_sde_exists
import Theorems.hex_7f.hex_f5.Thm_Peng1990_SMP_sde_unique_ae
import Theorems.hex_71.hex_b6.Thm_Peng1990_SMP_sde_coeff_allLmF
import Theorems.hex_99.hex_2c.Thm_Peng1990_SMP_semimart_of_itoProcess
import Theorems.hex_5a.hex_a9.Thm_Peng1990_SMP_semimart_mul
import Theorems.hex_94.hex_be.Thm_Peng1990_SMP_ito_unique_ae
import Theorems.hex_78.hex_42.Thm_Peng1990_SMP_ito_zero
import Theorems.hex_b7.hex_3b.Thm_Peng1990_SMP_ito_congr_integrand

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace DuffieHedge.Optimal.FP

open Peng1990.SMP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem memLp_nat_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (m : ℕ) (hm : 1 ≤ m) (h : ∫⁻ a, ‖f a‖ₑ ^ m ∂μ < ⊤) :
    MemLp f m μ := by
  refine ⟨hf, ?_⟩
  have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hm0 (by simp)]
  simpa [ENNReal.rpow_natCast] using h

theorem prog_sm {E : Type*} [TopologicalSpace E] {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → E}
    (hX : IsStronglyProgressive 𝓕 X) (T : ℝ≥0) :
    ∃ g : ℝ × Ω → E, StronglyMeasurable g ∧ ∀ r ω, r ≤ (T : ℝ) → g (r, ω) = X r.toNNReal ω := by
  refine ⟨fun q => X (min q.1.toNNReal T) q.2, ?_, ?_⟩
  · have h := hX T
    let φ : ℝ × Ω → Set.Iic T × Ω :=
      fun q => (⟨min q.1.toNNReal T, Set.mem_Iic.2 (min_le_right _ _)⟩, q.2)
    have hφ : @Measurable _ _ _ (Subtype.instMeasurableSpace.prod (𝓕 T)) φ := by
      apply Measurable.prodMk
      · exact ((measurable_real_toNNReal.comp measurable_fst).min measurable_const).subtype_mk
      · exact measurable_snd.mono le_rfl (𝓕.le T)
    exact h.comp_measurable hφ
  · intro r ω hr
    simp only
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr)]

theorem ae_fst_mem {ν : Measure Ω} [SFinite ν] (t : ℝ) :
    ∀ᵐ q ∂((volume.restrict (Set.Icc (0 : ℝ) t)).prod ν), q.1 ∈ Set.Icc (0 : ℝ) t := by
  have : (volume.restrict (Set.Icc (0 : ℝ) t)).prod ν =
      ((volume : Measure ℝ).prod ν).restrict (Set.Icc 0 t ×ˢ Set.univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [this]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with q hq using hq.1

theorem prog_aesm {E : Type*} [TopologicalSpace E] {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → E}
    (hX : IsStronglyProgressive 𝓕 X) (ν : Measure Ω) [SFinite ν] (t : ℝ≥0) :
    AEStronglyMeasurable (fun q : ℝ × Ω => X q.1.toNNReal q.2)
      ((volume.restrict (Set.Icc (0 : ℝ) t)).prod ν) := by
  obtain ⟨g, hg, hgX⟩ := prog_sm hX t
  refine hg.aestronglyMeasurable.congr ?_
  filter_upwards [ae_fst_mem (ν := ν) (t : ℝ)] with q hq
  exact hgX q.1 q.2 hq.2

theorem lmF_memLp {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {T : ℝ≥0}
    {m : ℕ} (hm : 1 ≤ m) {φ : ℝ≥0 → Ω → ℝ} (h : LmF 𝓕 P T m φ) {t : ℝ≥0} (ht : t ≤ T) :
    MemLp (fun q : ℝ × Ω => φ q.1.toNNReal q.2) m
      ((volume.restrict (Set.Icc (0 : ℝ) t)).prod P) := by
  refine memLp_nat_of_lintegral (prog_aesm h.1 P t) m hm ?_
  have hae := (prog_aesm h.1 P t).enorm.pow_const m
  rw [lintegral_prod_symm _ hae]
  refine lt_of_le_of_lt ?_ h.2
  refine lintegral_mono fun ω => ?_
  exact lintegral_mono_set (Set.Icc_subset_Icc le_rfl (by exact_mod_cast ht))

theorem L2F_ae_integrableOn {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {T : ℝ≥0} {a : ℝ≥0 → Ω → ℝ} (ha : L2F 𝓕 P T a) {t : ℝ} (ht : t ≤ T) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ => a s.toNNReal ω) (Set.Icc 0 t) := by
  have hi := (lmF_memLp (m := 2) (by norm_num) ha le_rfl).integrable (by norm_num)
  filter_upwards [hi.prod_left_ae] with ω hω
  exact IntegrableOn.mono_set (t := Set.Icc 0 (T : ℝ)) hω (Set.Icc_subset_Icc le_rfl ht)

theorem prog_apply {ι : Type*} [Fintype ι] {𝓕 : Filtration ℝ≥0 mΩ} {z : ℝ≥0 → Ω → ι → ℝ}
    (hz : IsStronglyProgressive 𝓕 z) (i : ι) : IsStronglyProgressive 𝓕 (fun s ω => z s ω i) :=
  fun t => (continuous_apply i).comp_stronglyMeasurable (hz t)

theorem prog_unit {𝓕 : Filtration ℝ≥0 mΩ} {z : ℝ≥0 → Ω → ℝ}
    (hz : IsStronglyProgressive 𝓕 z) : IsStronglyProgressive 𝓕 (fun s ω (_ : Unit) => z s ω) :=
  fun t => (continuous_pi fun _ => continuous_id).comp_stronglyMeasurable (hz t)

theorem prog_det {𝓕 : Filtration ℝ≥0 mΩ} {f : ℝ≥0 → ℝ} (hf : Measurable f) :
    IsStronglyProgressive 𝓕 (fun s (_ : Ω) => f s) := fun i =>
  (hf.comp (measurable_subtype_coe.comp measurable_fst)).stronglyMeasurable

theorem unorm (g : Unit → ℝ) : ‖g‖ = |g ()| := by
  have : g = fun _ => g () := funext fun u => by cases u; rfl
  rw [this, pi_norm_const, Real.norm_eq_abs]

theorem uenorm (g : Unit → ℝ) : ‖g‖ₑ = ‖g ()‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, unorm, Real.norm_eq_abs]

theorem lmF_apply {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {z : ℝ≥0 → Ω → Unit → ℝ}
    {m : ℕ} (hz : LmF 𝓕 P T m z) : LmF 𝓕 P T m (fun s ω => z s ω ()) := by
  refine ⟨prog_apply hz.1 (), lt_of_le_of_lt (le_of_eq ?_) hz.2⟩
  refine lintegral_congr fun ω => lintegral_congr fun s => ?_
  rw [uenorm]

/-- linear coefficient `z ↦ α(s) z` (deterministic). -/
noncomputable def linC (α : ℝ≥0 → ℝ) : ℝ≥0 → Ω → (Unit → ℝ) → (Unit → ℝ) :=
  fun s _ z _ => α s * z ()

theorem lin_lip {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0}
    {α : ℝ≥0 → ℝ} (hα : Measurable α) {C : ℝ} (hC : ∀ s, |α s| ≤ C) :
    LipCoeff 𝓕 P T (linC (Ω := Ω) α) C where
  prog z := by
    have : (fun s (ω : Ω) => linC (Ω := Ω) α s ω z) = fun s ω (_ : Unit) => α s * z () := rfl
    rw [this]
    exact prog_unit (prog_det (hα.mul measurable_const))
  lip s ω z z' := by
    rw [unorm, unorm]
    simp only [linC, Pi.sub_apply]
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right (hC s) (abs_nonneg _)
  zero := by
    intro m
    have : (fun s (ω : Ω) => linC (Ω := Ω) α s ω 0) = fun _ _ => (0 : Unit → ℝ) := by
      funext s ω u; simp [linC]
    rw [this]
    refine ⟨isStronglyProgressive_const _ _, ?_⟩
    simp only [enorm_zero, lintegral_const]
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ?_ ?_) (measure_lt_top _ _)
    · rcases Nat.eq_zero_or_pos m with h | h
      · simp [h]
      · simp [zero_pow h.ne']
    · simp [Real.volume_Icc]

theorem ae_mem_prod {ν : Measure Ω} [SFinite ν] (T : ℝ) :
    ∀ᵐ q ∂((volume : Measure ℝ).restrict (Set.Icc 0 T)).prod ν, q.1 ∈ Set.Icc (0 : ℝ) T :=
  ae_fst_mem T

theorem toNNReal_le_of_mem {s : ℝ} {t : ℝ≥0} (hs : s ∈ Set.Icc (0 : ℝ) t) : s.toNNReal ≤ t :=
  Real.toNNReal_le_iff_le_coe.2 hs.2

/-- Changing drift and diffusion outside `[0,T]`. -/
theorem itoProcess_congr {ι : Type*} [Fintype ι] {d : ℕ} {𝓕 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [SFinite P] {T : ℝ≥0} {B : ℝ≥0 → Ω → Fin d → ℝ} {ξ : ι → ℝ}
    {a a' : ℝ≥0 → Ω → ι → ℝ} {γ γ' : Fin d → ℝ≥0 → Ω → ι → ℝ} {x : ℝ≥0 → Ω → ι → ℝ}
    (h : IsItoProcess 𝓕 P T B ξ a γ x)
    (ha : ∀ s ≤ T, ∀ ω, a' s ω = a s ω)
    (hγ : ∀ j, ∀ s ≤ T, ∀ ω, γ' j s ω = γ j s ω)
    (hγp : ∀ j i, IsStronglyProgressive 𝓕 (fun s ω => γ' j s ω i)) :
    IsItoProcess 𝓕 P T B ξ a' γ' x := by
  obtain ⟨hx, hsup, J, hJ, hrep⟩ := h
  refine ⟨hx, hsup, J, fun i j => ?_, fun t ht => ?_⟩
  · have hL : L2F 𝓕 P T (fun s ω => γ' j s ω i) := by
      refine ⟨hγp j i, lt_of_le_of_lt (le_of_eq ?_) (hJ i j).1.2⟩
      refine lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      simp only [hγ j _ (toNNReal_le_of_mem hs) ω]
    refine ito_congr_integrand (hJ i j) hL ?_
    filter_upwards [ae_mem_prod (ν := P) (T : ℝ)] with q hq
    simp only [hγ j _ (toNNReal_le_of_mem hq) q.2]
  · filter_upwards [hrep t ht] with ω ⟨hint, heq⟩
    have hEq : Set.EqOn (fun s : ℝ => a' s.toNNReal ω) (fun s : ℝ => a s.toNNReal ω)
        (Set.Icc 0 (t : ℝ)) := fun s hs => ha _ ((toNNReal_le_of_mem hs).trans ht) ω
    refine ⟨hint.congr_fun hEq.symm measurableSet_Icc, fun i => ?_⟩
    rw [heq i, setIntegral_congr_fun measurableSet_Icc hEq]

/-- A scalar semimartingale with constant initial value is an Itô process (`ι = Unit`). -/
theorem itoProcess_of_semimart {d : ℕ} {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] {T : ℝ≥0} {B : ℝ≥0 → Ω → Fin d → ℝ} {X : ℝ≥0 → Ω → ℝ} {c : ℝ}
    {a : ℝ≥0 → Ω → ℝ} {γ : Fin d → ℝ≥0 → Ω → ℝ}
    (h : IsSemimart 𝓕 P T B X (fun _ => c) a γ) (hsup : MomBdd P T 2 X) :
    IsItoProcess 𝓕 P T B (fun _ : Unit => c) (fun s ω _ => a s ω) (fun j s ω _ => γ j s ω)
      (fun t ω _ => X t ω) := by
  obtain ⟨hX, -, ha, -, J, hJ, hrep⟩ := h
  refine ⟨prog_unit hX, ?_, fun _ j => J j, fun _ j => hJ j, fun t ht => ?_⟩
  · refine lt_of_le_of_lt (le_of_eq ?_) hsup
    congr 1; funext t; congr 1; funext _; congr 1; funext ω
    rw [uenorm]
  · filter_upwards [hrep t ht, L2F_ae_integrableOn ha (t := (t : ℝ)) (by exact_mod_cast ht)]
      with ω h1 h2
    have hi : IntegrableOn (fun s : ℝ => fun (_ : Unit) => a s.toNNReal ω) (Set.Icc 0 (t : ℝ)) :=
      Integrable.of_eval fun _ => h2
    refine ⟨hi, fun i => ?_⟩
    rw [eval_integral (fun _ => h2)]
    exact h1

section MarketPart

variable (M : Market Ω)

noncomputable def mh (s : ℝ≥0) : ℝ := if s ≤ M.T then M.m s else 0
noncomputable def ch (j : Fin 2) (s : ℝ≥0) : ℝ := if s ≤ M.T then M.v s * M.xiLoad j s else 0
noncomputable def qh (s : ℝ≥0) : ℝ := ∑ j, ch M j s ^ 2
noncomputable def aR (s : ℝ≥0) : ℝ := mh M s / 2 - qh M s / 8
noncomputable def bR (j : Fin 2) (s : ℝ≥0) : ℝ := ch M j s / 2
noncomputable def aV (s : ℝ≥0) : ℝ := -(mh M s / 2) + 3 * qh M s / 8
noncomputable def bV (j : Fin 2) (s : ℝ≥0) : ℝ := -(ch M j s / 2)

variable {M}

theorem xi_meas (hρ : Measurable M.ρ) (j : Fin 2) : Measurable (M.xiLoad j) := by
  unfold Market.xiLoad
  by_cases hj : j = 0
  · simp only [hj, ↓reduceIte]; exact hρ
  · simp only [hj, ↓reduceIte]; exact (measurable_const.sub (hρ.pow_const 2)).sqrt

theorem xi_bd (hρI : ∀ t ≤ M.T, M.ρ t ∈ Set.Icc (-1 : ℝ) 1) (j : Fin 2) {s : ℝ≥0} (hs : s ≤ M.T) :
    |M.xiLoad j s| ≤ 1 := by
  unfold Market.xiLoad
  by_cases hj : j = 0
  · simp only [hj, ↓reduceIte]; exact abs_le.2 (hρI s hs)
  · simp only [hj, ↓reduceIte]
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (1 - M.ρ s ^ 2) ≤ Real.sqrt 1 :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (M.ρ s)])
      _ = 1 := Real.sqrt_one

theorem mh_meas (hm : Measurable M.m) : Measurable (mh M) :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) hm measurable_const

theorem ch_meas (hv : Measurable M.v) (hρ : Measurable M.ρ) (j : Fin 2) : Measurable (ch M j) :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) (hv.mul (xi_meas hρ j))
    measurable_const

theorem qh_meas (hv : Measurable M.v) (hρ : Measurable M.ρ) : Measurable (qh M) :=
  Finset.measurable_sum _ fun j _ => (ch_meas hv hρ j).pow_const 2

theorem mh_bd {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ t ≤ M.T, |M.m t| ≤ K) (s : ℝ≥0) : |mh M s| ≤ K := by
  unfold mh; split_ifs with hs
  · exact hK s hs
  · simpa using hK0

theorem ch_bd {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ t ≤ M.T, |M.v t| ≤ K)
    (hρI : ∀ t ≤ M.T, M.ρ t ∈ Set.Icc (-1 : ℝ) 1) (j : Fin 2) (s : ℝ≥0) : |ch M j s| ≤ K := by
  unfold ch; split_ifs with hs
  · rw [abs_mul]
    calc |M.v s| * |M.xiLoad j s| ≤ K * 1 :=
          mul_le_mul (hK s hs) (xi_bd hρI j hs) (abs_nonneg _) hK0
      _ = K := mul_one K
  · simpa using hK0

theorem qh_bd {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ t ≤ M.T, |M.v t| ≤ K)
    (hρI : ∀ t ≤ M.T, M.ρ t ∈ Set.Icc (-1 : ℝ) 1) (s : ℝ≥0) :
    0 ≤ qh M s ∧ qh M s ≤ 2 * K ^ 2 := by
  unfold qh
  rw [Fin.sum_univ_two]
  have h0 := abs_le.1 (ch_bd hK0 hK hρI 0 s)
  have h1 := abs_le.1 (ch_bd hK0 hK hρI 1 s)
  constructor
  · positivity
  · nlinarith [h0.1, h0.2, h1.1, h1.2]

end MarketPart

theorem prog_sm_min {E : Type*} [TopologicalSpace E] {𝓕 : Filtration ℝ≥0 mΩ}
    {z : ℝ≥0 → Ω → E} (hz : IsStronglyProgressive 𝓕 z) (T : ℝ≥0) :
    StronglyMeasurable (fun q : ℝ × Ω => z (min q.1.toNNReal T) q.2) := by
  have h := hz T
  have hφ : Measurable[_, Subtype.instMeasurableSpace.prod (𝓕 T)]
      (fun q : ℝ × Ω => ((⟨min q.1.toNNReal T, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic T), q.2)) := by
    refine Measurable.prodMk ?_ ?_
    · exact ((measurable_real_toNNReal.comp measurable_fst).min measurable_const).subtype_mk
    · exact measurable_snd.mono le_rfl (𝓕.le T)
  exact h.comp_measurable hφ

theorem min_eq_of_mem {s : ℝ} {t T : ℝ≥0} (ht : t ≤ T) (hs : s ∈ Set.Icc (0 : ℝ) t) :
    min s.toNNReal T = s.toNNReal :=
  min_eq_left ((Real.toNNReal_le_iff_le_coe.2 hs.2).trans ht)

theorem lint_swap {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [SFinite P] {T : ℝ≥0} {z : ℝ≥0 → Ω → E}
    (hz : IsStronglyProgressive 𝓕 z) (m : ℕ) :
    ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ‖z s.toNNReal ω‖ₑ ^ m ∂volume ∂P
      = ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖z s.toNNReal ω‖ₑ ^ m ∂P := by
  have hF : Measurable (fun q : ℝ × Ω => ‖z (min q.1.toNNReal T) q.2‖ₑ ^ m) :=
    (prog_sm_min hz T).enorm.pow_const m
  calc ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ‖z s.toNNReal ω‖ₑ ^ m ∂volume ∂P
      = ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ‖z (min s.toNNReal T) ω‖ₑ ^ m ∂volume ∂P := by
        refine lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
        simp only [min_eq_of_mem le_rfl hs]
    _ = ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖z (min s.toNNReal T) ω‖ₑ ^ m ∂P :=
        lintegral_lintegral_swap ((hF.comp measurable_swap).aemeasurable)
    _ = _ := by
        refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
        simp only [min_eq_of_mem le_rfl hs]

theorem enorm_le_of_abs {x K : ℝ} (h : |x| ≤ K) : ‖x‖ₑ ≤ ‖K‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact h.trans (le_abs_self K))

theorem lmF_det_mul {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {T : ℝ≥0} {m : ℕ}
    {f : ℝ≥0 → ℝ} (hf : Measurable f) {K : ℝ} (hK : ∀ s ≤ T, |f s| ≤ K)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsStronglyProgressive 𝓕 X) (hXm : MomBdd P T m X) :
    LmF 𝓕 P T m (fun s ω => f s * X s ω) := by
  have hp : IsStronglyProgressive 𝓕 (fun s ω => f s * X s ω) := (prog_det hf).mul hX
  refine ⟨hp, ?_⟩
  rw [lint_swap hp m]
  calc ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖f s.toNNReal * X s.toNNReal ω‖ₑ ^ m ∂P
      ≤ ∫⁻ s in Set.Icc (0 : ℝ) T, ‖K‖ₑ ^ m * (⨆ t ≤ T, ∫⁻ ω, ‖X t ω‖ₑ ^ m ∂P) := by
        refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
        calc ∫⁻ ω, ‖f s.toNNReal * X s.toNNReal ω‖ₑ ^ m ∂P
            ≤ ∫⁻ ω, ‖K‖ₑ ^ m * ‖X s.toNNReal ω‖ₑ ^ m ∂P := lintegral_mono fun ω => by
              rw [enorm_mul, mul_pow]
              gcongr
              exact enorm_le_of_abs (hK _ (toNNReal_le_of_mem hs))
          _ = ‖K‖ₑ ^ m * ∫⁻ ω, ‖X s.toNNReal ω‖ₑ ^ m ∂P := lintegral_const_mul' _ _ (by simp)
          _ ≤ _ := by
              gcongr
              exact le_iSup₂ (f := fun t (_ : t ≤ T) => ∫⁻ ω, ‖X t ω‖ₑ ^ m ∂P) s.toNNReal
                (toNNReal_le_of_mem hs)
    _ < ⊤ := by
        rw [setLIntegral_const, Real.volume_Icc]
        exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hXm) ENNReal.ofReal_lt_top

theorem lmF_det {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0}
    {m : ℕ} {f : ℝ≥0 → ℝ} (hf : Measurable f) {K : ℝ} (hK : ∀ s ≤ T, |f s| ≤ K) :
    LmF 𝓕 P T m (fun s (_ : Ω) => f s) := by
  have h1 : MomBdd P T m (fun _ _ => (1 : ℝ)) := by
    refine lt_of_le_of_lt (iSup₂_le fun _ _ => le_of_eq ?_) ENNReal.one_lt_top
    simp
  have h := lmF_det_mul (𝓕 := 𝓕) hf hK (isStronglyProgressive_const _ _) h1
  simpa using h

theorem meas_intervalIntegral_lower {f : ℝ → ℝ} (hf : Measurable f) (b : ℝ) :
    Measurable (fun t : ℝ => ∫ s in t..b, f s) := by
  have e : (fun t : ℝ => ∫ s in t..b, f s) = fun t =>
      (∫ s, (if t < s ∧ s ≤ b then f s else 0)) - ∫ s, (if b < s ∧ s ≤ t then f s else 0) := by
    funext t
    show (∫ s in Set.Ioc t b, f s) - (∫ s in Set.Ioc b t, f s) = _
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    congr 1 <;> (congr 1; funext s; simp only [Set.indicator_apply, Set.mem_Ioc])
  rw [e]
  have h1 : StronglyMeasurable (fun p : ℝ × ℝ => if p.1 < p.2 ∧ p.2 ≤ b then f p.2 else 0) :=
    (Measurable.ite ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)) (hf.comp measurable_snd)
      measurable_const).stronglyMeasurable
  have h2 : StronglyMeasurable (fun p : ℝ × ℝ => if b < p.2 ∧ p.2 ≤ p.1 then f p.2 else 0) :=
    (Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)) (hf.comp measurable_snd)
      measurable_const).stronglyMeasurable
  exact (h1.integral_prod_right' (ν := volume)).measurable.sub
    (h2.integral_prod_right' (ν := volume)).measurable

theorem ftc_exp {g : ℝ → ℝ} (hg : Measurable g) {C t : ℝ} (ht : 0 ≤ t) (hC0 : 0 ≤ C)
    (hC : ∀ s ∈ Set.Icc 0 t, |g s| ≤ C) :
    Real.exp (∫ s in (0:ℝ)..t, g s)
      = 1 + ∫ s in Set.Icc 0 t, g s * Real.exp (∫ r in (0:ℝ)..s, g r) := by
  have huIcc : Set.uIcc (0:ℝ) t = Set.Icc 0 t := Set.uIcc_of_le ht
  have hgi : IntegrableOn g (Set.Icc 0 t) :=
    IntegrableOn.of_bound measure_Icc_lt_top hg.aestronglyMeasurable C (by
      rw [ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall fun s hs => by rw [Real.norm_eq_abs]; exact hC s hs)
  have hgii : IntervalIntegrable g volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).2 hgi
  have hG_lip : LipschitzOnWith C.toNNReal (fun x => ∫ s in (0:ℝ)..x, g s) (Set.uIcc 0 t) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [huIcc] at hx hy
    rw [Real.dist_eq, Real.dist_eq]
    have : (∫ s in (0:ℝ)..x, g s) - (∫ s in (0:ℝ)..y, g s) = ∫ s in y..x, g s := by
      rw [intervalIntegral.integral_interval_sub_left]
      · exact hgii.mono_set (by rw [huIcc]; exact Set.uIcc_subset_Icc ⟨le_rfl, ht⟩ hx)
      · exact hgii.mono_set (by rw [huIcc]; exact Set.uIcc_subset_Icc ⟨le_rfl, ht⟩ hy)
    rw [this, Real.coe_toNNReal _ hC0]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (C := C)
      (f := g) (fun s hs => by
        have hs' : s ∈ Set.Icc (0 : ℝ) t := Set.uIcc_subset_Icc hy hx (Set.uIoc_subset_uIcc hs)
        rw [Real.norm_eq_abs]; exact hC s hs')
    rw [Real.norm_eq_abs] at this
    exact this
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = C * t := ⟨_, rfl⟩
  have hmaps : Set.MapsTo (fun x => ∫ s in (0:ℝ)..x, g s) (Set.uIcc 0 t) (Set.Icc (-R) R) := by
    intro x hx
    have h1 := hG_lip.dist_le_mul x hx 0 (by rw [huIcc]; exact ⟨le_rfl, ht⟩)
    simp only [intervalIntegral.integral_same, Real.dist_eq, sub_zero,
      Real.coe_toNNReal _ hC0] at h1
    rw [huIcc] at hx
    have h2 : C * |x| ≤ R := by
      rw [abs_of_nonneg hx.1, hR]; exact mul_le_mul_of_nonneg_left hx.2 hC0
    exact abs_le.1 (h1.trans h2)
  have hexp_lip : LipschitzOnWith (Real.exp R).toNNReal Real.exp (Set.Icc (-R) R) := by
    apply (convex_Icc (-R) R).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (f' := Real.exp)
    · intro x _; exact (Real.hasDerivAt_exp x).hasDerivWithinAt
    · intro x hx
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x),
        Real.coe_toNNReal _ (Real.exp_pos R).le]
      exact Real.exp_le_exp.2 hx.2
  have hE_ac : AbsolutelyContinuousOnInterval (fun x => Real.exp (∫ s in (0:ℝ)..x, g s)) 0 t :=
    (hexp_lip.comp hG_lip hmaps).absolutelyContinuousOnInterval
  have h1 := hE_ac.integral_deriv_eq_sub
  have hder : ∀ᵐ x, x ∈ Set.uIoc 0 t →
      deriv (fun x => Real.exp (∫ s in (0:ℝ)..x, g s)) x
        = g x * Real.exp (∫ s in (0:ℝ)..x, g s) := by
    filter_upwards [hgii.ae_hasDerivAt_integral] with x hx hxm
    have d2 := hx (Set.uIoc_subset_uIcc hxm) 0 Set.left_mem_uIcc
    rw [d2.exp.deriv]; ring
  rw [intervalIntegral.integral_congr_ae hder] at h1
  simp only [intervalIntegral.integral_same, Real.exp_zero] at h1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
  linarith

theorem phi_rep {g : ℝ → ℝ} (hg : Measurable g) {C T : ℝ} (hT : 0 ≤ T) (hC0 : 0 ≤ C)
    (hC : ∀ s ∈ Set.Icc 0 T, |g s| ≤ C) (k : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    k * Real.exp (-∫ s in t..T, g s) = k * Real.exp (-∫ s in (0:ℝ)..T, g s)
      + ∫ s in Set.Icc 0 t, g s * (k * Real.exp (-∫ r in s..T, g r)) := by
  have hii : ∀ x ∈ Set.Icc 0 T, IntervalIntegrable g volume 0 x := fun x hx =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).2
      (IntegrableOn.of_bound measure_Icc_lt_top hg.aestronglyMeasurable C (by
        rw [ae_restrict_iff' measurableSet_Icc]
        exact Eventually.of_forall fun s hs => by
          rw [Real.norm_eq_abs]; exact hC s ⟨hs.1, hs.2.trans hx.2⟩))
  have hsub : ∀ x ∈ Set.Icc 0 T,
      ∫ s in x..T, g s = (∫ s in (0:ℝ)..T, g s) - ∫ s in (0:ℝ)..x, g s := fun x hx =>
    (intervalIntegral.integral_interval_sub_left (hii T ⟨hT, le_rfl⟩) (hii x hx)).symm
  have hftc := ftc_exp hg ht0 hC0 (fun s hs => hC s ⟨hs.1, hs.2.trans htT⟩)
  have key : ∀ x ∈ Set.Icc 0 T, Real.exp (-∫ s in x..T, g s)
      = Real.exp (-∫ s in (0:ℝ)..T, g s) * Real.exp (∫ s in (0:ℝ)..x, g s) := by
    intro x hx
    rw [hsub x hx, ← Real.exp_add]; congr 1; ring
  have hR : ∫ s in Set.Icc 0 t, g s * (k * Real.exp (-∫ r in s..T, g r))
      = k * Real.exp (-∫ s in (0:ℝ)..T, g s) *
          ∫ s in Set.Icc 0 t, g s * Real.exp (∫ r in (0:ℝ)..s, g r) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    rw [key s ⟨hs.1, hs.2.trans htT⟩]; ring
  rw [key t ⟨ht0, htT⟩, hftc, hR]; ring

section ZPart

variable (M : Market Ω)

noncomputable def phi (k : ℝ) (t : ℝ≥0) : ℝ :=
  k * Real.exp (-∫ s in (t : ℝ)..(M.T : ℝ), M.γ s.toNNReal)

noncomputable def muh (s : ℝ≥0) : ℝ := if s ≤ M.T then M.μ s else 0
noncomputable def sh (j : Fin 2) (s : ℝ≥0) : ℝ :=
  if s ≤ M.T then (if j = 0 then M.σ s else 0) else 0

variable {M}

theorem sig_meas (hσ : Measurable M.σ) (j : Fin 2) :
    Measurable (fun s => if j = 0 then M.σ s else 0) := by
  by_cases hj : j = 0
  · simp only [hj, ↓reduceIte]; exact hσ
  · simp only [hj, ↓reduceIte]; exact measurable_const

theorem S_sde (hM : M.Standing) :
    SolvesSDE M.filt M.P M.T M.BE (fun _ => M.S0) (linC (muh M)) (fun j => linC (sh M j))
      (fun t ω _ => M.S t ω) := by
  obtain ⟨hP, -, -, hσ, -, -, -, -, -, -, -, -, hS, -⟩ := hM
  have := hP
  have hSp : IsStronglyProgressive M.filt (fun s ω => M.S s ω) := prog_apply hS.1 ()
  refine itoProcess_congr hS (fun s hs ω => ?_) (fun j s hs ω => ?_) (fun j i => ?_)
  · funext u; simp only [linC, muh, if_pos hs]
  · funext u; simp only [linC, sh, if_pos hs]; split_ifs <;> simp
  · exact (prog_det (Measurable.ite (measurableSet_le measurable_id measurable_const)
      (sig_meas hσ j) measurable_const)).mul hSp

theorem dZ_main (hM : M.Standing) (k : ℝ) :
    Peng1990.SMP.IsItoProcess M.filt M.P M.T M.BE
      (fun _ : Unit => k * Real.exp (-∫ s in (0 : ℝ)..(M.T : ℝ), M.γ s.toNNReal) * M.S0)
      (fun s ω _ => (M.γ s + M.μ s) * M.Z k s ω)
      (fun j s ω _ => if j = 0 then M.σ s * M.Z k s ω else 0)
      (fun t ω _ => M.Z k t ω) := by
  have hSsde := S_sde hM
  obtain ⟨hP, -, hμ, hσ, hm, hv, hρ, ⟨K, hK⟩, ⟨δ, hδ, hδv⟩, hρI, -, -, hS, -⟩ := hM
  have := hP
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK 0 bot_le).1
  have hSp : IsStronglyProgressive M.filt (fun s ω => M.S s ω) := prog_apply hS.1 ()
  -- coefficient bounds
  have hγm : Measurable M.γ := (((hm.mul hσ).mul hρ).div hv).sub hμ
  obtain ⟨Cγ, hCγ⟩ : ∃ C : ℝ, C = K * K / δ + K := ⟨_, rfl⟩
  have hCγ0 : 0 ≤ Cγ := by rw [hCγ]; positivity
  have hγb : ∀ s ≤ M.T, |M.γ s| ≤ Cγ := by
    intro s hs
    obtain ⟨hμK, hσK, hmK, -, -⟩ := hK s hs
    have hρ1 : |M.ρ s| ≤ 1 := abs_le.2 (hρI s hs)
    have h1 : |M.m s * M.σ s * M.ρ s| ≤ K * K := by
      rw [abs_mul, abs_mul]
      calc |M.m s| * |M.σ s| * |M.ρ s| ≤ K * K * 1 :=
            mul_le_mul (mul_le_mul hmK hσK (abs_nonneg _) hK0) hρ1 (abs_nonneg _)
              (mul_nonneg hK0 hK0)
        _ = K * K := mul_one _
    have h2 : |M.m s * M.σ s * M.ρ s / M.v s| ≤ K * K / δ := by
      rw [abs_div]; exact div_le_div₀ (mul_nonneg hK0 hK0) h1 hδ (hδv s hs)
    unfold Market.γ
    rw [hCγ]
    exact (abs_sub _ _).trans (add_le_add h2 hμK)
  have hgm : Measurable (fun s : ℝ => M.γ s.toNNReal) := hγm.comp measurable_real_toNNReal
  have hgb : ∀ s ∈ Set.Icc (0 : ℝ) M.T, |M.γ s.toNNReal| ≤ Cγ := fun s hs =>
    hγb _ (toNNReal_le_of_mem hs)
  -- φ
  have hphim : Measurable (phi M k) :=
    measurable_const.mul (Real.measurable_exp.comp
      ((meas_intervalIntegral_lower hgm _).comp measurable_subtype_coe).neg)
  obtain ⟨Cφ, hCφ⟩ : ∃ C : ℝ, C = |k| * Real.exp (Cγ * M.T) := ⟨_, rfl⟩
  have hphib : ∀ t ≤ M.T, |phi M k t| ≤ Cφ := by
    intro t ht
    unfold phi
    rw [hCφ, abs_mul, abs_of_pos (Real.exp_pos _)]
    gcongr
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := (t : ℝ)) (b := (M.T : ℝ))
      (C := Cγ) (f := fun s => M.γ s.toNNReal) (fun x hx => by
        rw [Set.uIoc_of_le (by exact_mod_cast ht)] at hx
        rw [Real.norm_eq_abs]
        exact hγb _ (Real.toNNReal_le_iff_le_coe.2 hx.2))
    rw [Real.norm_eq_abs] at hI
    have htT : (t : ℝ) ≤ M.T := by exact_mod_cast ht
    have h0 : (0 : ℝ) ≤ t := t.2
    rw [abs_of_nonneg (sub_nonneg.2 htT)] at hI
    have := neg_abs_le (∫ s in (t : ℝ)..(M.T : ℝ), M.γ s.toNNReal)
    nlinarith [mul_nonneg hCγ0 h0]
  have hCφ0 : 0 ≤ Cφ := by rw [hCφ]; positivity
  have hdrb : ∀ s ≤ M.T, |M.γ s * phi M k s| ≤ Cγ * Cφ := fun s hs => by
    rw [abs_mul]; exact mul_le_mul (hγb s hs) (hphib s hs) (abs_nonneg _) hCγ0
  -- φ is a (deterministic) semimartingale
  have hΦ : IsSemimart M.filt M.P M.T M.BE (fun t _ => phi M k t) (fun _ => phi M k 0)
      (fun s _ => M.γ s * phi M k s) (fun _ _ _ => 0) := by
    refine ⟨prog_det hphim, memLp_const _, lmF_det (hγm.mul hphim) hdrb,
      fun _ => lmF_det (f := fun _ => 0) (K := 0) measurable_const (fun _ _ => by simp),
      fun _ _ _ => 0, fun _ => ito_zero, fun t ht => Eventually.of_forall fun ω => ?_⟩
    simp only [Finset.sum_const_zero, add_zero]
    have htT : (t : ℝ) ≤ M.T := by exact_mod_cast ht
    have h := phi_rep hgm M.T.2 hCγ0 hgb k t.2 htT
    unfold phi
    refine h.trans ?_
    simp only [NNReal.coe_zero]
    refine congrArg (_ + ·) (setIntegral_congr_fun measurableSet_Icc fun s hs => ?_)
    show _ = M.γ s.toNNReal * (k * Real.exp (-∫ r in ((s.toNNReal : ℝ≥0) : ℝ)..(M.T : ℝ), M.γ r.toNNReal))
    rw [Real.coe_toNNReal _ hs.1]
    rfl
  -- S: moments
  have L_mu : LipCoeff M.filt M.P M.T (linC (Ω := Ω) (muh M)) K :=
    lin_lip (Measurable.ite (measurableSet_le measurable_id measurable_const) hμ measurable_const)
      (fun s => by
        split_ifs with hs
        · exact (hK s hs).1
        · simpa using hK0)
  have L_sh : ∀ j, LipCoeff M.filt M.P M.T (linC (Ω := Ω) (sh M j)) K := fun j =>
    lin_lip (Measurable.ite (measurableSet_le measurable_id measurable_const)
      (sig_meas hσ j) measurable_const) (fun s => by
        split_ifs with hs hj
        · exact (hK s hs).2.1
        · simpa using hK0
        · simpa using hK0)
  obtain ⟨St, hSt, hStm⟩ := sde_exists M.hBE (fun _ : Unit => M.S0) L_mu L_sh
  have huniq := sde_unique_ae M.hBE L_mu L_sh hSsde hSt
  have hS2 : MomBdd M.P M.T 2 (fun t ω => M.S t ω) := by
    refine lt_of_le_of_lt (le_of_eq ?_) hS.2.1
    congr 1; funext t; congr 1; funext _; congr 1; funext ω
    rw [uenorm]
  have hS4 : MomBdd M.P M.T 4 (fun t ω => M.S t ω) := by
    refine lt_of_le_of_lt (iSup₂_mono fun t ht => le_of_eq (lintegral_congr_ae ?_)) (hStm 4)
    filter_upwards [huniq t ht] with ω h
    have h' := congrFun h ()
    rw [uenorm (St t ω), ← h']
  have hσb : ∀ j : Fin 2, ∀ s ≤ M.T, |(if j = 0 then M.σ s else 0)| ≤ K := fun j s hs => by
    split_ifs
    · exact (hK s hs).2.1
    · simpa using hK0
  have hSdiff : ∀ m, MomBdd M.P M.T m (fun t ω => M.S t ω) → ∀ j : Fin 2,
      LmF M.filt M.P M.T m (fun s ω => if j = 0 then M.σ s * M.S s ω else 0) := by
    intro m hm j
    have e : (fun s ω => if j = 0 then M.σ s * M.S s ω else 0)
        = fun s ω => (if j = 0 then M.σ s else 0) * M.S s ω := by
      funext s ω; split_ifs <;> simp
    rw [e]; exact lmF_det_mul (sig_meas hσ j) (hσb j) hSp hm
  have hSsm := semimart_of_itoProcess M.hBE hS
    (fun i => lmF_det_mul hμ (fun s hs => (hK s hs).1) hSp hS2) ()
  have hsm := semimart_mul M.hBE hΦ hSsm (memLp_const _) (memLp_const _)
    (lmF_det (hγm.mul hphim) hdrb) (lmF_det_mul hμ (fun s hs => (hK s hs).1) hSp hS4)
    (fun _ => lmF_det (f := fun _ => 0) (K := 0) measurable_const (fun _ _ => by simp))
    (hSdiff 4 hS4)
  have hZ : IsSemimart M.filt M.P M.T M.BE (fun t ω => M.Z k t ω)
      (fun _ => k * Real.exp (-∫ s in (0 : ℝ)..(M.T : ℝ), M.γ s.toNNReal) * M.S0)
      (fun s ω => (M.γ s + M.μ s) * M.Z k s ω)
      (fun j s ω => if j = 0 then M.σ s * M.Z k s ω else 0) := by
    convert hsm using 1
    case e'_4 => rfl
    case e'_8 => rfl
    case e'_9 => funext ω; simp only [phi, NNReal.coe_zero]
    case e'_10 =>
      funext s ω
      simp only [Fin.sum_univ_two, zero_mul, add_zero, Market.Z, phi]
      ring
    case e'_11 =>
      funext j s ω
      split_ifs <;> simp only [Market.Z, phi, mul_zero, zero_mul, add_zero] <;> ring
  have hZ2 : MomBdd M.P M.T 2 (fun t ω => M.Z k t ω) := by
    have hb : (⨆ t ≤ M.T, ∫⁻ ω, ‖M.Z k t ω‖ₑ ^ 2 ∂M.P)
        ≤ ‖Cφ‖ₑ ^ 2 * ⨆ t ≤ M.T, ∫⁻ ω, ‖M.S t ω‖ₑ ^ 2 ∂M.P := by
      refine iSup₂_le fun t ht => ?_
      calc ∫⁻ ω, ‖M.Z k t ω‖ₑ ^ 2 ∂M.P ≤ ∫⁻ ω, ‖Cφ‖ₑ ^ 2 * ‖M.S t ω‖ₑ ^ 2 ∂M.P :=
            lintegral_mono fun ω => by
              show ‖phi M k t * M.S t ω‖ₑ ^ 2 ≤ _
              rw [enorm_mul, mul_pow]; gcongr; exact enorm_le_of_abs (hphib t ht)
        _ = ‖Cφ‖ₑ ^ 2 * ∫⁻ ω, ‖M.S t ω‖ₑ ^ 2 ∂M.P := lintegral_const_mul' _ _ (by simp)
        _ ≤ _ := by
            gcongr
            exact le_iSup₂ (f := fun t (_ : t ≤ M.T) => ∫⁻ ω, ‖M.S t ω‖ₑ ^ 2 ∂M.P) t ht
    exact lt_of_le_of_lt hb (ENNReal.mul_lt_top (by simp) hS2)
  exact itoProcess_of_semimart hZ hZ2

end ZPart
end DuffieHedge.Optimal.FP

open DuffieHedge.Optimal in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Market Ω) (hM : M.Standing) (k : ℝ) :
    Peng1990.SMP.IsItoProcess M.filt M.P M.T M.BE
      (fun _ : Unit => k * Real.exp (-∫ s in (0 : ℝ)..(M.T : ℝ), M.γ s.toNNReal) * M.S0)
      (fun s ω _ => (M.γ s + M.μ s) * M.Z k s ω)
      (fun j s ω _ => if j = 0 then M.σ s * M.Z k s ω else 0)
      (fun t ω _ => M.Z k t ω) :=
  DuffieHedge.Optimal.FP.dZ_main hM k
