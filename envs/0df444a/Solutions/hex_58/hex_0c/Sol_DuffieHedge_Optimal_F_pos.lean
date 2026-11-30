-- Prove2me | solution 1 for DuffieHedge.Optimal.F_pos
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:47:33.673128+00:00
-- url     : https://prove2.me/submissions/148f3c65-04c9-4b54-81c9-e63172caaf48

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

theorem F_sde (M : Market Ω) (hM : M.Standing) :
    SolvesSDE M.filt M.P M.T M.BE (fun _ => M.F0) (linC (mh M)) (fun j => linC (ch M j))
      (fun t ω _ => M.F t ω) := by
  obtain ⟨hP, -, -, -, -, hv, hρ, -, -, -, -, -, -, hF⟩ := hM
  have := hP
  have hFp : IsStronglyProgressive M.filt (fun s ω => M.F s ω) := prog_apply hF.1 ()
  refine itoProcess_congr hF (fun s hs ω => ?_) (fun j s hs ω => ?_) (fun j i => ?_)
  · funext u; simp only [linC, mh, if_pos hs]
  · funext u; simp only [linC, ch, if_pos hs]; ring
  · exact (prog_det (ch_meas hv hρ j)).mul hFp

theorem F_pos_main (M : Market Ω) (hM : M.Standing) : ∀ t ≤ M.T, ∀ᵐ ω ∂M.P, 0 < M.F t ω := by
  have hFsde := F_sde M hM
  obtain ⟨hP, -, -, -, hm, hv, hρ, ⟨K, hK⟩, -, hρI, -, hF0, -, -⟩ := hM
  have := hP
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK 0 bot_le).1
  have hKm : ∀ t ≤ M.T, |M.m t| ≤ K := fun t ht => (hK t ht).2.2.1
  have hKv : ∀ t ≤ M.T, |M.v t| ≤ K := fun t ht => (hK t ht).2.2.2.1
  have hmb := fun s => abs_le.1 (mh_bd hK0 hKm s)
  have hcb := fun j s => abs_le.1 (ch_bd hK0 hKv hρI j s)
  have hqb := qh_bd hK0 hKv hρI
  have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
  -- Lipschitz data
  have L_mh : LipCoeff M.filt M.P M.T (linC (Ω := Ω) (mh M)) (K + K ^ 2) :=
    lin_lip (mh_meas hm) fun s => abs_le.2 ⟨by linarith [(hmb s).1], by linarith [(hmb s).2]⟩
  have L_ch : ∀ j, LipCoeff M.filt M.P M.T (linC (Ω := Ω) (ch M j)) (K + K ^ 2) := fun j =>
    lin_lip (ch_meas hv hρ j) fun s => abs_le.2 ⟨by linarith [(hcb j s).1], by linarith [(hcb j s).2]⟩
  have L_aR : LipCoeff M.filt M.P M.T (linC (Ω := Ω) (aR M)) (K + K ^ 2) :=
    lin_lip (α := aR M) (by unfold aR; exact ((mh_meas hm).div_const 2).sub ((qh_meas hv hρ).div_const 8)) fun s => by
      unfold aR
      exact abs_le.2 ⟨by linarith [(hmb s).1, (hqb s).1, (hqb s).2],
        by linarith [(hmb s).2, (hqb s).1, (hqb s).2]⟩
  have L_bR : ∀ j, LipCoeff M.filt M.P M.T (linC (Ω := Ω) (bR M j)) (K + K ^ 2) := fun j =>
    lin_lip (α := bR M j) (by unfold bR; exact (ch_meas hv hρ j).div_const 2) fun s => by
      unfold bR
      exact abs_le.2 ⟨by linarith [(hcb j s).1], by linarith [(hcb j s).2]⟩
  have L_aV : LipCoeff M.filt M.P M.T (linC (Ω := Ω) (aV M)) (K + K ^ 2) :=
    lin_lip (α := aV M) (by unfold aV; exact ((mh_meas hm).div_const 2).neg.add (((qh_meas hv hρ).const_mul 3).div_const 8))
      fun s => by
      unfold aV
      exact abs_le.2 ⟨by linarith [(hmb s).2, (hqb s).1, (hqb s).2],
        by linarith [(hmb s).1, (hqb s).1, (hqb s).2]⟩
  have L_bV : ∀ j, LipCoeff M.filt M.P M.T (linC (Ω := Ω) (bV M j)) (K + K ^ 2) := fun j =>
    lin_lip (α := bV M j) (by unfold bV; exact ((ch_meas hv hρ j).div_const 2).neg) fun s => by
      unfold bV
      exact abs_le.2 ⟨by linarith [(hcb j s).2], by linarith [(hcb j s).1]⟩
  -- the process R
  obtain ⟨R, hR, hRm⟩ := sde_exists M.hBE (fun _ : Unit => Real.sqrt M.F0) L_aR L_bR
  have hRc := sde_coeff_allLmF M.hBE L_aR L_bR hR
  have hRs := semimart_of_itoProcess M.hBE hR
    (fun i => by cases i; exact lmF_apply (hRc.1 2)) ()
  have hsm := semimart_mul M.hBE hRs hRs (memLp_const _) (memLp_const _)
    (lmF_apply (hRc.1 4)) (lmF_apply (hRc.1 4)) (fun j => lmF_apply (hRc.2 j 4))
    (fun j => lmF_apply (hRc.2 j 4))
  have hR2 : IsSemimart M.filt M.P M.T M.BE (fun t ω => R t ω () * R t ω ()) (fun _ => M.F0)
      (fun s ω => mh M s * (R s ω () * R s ω ()))
      (fun j s ω => ch M j s * (R s ω () * R s ω ())) := by
    convert hsm using 1
    case e'_4 => rfl
    case e'_9 => funext ω; exact (Real.mul_self_sqrt hF0.le).symm
    case e'_10 => funext s ω; simp only [linC, aR, bR, qh, Fin.sum_univ_two]; ring
    case e'_11 => funext j s ω; simp only [linC, bR]; ring
  have hRsup : MomBdd M.P M.T 2 (fun t ω => R t ω () * R t ω ()) := by
    refine lt_of_le_of_lt (le_of_eq ?_) (hRm 4)
    congr 1; funext t; congr 1; funext _; congr 1; funext ω
    rw [uenorm, enorm_mul]; ring
  have hx : SolvesSDE M.filt M.P M.T M.BE (fun _ => M.F0) (linC (mh M)) (fun j => linC (ch M j))
      (fun t ω _ => R t ω () * R t ω ()) := itoProcess_of_semimart hR2 hRsup
  have huniq := sde_unique_ae M.hBE L_mh L_ch hFsde hx
  -- the process V
  obtain ⟨V, hV, hVm⟩ := sde_exists M.hBE (fun _ : Unit => 1 / Real.sqrt M.F0) L_aV L_bV
  have hVc := sde_coeff_allLmF M.hBE L_aV L_bV hV
  have hVs := semimart_of_itoProcess M.hBE hV
    (fun i => by cases i; exact lmF_apply (hVc.1 2)) ()
  have hsm2 := semimart_mul M.hBE hRs hVs (memLp_const _) (memLp_const _)
    (lmF_apply (hRc.1 4)) (lmF_apply (hVc.1 4)) (fun j => lmF_apply (hRc.2 j 4))
    (fun j => lmF_apply (hVc.2 j 4))
  have hsqrt : 0 < Real.sqrt M.F0 := Real.sqrt_pos.2 hF0
  have hRV : IsSemimart M.filt M.P M.T M.BE (fun t ω => R t ω () * V t ω ()) (fun _ => 1)
      (fun _ _ => 0) (fun _ _ _ => 0) := by
    convert hsm2 using 1
    case e'_4 => rfl
    case e'_9 => funext ω; field_simp
    case e'_10 => funext s ω; simp only [linC, aR, bR, aV, bV, qh, Fin.sum_univ_two]; ring
    case e'_11 => funext j s ω; simp only [linC, bR, bV]; ring
  obtain ⟨-, -, -, -, J, hJ, hrep⟩ := hRV
  intro t ht
  have hJ0 : ∀ j, J j t =ᵐ[M.P] 0 := fun j => by
    have := ito_unique_ae M.hBE (hJ j) ito_zero (Filter.Eventually.of_forall fun _ => rfl) t ht
    filter_upwards [this] with ω h
    simpa using h
  filter_upwards [hrep t ht, hJ0 0, hJ0 1, huniq t ht] with ω h1 h2 h3 h4
  simp only [Fin.sum_univ_two, h2, h3, Pi.zero_apply, integral_zero, add_zero] at h1
  have hF : M.F t ω = R t ω () * R t ω () := congrFun h4 ()
  have hR0 : R t ω () ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  rw [hF]
  exact mul_self_pos.2 hR0

end DuffieHedge.Optimal.FP

open DuffieHedge.Optimal in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Market Ω) (hM : M.Standing) :
    ∀ t ≤ M.T, ∀ᵐ ω ∂M.P, 0 < M.F t ω :=
  DuffieHedge.Optimal.FP.F_pos_main M hM
