-- Prove2me | solution 2 for You2015.Expo.sampling_error_moment_bound_corrected
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:45:09.749987+00:00
-- url     : https://prove2.me/submissions/d45664d4-7b6a-4f82-a07d-ba8dae248676

import Mathlib
import Definitions.hex_f8.hex_a6.Def_You2015_Expo_Assumptions
import Definitions.hex_3b.hex_bb.Def_You2015_Asymp_Lib_Base
import Theorems.hex_2e.hex_03.Thm_You2015_Asymp_Lib_sampling_martingale_isometry

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace You2015.Expo.VH
open You2015.Shared You2015.Asymp.Lib

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem vh_measurable_x {n : ℕ} {𝓕 : Filtration ℝ≥0 mΩ}
    {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsStronglyProgressive 𝓕 x) : Measurable (fun z : ℝ≥0 × Ω => x z.1 z.2) := by
  have hk : ∀ k : ℕ, Measurable (fun z : ℝ≥0 × Ω => x (min z.1 k) z.2) := by
    intro k
    have h1 := (hx (k : ℝ≥0)).measurable
    have h2 : Measurable[Subtype.instMeasurableSpace.prod mΩ]
        (fun p : Set.Iic (k : ℝ≥0) × Ω => x p.1 p.2) :=
      h1.mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (𝓕.le _))) le_rfl
    have h3 : Measurable (fun z : ℝ≥0 × Ω =>
        ((⟨min z.1 k, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic (k : ℝ≥0)), z.2)) :=
      ((measurable_fst.min measurable_const).subtype_mk).prodMk measurable_snd
    exact h2.comp h3
  refine measurable_of_tendsto_metrizable hk ?_
  rw [tendsto_pi_nhds]
  intro z
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈z.1⌉₊] with k hk
  have : z.1 ≤ (k : ℝ≥0) := (Nat.le_ceil z.1).trans (by exact_mod_cast hk)
  simp [min_eq_left this]

theorem vh_delta_le' (τ t : ℝ≥0) (hτ : 0 < τ) : delta τ t ≤ t := by
  unfold delta
  have h := Nat.floor_le (a := t / τ) (by positivity)
  calc (⌊t / τ⌋₊ : ℝ≥0) * τ ≤ t / τ * τ := by gcongr
    _ = t := div_mul_cancel₀ t hτ.ne'

theorem vh_sub_delta_le (τ t : ℝ≥0) (hτ : 0 < τ) : (t : ℝ) - delta τ t ≤ τ := by
  unfold delta
  have h := Nat.lt_floor_add_one (t / τ)
  have h' : (t : ℝ) / τ < ⌊t / τ⌋₊ + 1 := by exact_mod_cast h
  have hτ' : (0 : ℝ) < τ := by exact_mod_cast hτ
  rw [div_lt_iff₀ hτ'] at h'
  push_cast
  nlinarith

theorem vh_delta_const (τ t w : ℝ≥0) (hτ : 0 < τ) (h1 : delta τ t ≤ w) (h2 : w ≤ t) :
    delta τ w = delta τ t := by
  unfold delta at *
  congr 2
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · rw [le_div_iff₀ hτ]; exact h1
  · calc w / τ ≤ t / τ := by gcongr
      _ < _ := Nat.lt_floor_add_one _

theorem vh_sq_lintegral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) : (∫⁻ a, f a ∂μ) ^ 2 ≤ μ Set.univ * ∫⁻ a, f a ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2) Real.HolderConjugate.two_two
    hf (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at h
  have h2 : (∫⁻ a, f a ∂μ) ^ (2 : ℝ) ≤
      ((∫⁻ a, f a ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) * (μ Set.univ) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) :=
    ENNReal.rpow_le_rpow h (by norm_num)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    at h2
  norm_num at h2
  rw [mul_comm]
  exact h2

theorem vh_sq3 (a b c : ℝ≥0∞) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  rcases eq_or_ne a ⊤ with ha | ha
  · simp [ha]
  rcases eq_or_ne b ⊤ with hb | hb
  · simp [hb]
  rcases eq_or_ne c ⊤ with hc | hc
  · simp [hc]
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  lift c to ℝ≥0 using hc
  norm_cast
  rw [← NNReal.coe_le_coe]
  push_cast
  nlinarith [sq_nonneg ((a : ℝ) - b), sq_nonneg ((b : ℝ) - c), sq_nonneg ((a : ℝ) - c)]


theorem vh_sq2 (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  rcases eq_or_ne a ⊤ with ha | ha
  · simp [ha]
  rcases eq_or_ne b ⊤ with hb | hb
  · simp [hb]
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  norm_cast
  rw [← NNReal.coe_le_coe]
  push_cast
  nlinarith [sq_nonneg ((a : ℝ) - b)]

theorem vh_ofReal_K (K : ℝ) (y : ℝ≥0∞) (hK : 0 ≤ K) :
    (ENNReal.ofReal K * y) ^ 2 = ENNReal.ofReal (K ^ 2) * y ^ 2 := by
  rw [mul_pow, ENNReal.ofReal_pow hK]

theorem vh_path {n m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N}
    {P : Measure Ω} {S : HybridSetup P m N Γ r₀}
    {f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n)}
    {K₁ K₂ K₃ : ℝ} (h21 : You2015.Asymp.Assumption21 f g K₁ K₂)
    (h22 : You2015.Asymp.Assumption22 u K₃)
    {τ : ℝ≥0} (hτ : 0 < τ) {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ω : Ω} (hω : ω ∈ goodSet S f u τ x) (t : ℝ≥0) :
    ‖x t ω - x (delta τ t) ω‖ₑ ^ 2 ≤
      3 * (ENNReal.ofReal τ * ∫⁻ z in Set.Ioc (delta τ t : ℝ) t,
          ENNReal.ofReal (K₁ ^ 2) * ‖x z.toNNReal ω‖ₑ ^ 2)
      + 3 * (ENNReal.ofReal (τ ^ 2 * K₃ ^ 2) * ‖x (delta τ t) ω‖ₑ ^ 2)
      + 3 * ‖martC S f u τ x₀ x t ω - martC S f u τ x₀ x (delta τ t) ω‖ₑ ^ 2 := by
  have hK1 : 0 ≤ K₁ := h21.1.le
  have hK3 : 0 ≤ K₃ := h22.1.le
  set d := delta τ t with hd
  have hdt : d ≤ t := vh_delta_le' τ t hτ
  have hdt' : (d : ℝ) ≤ t := by exact_mod_cast hdt
  have htd : (t : ℝ) - d ≤ τ := vh_sub_delta_le τ t hτ
  set F : ℝ → EuclideanSpace ℝ (Fin n) := fun s => drift S f u τ x s.toNNReal ω with hF
  have hint : IntegrableOn F (Set.Icc 0 (t : ℝ)) := hω.2 t
  have hsplit : (∫ s in Set.Icc (0 : ℝ) t, F s) =
      (∫ s in Set.Icc (0 : ℝ) d, F s) + ∫ s in Set.Ioc (d : ℝ) t, F s := by
    rw [← setIntegral_union (Set.disjoint_left.2 fun a h1 h2 => by
        simp only [Set.mem_Icc, Set.mem_Ioc] at h1 h2; linarith) measurableSet_Ioc
      (hint.mono_set (Set.Icc_subset_Icc le_rfl hdt')) (hint.mono_set (fun a ha => ⟨by
        have := ha.1; have : (0 : ℝ) ≤ d := d.2; linarith, ha.2⟩))]
    rw [Set.Icc_union_Ioc_eq_Icc (NNReal.coe_nonneg d) hdt']
  have hx1 : x t ω = x₀ + (∫ s in Set.Icc (0 : ℝ) t, F s) + martC S f u τ x₀ x t ω := by
    simp only [hF]; unfold martC; simp only [hω, if_true]; abel
  have hx2 : x d ω = x₀ + (∫ s in Set.Icc (0 : ℝ) d, F s) + martC S f u τ x₀ x d ω := by
    simp only [hF]; unfold martC; simp only [hω, if_true]; abel
  have hdiff : x t ω - x d ω = (∫ s in Set.Ioc (d : ℝ) t, F s)
      + (martC S f u τ x₀ x t ω - martC S f u τ x₀ x d ω) := by
    rw [hx1, hx2, hsplit]; abel
  have hFb : ∀ z ∈ Set.Ioc (d : ℝ) t,
      ‖F z‖ₑ ≤ ENNReal.ofReal K₁ * ‖x z.toNNReal ω‖ₑ + ENNReal.ofReal K₃ * ‖x d ω‖ₑ := by
    intro z hz
    have hz0 : 0 ≤ z := (NNReal.coe_nonneg d).trans hz.1.le
    have hw1 : d ≤ z.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal z hz0]; exact hz.1.le
    have hw2 : z.toNNReal ≤ t := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal z hz0]; exact hz.2
    have hδ : delta τ z.toNNReal = d := vh_delta_const τ t _ hτ hw1 hw2
    have hb : ‖F z‖ ≤ K₁ * ‖x z.toNNReal ω‖ + K₃ * ‖x d ω‖ := by
      simp only [hF, drift]
      rw [hδ]
      refine (norm_add_le _ _).trans (add_le_add (h21.2.2.2 _ _ _).1 ?_)
      have := h22.2.1 (x (delta τ z.toNNReal) ω) 0 (S.r z.toNNReal ω) z.toNNReal
      rw [h22.2.2, sub_zero, sub_zero, hδ] at this
      exact this
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul hK1, ← ENNReal.ofReal_mul hK3,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hb
  set A1 : ℝ≥0∞ := ∫⁻ z in Set.Ioc (d : ℝ) t, ENNReal.ofReal K₁ * ‖x z.toNNReal ω‖ₑ with hA1
  set A2 : ℝ≥0∞ := ENNReal.ofReal ((t : ℝ) - d) * (ENNReal.ofReal K₃ * ‖x d ω‖ₑ) with hA2
  set B : ℝ≥0∞ := ‖martC S f u τ x₀ x t ω - martC S f u τ x₀ x d ω‖ₑ with hB
  have hI : ‖∫ s in Set.Ioc (d : ℝ) t, F s‖ₑ ≤ A1 + A2 := by
    calc ‖∫ s in Set.Ioc (d : ℝ) t, F s‖ₑ ≤ ∫⁻ s in Set.Ioc (d : ℝ) t, ‖F s‖ₑ :=
          enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ s in Set.Ioc (d : ℝ) t,
            (ENNReal.ofReal K₁ * ‖x s.toNNReal ω‖ₑ + ENNReal.ofReal K₃ * ‖x d ω‖ₑ) :=
          setLIntegral_mono' measurableSet_Ioc hFb
      _ = A1 + A2 := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioc, mul_comm]
  have hmain : ‖x t ω - x d ω‖ₑ ≤ A1 + A2 + B := by
    rw [hdiff]
    exact (enorm_add_le _ _).trans (add_le_add hI le_rfl)
  have hcont : Continuous (fun z : ℝ => x z.toNNReal ω) := hω.1.comp continuous_real_toNNReal
  have hae : AEMeasurable (fun z : ℝ => ENNReal.ofReal K₁ * ‖x z.toNNReal ω‖ₑ)
      (volume.restrict (Set.Ioc (d : ℝ) t)) :=
    (measurable_const.mul hcont.measurable.enorm).aemeasurable
  have hcs := vh_sq_lintegral_le (volume.restrict (Set.Ioc (d : ℝ) t)) hae
  rw [Measure.restrict_apply_univ, Real.volume_Ioc] at hcs
  have hA1b : A1 ^ 2 ≤ ENNReal.ofReal τ * ∫⁻ z in Set.Ioc (d : ℝ) t,
      ENNReal.ofReal (K₁ ^ 2) * ‖x z.toNNReal ω‖ₑ ^ 2 := by
    refine hcs.trans ?_
    simp_rw [vh_ofReal_K K₁ _ hK1]
    gcongr
  have hA2b : A2 ^ 2 ≤ ENNReal.ofReal (τ ^ 2 * K₃ ^ 2) * ‖x d ω‖ₑ ^ 2 := by
    rw [hA2, mul_pow, vh_ofReal_K K₃ _ hK3, ← mul_assoc, ← ENNReal.ofReal_pow (by linarith),
      ← ENNReal.ofReal_mul (by positivity)]
    gcongr
  calc ‖x t ω - x d ω‖ₑ ^ 2 ≤ (A1 + A2 + B) ^ 2 := by gcongr
    _ ≤ 3 * (A1 ^ 2 + A2 ^ 2 + B ^ 2) := vh_sq3 _ _ _
    _ ≤ _ := by
        rw [mul_add, mul_add]
        gcongr

theorem vh_goodSet_ae {n m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N}
    {P : Measure Ω} {S : HybridSetup P m N Γ r₀}
    {f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n)}
    {τ : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {J : Fin m → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsSol S f u g τ x₀ x J) : ∀ᵐ ω ∂P, ω ∈ goodSet S f u τ x := by
  have h1 : ∀ᵐ ω ∂P, ∀ k : ℕ, IntegrableOn (fun s : ℝ => drift S f u τ x s.toNNReal ω)
      (Set.Icc 0 (((k : ℝ≥0)) : ℝ)) := by
    rw [ae_all_iff]; intro k; filter_upwards [hx.eq k] with ω h using h.1
  filter_upwards [hx.cont, h1] with ω hc hi
  refine ⟨hc, fun t => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (t : ℝ)
  exact (hi k).mono_set (Set.Icc_subset_Icc le_rfl (by simpa using hk))

theorem vh_smb {n m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : HybridSetup P m N Γ r₀}
    {f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n)}
    {K₁ K₂ K₃ : ℝ} (h21 : You2015.Asymp.Assumption21 f g K₁ K₂)
    (h22 : You2015.Asymp.Assumption22 u K₃)
    {τ : ℝ≥0} (hτ : 0 < τ) (hτK₃ : (τ : ℝ) ≤ 1 / (4 * K₃)) {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {J : Fin m → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsSol S f u g τ x₀ x J) (s : ℝ≥0) :
    ∫⁻ ω, ‖x s ω - x (delta τ s) ω‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal (3 * (τ * K₁ ^ 2 + K₂ ^ 2) / (1 - 6 * τ ^ 2 * K₃ ^ 2))
          * (∫⁻ z in Set.Icc (delta τ s : ℝ) s, ∫⁻ ω, ‖x z.toNNReal ω‖ₑ ^ 2 ∂P)
        + ENNReal.ofReal (6 * τ ^ 2 * K₃ ^ 2 / (1 - 6 * τ ^ 2 * K₃ ^ 2))
          * ∫⁻ ω, ‖x s ω‖ₑ ^ 2 ∂P := by
  have hK1 : 0 ≤ K₁ := h21.1.le
  have hK2 : 0 < K₂ := h21.2.1
  have hK3 : 0 < K₃ := h22.1
  have hτr : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hτK : (τ : ℝ) * K₃ ≤ 1 / 4 := by
    have h := hτK₃
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hq1 : 6 * (τ : ℝ) ^ 2 * K₃ ^ 2 < 1 := by
    have h0 : 0 ≤ (τ : ℝ) * K₃ := by positivity
    have : ((τ : ℝ) * K₃) ^ 2 ≤ 1 / 16 := by nlinarith
    nlinarith
  have hm := vh_measurable_x hx.prog
  set d := delta τ s with hd
  have hds : d ≤ s := vh_delta_le' τ s hτ
  have hmx : ∀ w : ℝ≥0, Measurable (fun ω => x w ω) := fun w =>
    hm.comp (measurable_const.prodMk measurable_id)
  have h2m : Measurable (fun ω => (2 : ℝ≥0∞) * ‖x s ω‖ₑ ^ 2) :=
    measurable_const.mul ((hmx s).enorm.pow_const 2)
  set a : ℝ → ℝ≥0∞ := fun z => ∫⁻ ω, ‖x z.toNNReal ω‖ₑ ^ 2 ∂P with ha
  set e : ℝ≥0∞ := ∫⁻ ω, ‖x s ω - x d ω‖ₑ ^ 2 ∂P with he
  set as : ℝ≥0∞ := ∫⁻ ω, ‖x s ω‖ₑ ^ 2 ∂P with has
  set ad : ℝ≥0∞ := ∫⁻ ω, ‖x d ω‖ₑ ^ 2 ∂P with had
  set Io : ℝ≥0∞ := ∫⁻ z in Set.Ioc (d : ℝ) s, a z with hIo
  set Ia : ℝ≥0∞ := ∫⁻ z in Set.Icc (d : ℝ) s, a z with hIa
  -- joint measurability of (ω, z) ↦ ‖x z.toNNReal ω‖ₑ²
  have hjm : Measurable (fun p : Ω × ℝ => ‖x p.2.toNNReal p.1‖ₑ ^ 2) :=
    ((hm.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)).enorm).pow_const 2
  have hswap : ∀ c : ℝ, ∫⁻ ω, ∫⁻ z in Set.Ioc (d : ℝ) s,
      ENNReal.ofReal c * ‖x z.toNNReal ω‖ₑ ^ 2 ∂volume ∂P
      = ENNReal.ofReal c * Io := by
    intro c
    rw [lintegral_lintegral_swap ((measurable_const.mul hjm).aemeasurable)]
    rw [hIo, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr (fun z => ?_)
    have hmz : Measurable (fun ω => ‖x z.toNNReal ω‖ₑ ^ 2) :=
      ((hmx z.toNNReal).enorm).pow_const 2
    exact lintegral_const_mul (ENNReal.ofReal c) hmz
  -- Step 1: pathwise bound integrated
  have hE1 : e ≤ ∫⁻ ω, (3 * (ENNReal.ofReal τ * ∫⁻ z in Set.Ioc (d : ℝ) s,
          ENNReal.ofReal (K₁ ^ 2) * ‖x z.toNNReal ω‖ₑ ^ 2)
      + 3 * (ENNReal.ofReal (τ ^ 2 * K₃ ^ 2) * ‖x d ω‖ₑ ^ 2))
      + 3 * ‖martC S f u τ x₀ x s ω - martC S f u τ x₀ x d ω‖ₑ ^ 2 ∂P := by
    apply lintegral_mono_ae
    filter_upwards [vh_goodSet_ae hx] with ω hω
    exact vh_path h21 h22 hτ hω s
  have hX1m : Measurable (fun ω => ∫⁻ z in Set.Ioc (d : ℝ) s,
      ENNReal.ofReal (K₁ ^ 2) * ‖x z.toNNReal ω‖ₑ ^ 2) :=
    Measurable.lintegral_prod_right' (ν := volume.restrict (Set.Ioc (d : ℝ) s))
      (f := fun p : Ω × ℝ => ENNReal.ofReal (K₁ ^ 2) * ‖x p.2.toNNReal p.1‖ₑ ^ 2)
      (measurable_const.mul hjm)
  have hXm : Measurable (fun ω => 3 * (ENNReal.ofReal τ * ∫⁻ z in Set.Ioc (d : ℝ) s,
          ENNReal.ofReal (K₁ ^ 2) * ‖x z.toNNReal ω‖ₑ ^ 2)
      + 3 * (ENNReal.ofReal (τ ^ 2 * K₃ ^ 2) * ‖x d ω‖ₑ ^ 2)) :=
    (measurable_const.mul (measurable_const.mul hX1m)).add
      (measurable_const.mul (measurable_const.mul ((hmx d).enorm.pow_const 2)))
  have hX3m : Measurable (fun ω => (3 : ℝ≥0∞) * (ENNReal.ofReal τ * ∫⁻ z in Set.Ioc (d : ℝ) s,
          ENNReal.ofReal (K₁ ^ 2) * ‖x z.toNNReal ω‖ₑ ^ 2)) :=
    measurable_const.mul (measurable_const.mul hX1m)
  rw [lintegral_add_left hXm, lintegral_add_left hX3m,
    lintegral_const_mul' (3 : ℝ≥0∞) _ (by norm_num), lintegral_const_mul' (3 : ℝ≥0∞) _ (by norm_num),
    lintegral_const_mul' (3 : ℝ≥0∞) _ (by norm_num),
    lintegral_const_mul' (ENNReal.ofReal τ) _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' (ENNReal.ofReal (τ ^ 2 * K₃ ^ 2)) _ ENNReal.ofReal_ne_top, hswap] at hE1
  -- martingale part
  have hZ : ∫⁻ ω, ‖martC S f u τ x₀ x s ω - martC S f u τ x₀ x d ω‖ₑ ^ 2 ∂P
      ≤ ENNReal.ofReal (K₂ ^ 2) * Io := by
    rw [sampling_martingale_isometry hx hds, ← hswap]
    apply lintegral_mono; intro ω
    apply setLIntegral_mono' measurableSet_Ioc; intro v _
    have hb := (h21.2.2.2 (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal).2
    have e1 : ∑ k, ‖g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k‖ₑ ^ 2
        = ENNReal.ofReal (∑ k, ‖g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      congr 1; funext k
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [e1, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hb
  -- a(d) ≤ 2 a(s) + 2 e
  have had2 : ad ≤ 2 * as + 2 * e := by
    calc ad ≤ ∫⁻ ω, (2 * ‖x s ω‖ₑ ^ 2 + 2 * ‖x s ω - x d ω‖ₑ ^ 2) ∂P := by
          apply lintegral_mono; intro ω
          calc ‖x d ω‖ₑ ^ 2 = ‖x s ω + -(x s ω - x d ω)‖ₑ ^ 2 := by congr 2; abel
            _ ≤ (‖x s ω‖ₑ + ‖x s ω - x d ω‖ₑ) ^ 2 := by
                gcongr; exact (enorm_add_le _ _).trans (by rw [enorm_neg])
            _ ≤ _ := vh_sq2 _ _
      _ = 2 * as + 2 * e := by
          rw [lintegral_add_left h2m,
            lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
  have hIoa : Io ≤ Ia := lintegral_mono_set Set.Ioc_subset_Icc_self
  -- combined inequality
  set p : ℝ := 3 * (τ * K₁ ^ 2 + K₂ ^ 2) with hp
  set q : ℝ := 6 * τ ^ 2 * K₃ ^ 2 with hq
  have hp0 : 0 ≤ p := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hpE : ENNReal.ofReal p = 3 * (ENNReal.ofReal τ * ENNReal.ofReal (K₁ ^ 2))
      + 3 * ENNReal.ofReal (K₂ ^ 2) := by
    rw [hp, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul hτr.le, ENNReal.ofReal_ofNat]
    ring
  have hqE : ENNReal.ofReal q = 3 * ENNReal.ofReal (τ ^ 2 * K₃ ^ 2) * 2 := by
    rw [hq, show (6 : ℝ) * τ ^ 2 * K₃ ^ 2 = 6 * (τ ^ 2 * K₃ ^ 2) by ring,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    ring
  have hcomb : e ≤ ENNReal.ofReal p * Ia + ENNReal.ofReal q * as + ENNReal.ofReal q * e := by
    calc e ≤ 3 * (ENNReal.ofReal τ * (ENNReal.ofReal (K₁ ^ 2) * Io))
          + 3 * (ENNReal.ofReal (τ ^ 2 * K₃ ^ 2) * ad)
          + 3 * ∫⁻ ω, ‖martC S f u τ x₀ x s ω - martC S f u τ x₀ x d ω‖ₑ ^ 2 ∂P := hE1
      _ ≤ 3 * (ENNReal.ofReal τ * (ENNReal.ofReal (K₁ ^ 2) * Io))
          + 3 * (ENNReal.ofReal (τ ^ 2 * K₃ ^ 2) * (2 * as + 2 * e))
          + 3 * (ENNReal.ofReal (K₂ ^ 2) * Io) := by gcongr
      _ = ENNReal.ofReal p * Io + ENNReal.ofReal q * as + ENNReal.ofReal q * e := by
          rw [hpE, hqE]; ring
      _ ≤ _ := by gcongr
  -- absorption
  have hD : 0 < 1 - q := by linarith
  rcases eq_or_ne Ia ⊤ with hIt | hIt
  · have hcA : 0 < 3 * (τ * K₁ ^ 2 + K₂ ^ 2) / (1 - 6 * τ ^ 2 * K₃ ^ 2) := by
      apply div_pos (by positivity) (by linarith)
    rw [hIt, ENNReal.mul_top (ENNReal.ofReal_pos.2 hcA).ne']
    simp
  have hasf : as ≠ ⊤ := (hx.sq s).ne
  have hadf : ad ≠ ⊤ := (hx.sq d).ne
  have hef : e ≠ ⊤ := by
    have : e ≤ ∫⁻ ω, (2 * ‖x s ω‖ₑ ^ 2 + 2 * ‖x d ω‖ₑ ^ 2) ∂P := by
      apply lintegral_mono; intro ω
      calc ‖x s ω - x d ω‖ₑ ^ 2 ≤ (‖x s ω‖ₑ + ‖x d ω‖ₑ) ^ 2 := by
            gcongr; exact enorm_sub_le
        _ ≤ _ := vh_sq2 _ _
    rw [lintegral_add_left h2m,
      lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)] at this
    exact ne_top_of_le_ne_top (by finiteness) this
  have hr : e.toReal ≤ p * Ia.toReal + q * as.toReal + q * e.toReal := by
    have := ENNReal.toReal_mono (by finiteness) hcomb
    rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness)
      (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal hq0] at this
  have hr2 : e.toReal ≤ p / (1 - q) * Ia.toReal + q / (1 - q) * as.toReal := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hD]
    nlinarith
  rw [← ENNReal.ofReal_toReal hef, ← ENNReal.ofReal_toReal hIt, ← ENNReal.ofReal_toReal hasf,
    ← ENNReal.ofReal_mul (div_nonneg hp0 hD.le), ← ENNReal.ofReal_mul (div_nonneg hq0 hD.le),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hr2

end You2015.Expo.VH

open You2015.Expo

theorem solution
    {n m N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (hΓ : You2015.Shared.IsGenerator Γ)
    (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n))
    (K₁ K₂ K₃ : ℝ) (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃)
    (τ : ℝ≥0) (hτ : 0 < τ)
    (hτK₃ : (τ : ℝ) ≤ 1 / (4 * K₃))
    (x₀ : EuclideanSpace ℝ (Fin n)) (r₀ : Fin N)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : You2015.Shared.HybridSetup P m N Γ r₀) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hx : You2015.Shared.SolvesSampledHybridSDE S f u g τ x₀ x) :
    ∀ s : ℝ≥0, ∫⁻ ω, ‖x s ω - x (You2015.Shared.delta τ s) ω‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal (3 * (τ * K₁ ^ 2 + K₂ ^ 2) / (1 - 6 * τ ^ 2 * K₃ ^ 2))
          * (∫⁻ z in Set.Icc (You2015.Shared.delta τ s : ℝ) s, ∫⁻ ω, ‖x z.toNNReal ω‖ₑ ^ 2 ∂P)
        + ENNReal.ofReal (6 * τ ^ 2 * K₃ ^ 2 / (1 - 6 * τ ^ 2 * K₃ ^ 2))
          * ∫⁻ ω, ‖x s ω‖ₑ ^ 2 ∂P := by
  intro s
  obtain ⟨J, hJ⟩ := You2015.Asymp.Lib.isSol_of_solves hx
  exact You2015.Expo.VH.vh_smb h21 h22 hτ hτK₃ hJ s
