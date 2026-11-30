-- Prove2me | solution 1 for Peng1990.SMP.perturb_costIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:26:22.307323+00:00
-- url     : https://prove2.me/submissions/fb7bf5d5-a3c7-4d50-8b4c-b0c69ab5d276

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc
import Theorems.hex_a0.hex_0c.Thm_Peng1990_SMP_sde_allMom
import Theorems.hex_ba.hex_75.Thm_Peng1990_SMP_sde_exists

section
open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix

namespace Peng1990.SMP.Ctl

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem prog_aesm {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → E} (hX : IsStronglyProgressive 𝓕 X) (T : ℝ≥0) (ν : Measure Ω) [SFinite ν] :
    AEStronglyMeasurable (fun q : ℝ × Ω => X q.1.toNNReal q.2)
      ((volume.restrict (Set.Icc (0 : ℝ) T)).prod ν) := by
  let φ : ℝ × Ω → Set.Iic T × Ω := fun q => (⟨min q.1.toNNReal T, Set.mem_Iic.2 (min_le_right _ _)⟩, q.2)
  have hφ : @Measurable _ _ _ (Subtype.instMeasurableSpace.prod (𝓕 T)) φ := by
    have h0 : Measurable φ :=
      (Measurable.subtype_mk ((measurable_real_toNNReal.comp measurable_fst).min
        measurable_const)).prodMk measurable_snd
    refine h0.mono le_rfl ?_
    exact sup_le_sup le_rfl (MeasurableSpace.comap_mono (𝓕.le T))
  have hG : StronglyMeasurable (fun q : ℝ × Ω => X (min q.1.toNNReal T) q.2) :=
    (hX T).comp_measurable hφ
  refine hG.aestronglyMeasurable.congr ?_
  have hnull : ((volume.restrict (Set.Icc (0 : ℝ) T)).prod ν)
      ((Set.Icc (0 : ℝ) T)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
    rw [Measure.prod_prod]
    simp [Measure.restrict_apply' measurableSet_Icc]
  have : ∀ᵐ q ∂((volume.restrict (Set.Icc (0 : ℝ) T)).prod ν), q.1 ∈ Set.Icc (0 : ℝ) T := by
    rw [ae_iff]
    refine measure_mono_null ?_ hnull
    intro q hq
    simpa using hq
  filter_upwards [this] with q hq
  have : q.1.toNNReal ≤ T := by
    rw [Real.toNNReal_le_iff_le_coe]; exact hq.2
  simp [min_eq_left this]

theorem prog_lintegral_le {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → E} (hX : IsStronglyProgressive 𝓕 X) (T : ℝ≥0) (ν : Measure Ω) [SFinite ν]
    (m : ℕ) (M : ℝ≥0∞) (hM : ∀ t ≤ T, ∫⁻ ω, ‖X t ω‖ₑ ^ m ∂ν ≤ M) :
    ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ‖X s.toNNReal ω‖ₑ ^ m ∂volume ∂ν ≤ M * ENNReal.ofReal T := by
  have hm : AEMeasurable (fun q : ℝ × Ω => ‖X q.1.toNNReal q.2‖ₑ ^ m)
      ((volume.restrict (Set.Icc (0 : ℝ) T)).prod ν) :=
    (prog_aesm hX T ν).enorm.pow_const _
  rw [← lintegral_prod_symm _ hm, lintegral_prod _ hm]
  calc ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖X s.toNNReal ω‖ₑ ^ m ∂ν
      ≤ ∫⁻ s in Set.Icc (0 : ℝ) T, M := by
        refine setLIntegral_mono' measurableSet_Icc (fun s hs => hM _ ?_)
        rw [Real.toNNReal_le_iff_le_coe]; exact hs.2
    _ = M * ENNReal.ofReal T := by simp

theorem prog_memLp {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → E} (hX : IsStronglyProgressive 𝓕 X) (T : ℝ≥0) (ν : Measure Ω) [SFinite ν]
    (m : ℕ) (hm : m ≠ 0) (hb : MomBdd ν T m X) :
    MemLp (fun q : ℝ × Ω => X q.1.toNNReal q.2) m ((volume.restrict (Set.Icc (0 : ℝ) T)).prod ν) := by
  refine ⟨prog_aesm hX T ν, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by exact_mod_cast hm) (by simp)]
  simp only [ENNReal.toReal_natCast, ENNReal.rpow_natCast]
  have hmeas : AEMeasurable (fun q : ℝ × Ω => ‖X q.1.toNNReal q.2‖ₑ ^ m)
      ((volume.restrict (Set.Icc (0 : ℝ) T)).prod ν) :=
    (prog_aesm hX T ν).enorm.pow_const _
  rw [lintegral_prod_symm _ hmeas]
  refine lt_of_le_of_lt (prog_lintegral_le hX T ν m _ ?_)
    (ENNReal.mul_lt_top hb ENNReal.ofReal_lt_top)
  intro t ht
  exact le_iSup₂ (f := fun t (_ : t ≤ T) => ∫⁻ ω, ‖X t ω‖ₑ ^ m ∂ν) t ht

theorem add_pow_le (a b : ℝ≥0∞) (m : ℕ) : (a + b) ^ m ≤ 2 ^ m * (a ^ m + b ^ m) := by
  have h1 : a + b ≤ 2 * max a b := by
    rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
  calc (a + b) ^ m ≤ (2 * max a b) ^ m := pow_le_pow_left' h1 m
    _ = 2 ^ m * (max a b) ^ m := mul_pow _ _ _
    _ ≤ 2 ^ m * (a ^ m + b ^ m) := by
      gcongr
      rcases le_total a b with h | h
      · rw [max_eq_right h]; exact le_add_self
      · rw [max_eq_left h]; exact le_self_add

variable {n k d : ℕ}

theorem lip_of_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (Fin n → ℝ) → F) (hf : Differentiable ℝ f) (C : ℝ) (hC : ∀ x, ‖fderiv ℝ f x‖ ≤ C)
    (x x' : Fin n → ℝ) : ‖f x - f x'‖ ≤ C * ‖x - x'‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hf z) (fun z _ => hC z) convex_univ
    trivial trivial

theorem norm_le_of_mem_segment' {x x' z : Fin n → ℝ} (hz : z ∈ segment ℝ x' x) :
    ‖z‖ ≤ ‖x‖ + ‖x'‖ := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  calc ‖a • x' + b • x‖ ≤ ‖a • x'‖ + ‖b • x‖ := norm_add_le _ _
    _ = a * ‖x'‖ + b * ‖x‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ ‖x‖ + ‖x'‖ := by nlinarith [norm_nonneg x, norm_nonneg x']

theorem diff_of_growth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (Fin n → ℝ) → F) (hf : Differentiable ℝ f) (C c : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖ + c))
    (x x' : Fin n → ℝ) : ‖f x - f x'‖ ≤ C * (1 + ‖x‖ + ‖x'‖ + c) * ‖x - x'‖ := by
  refine Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hf z) (fun z hz => ?_)
    (convex_segment x' x) (left_mem_segment ℝ x' x) (right_mem_segment ℝ x' x)
  refine (hC z).trans ?_
  have := norm_le_of_mem_segment' hz
  exact mul_le_mul_of_nonneg_left (by linarith) hC0

theorem poly_bound (a b c e C : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hC : 0 ≤ C) :
    C * (1 + b + e) * b + C * (1 + a + b + c + e) * (a + b) ≤
      10 * C * (1 + e) * (1 + a ^ 2 + b ^ 2 + c ^ 2) := by
  have h1 : (1 + b + e) * b + (1 + a + b + c + e) * (a + b) ≤
      10 * (1 + e) * (1 + a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (a - b), sq_nonneg (a - c),
      sq_nonneg (b - c), mul_nonneg he (sq_nonneg (a - 1)), mul_nonneg he (sq_nonneg (b - 1)),
      mul_nonneg he ha, mul_nonneg he hb, mul_nonneg he hc, mul_nonneg he (sq_nonneg c),
      mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc]
  nlinarith [mul_le_mul_of_nonneg_left h1 hC]

theorem poly_bound2 (a b C : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C) :
    C * (1 + a + b + 0) * (a + b) ≤ 3 * C * (1 + a ^ 2 + b ^ 2) := by
  have h1 : (1 + a + b + 0) * (a + b) ≤ 3 * (1 + a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (a - b)]
  nlinarith [mul_le_mul_of_nonneg_left h1 hC]

variable {P : Measure Ω} [IsProbabilityMeasure P]

theorem growth_allLmF {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {𝓕 : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {w : ℝ≥0 → Ω → F} {f : ℝ≥0 → Ω → E}
    (hf : IsStronglyProgressive 𝓕 f) (hw : ∀ m : ℕ, 1 ≤ m → MomBdd P T m w) (C : ℝ)
    (hC0 : 0 ≤ C) (hfw : ∀ s ω, ‖f s ω‖ ≤ C * (1 + ‖w s ω‖)) : AllLmF 𝓕 P T f := by
  intro m
  refine ⟨hf, ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hS := hw m hm
  set S := ⨆ t ≤ T, ∫⁻ ω, ‖w t ω‖ₑ ^ m ∂P
  refine lt_of_le_of_lt (prog_lintegral_le hf T P m (ENNReal.ofReal C ^ m * 2 ^ m * (1 + S)) ?_)
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (by simp))
      (ENNReal.add_lt_top.2 ⟨by simp, hS⟩)) ENNReal.ofReal_lt_top)
  intro t ht
  have hpt : ∀ ω, ‖f t ω‖ₑ ^ m ≤ ENNReal.ofReal C ^ m * 2 ^ m * (1 + ‖w t ω‖ₑ ^ m) := by
    intro ω
    have h1 : ‖f t ω‖ₑ ≤ ENNReal.ofReal C * (1 + ‖w t ω‖ₑ) := by
      rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (norm_nonneg _), ← ENNReal.ofReal_mul hC0]
      exact ENNReal.ofReal_le_ofReal (hfw t ω)
    calc ‖f t ω‖ₑ ^ m ≤ (ENNReal.ofReal C * (1 + ‖w t ω‖ₑ)) ^ m := pow_le_pow_left' h1 m
      _ = ENNReal.ofReal C ^ m * (1 + ‖w t ω‖ₑ) ^ m := mul_pow _ _ _
      _ ≤ ENNReal.ofReal C ^ m * (2 ^ m * (1 ^ m + ‖w t ω‖ₑ ^ m)) := by
        gcongr; exact add_pow_le _ _ _
      _ = _ := by rw [one_pow, mul_assoc]
  calc ∫⁻ ω, ‖f t ω‖ₑ ^ m ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal C ^ m * 2 ^ m * (1 + ‖w t ω‖ₑ ^ m) ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal C ^ m * 2 ^ m * (1 + ∫⁻ ω, ‖w t ω‖ₑ ^ m ∂P) := by
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.pow_ne_top (by simp))), lintegral_add_left measurable_const]
      simp
    _ ≤ ENNReal.ofReal C ^ m * 2 ^ m * (1 + S) := by
      gcongr
      exact le_iSup₂ (f := fun t (_ : t ≤ T) => ∫⁻ ω, ‖w t ω‖ₑ ^ m ∂P) t ht

end Peng1990.SMP.Ctl

namespace Peng1990.SMP

open Ctl

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n k d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {cp : ControlProblem n k d}
  {y : ℝ≥0 → Ω → Fin n → ℝ} {u : ℝ≥0 → Ω → Fin k → ℝ}
  {D : Set (ℝ≥0 × Ω)} {v0 : Fin k → ℝ}

theorem Ctl.bounds_nonneg (h3 : Assumption3 cp) {C : ℝ}
    (hC : ∀ (x : Fin n → ℝ) (v : Fin k → ℝ),
    ‖fderiv ℝ (fun x => cp.g x v) x‖ ≤ C ∧
    ‖fderiv ℝ (fderiv ℝ (fun x => cp.g x v)) x‖ ≤ C ∧
    (∀ j, ‖fderiv ℝ (fun x => cp.σ j x v) x‖ ≤ C) ∧
    (∀ j, ‖fderiv ℝ (fderiv ℝ (fun x => cp.σ j x v)) x‖ ≤ C) ∧
    ‖fderiv ℝ (fderiv ℝ (fun x => cp.l x v)) x‖ ≤ C ∧
    ‖fderiv ℝ (fderiv ℝ cp.h) x‖ ≤ C ∧
    ‖cp.g x v‖ ≤ C * (1 + ‖x‖ + ‖v‖) ∧
    (∀ j, ‖cp.σ j x v‖ ≤ C * (1 + ‖x‖ + ‖v‖)) ∧
    ‖fderiv ℝ (fun x => cp.l x v) x‖ ≤ C * (1 + ‖x‖ + ‖v‖) ∧
    ‖fderiv ℝ cp.h x‖ ≤ C * (1 + ‖x‖ + ‖v‖)) : 0 ≤ C :=
  (norm_nonneg _).trans (hC 0 0).1

theorem Ctl.state_lipCoeff (h3 : Assumption3 cp) {𝓕 : Filtration ℝ≥0 mΩ}
    {w : ℝ≥0 → Ω → Fin k → ℝ} (hw : IsAdmissible cp 𝓕 P w) :
    ∃ L : ℝ, LipCoeff 𝓕 P cp.T (fun s ω z => cp.g z (w s ω)) L ∧
      ∀ j, LipCoeff 𝓕 P cp.T (fun s ω z => cp.σ j z (w s ω)) L := by
  obtain ⟨C, hC⟩ := h3.bounds
  have hC0 : 0 ≤ C := Ctl.bounds_nonneg h3 hC
  have hmom : ∀ m : ℕ, 1 ≤ m → MomBdd P cp.T m w := fun m hm => hw.2.2 m hm
  have hgc : ∀ x, Continuous (fun v => cp.g x v) := fun x =>
    h3.g_cont.comp (Continuous.prodMk continuous_const continuous_id)
  have hσc : ∀ j x, Continuous (fun v => cp.σ j x v) := fun j x =>
    (h3.σ_cont j).comp (Continuous.prodMk continuous_const continuous_id)
  refine ⟨C, ⟨fun x i => (hgc x).comp_stronglyMeasurable (hw.1 i), fun s ω x x' => ?_, ?_⟩,
    fun j => ⟨fun x i => (hσc j x).comp_stronglyMeasurable (hw.1 i), fun s ω x x' => ?_, ?_⟩⟩
  · exact lip_of_bound (fun x => cp.g x (w s ω)) ((h3.g_c2 _).differentiable (by norm_num)) C
      (fun x => (hC x _).1) x x'
  · refine growth_allLmF (fun i => (hgc 0).comp_stronglyMeasurable (hw.1 i)) hmom C hC0
      (fun s ω => ?_)
    have := (hC 0 (w s ω)).2.2.2.2.2.2.1
    simpa using this
  · exact lip_of_bound (fun x => cp.σ j x (w s ω)) ((h3.σ_c2 j _).differentiable (by norm_num)) C
      (fun x => (hC x _).2.2.1 j) x x'
  · refine growth_allLmF (fun i => (hσc j 0).comp_stronglyMeasurable (hw.1 i)) hmom C hC0
      (fun s ω => ?_)
    have := (hC 0 (w s ω)).2.2.2.2.2.2.2.1 j
    simpa using this

theorem state_exists (hB : IsStdBrownian P B) (h3 : Assumption3 cp) {w : ℝ≥0 → Ω → Fin k → ℝ}
    (hw : IsAdmissible cp (brownianFiltration hB) P w) :
    ∃ x, SolvesState cp (brownianFiltration hB) P B w x := by
  obtain ⟨L, hb, hc⟩ := Ctl.state_lipCoeff h3 hw
  obtain ⟨x, hx, -⟩ := sde_exists hB cp.x₀ hb hc
  exact ⟨x, hx⟩

theorem state_allMom (hB : IsStdBrownian P B) (h3 : Assumption3 cp) {w : ℝ≥0 → Ω → Fin k → ℝ}
    {x : ℝ≥0 → Ω → Fin n → ℝ} (hw : IsAdmissible cp (brownianFiltration hB) P w)
    (hx : SolvesState cp (brownianFiltration hB) P B w x) : AllMom P cp.T x := by
  obtain ⟨L, hb, hc⟩ := Ctl.state_lipCoeff h3 hw
  exact sde_allMom hB hb hc hx

theorem Ctl.perturb_eq (u : ℝ≥0 → Ω → Fin k → ℝ) (D : Set (ℝ≥0 × Ω)) (τ : ℝ≥0) (ε : ℝ)
    (v0 : Fin k → ℝ) :
    perturb u D τ ε v0 = fun s ω => if τ ≤ s ∧ (s : ℝ) ≤ τ + ε then
      (D.indicator (fun _ => (1 : ℝ)) (s, ω)) • v0
        + (1 - D.indicator (fun _ => (1 : ℝ)) (s, ω)) • u s ω else u s ω := by
  funext s ω
  unfold perturb
  by_cases h1 : τ ≤ s ∧ (s : ℝ) ≤ τ + ε
  · by_cases h2 : (s, ω) ∈ D
    · simp [h1, h2]
    · simp [h1, h2]
  · have : ¬ (τ ≤ s ∧ (s : ℝ) ≤ τ + ε ∧ (s, ω) ∈ D) := fun h => h1 ⟨h.1, h.2.1⟩
    simp only [this, h1, if_false]

theorem Ctl.perturb_norm_le (s : ℝ≥0) (ω : Ω) (τ : ℝ≥0) (ε : ℝ) :
    ‖perturb u D τ ε v0 s ω‖ ≤ ‖v0‖ + ‖u s ω‖ := by
  unfold perturb
  split_ifs
  · exact le_add_of_nonneg_right (norm_nonneg _)
  · exact le_add_of_nonneg_left (norm_nonneg _)

theorem perturb_admissible {𝓕 : Filtration ℝ≥0 mΩ} (hu : IsAdmissible cp 𝓕 P u)
    (hv0 : v0 ∈ cp.U) (hD : ProgSet 𝓕 D) (τ : ℝ≥0) (ε : ℝ) :
    IsAdmissible cp 𝓕 P (perturb u D τ ε v0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Ctl.perturb_eq]
    intro i
    classical
    refine StronglyMeasurable.ite ?_ (((hD i).smul_const v0).add
      ((stronglyMeasurable_const.sub (hD i)).smul (hu.1 i))) (hu.1 i)
    have hm : Measurable (fun a : Set.Iic i => ((a : ℝ≥0) : ℝ)) := by fun_prop
    have hm' : Measurable (fun a : Set.Iic i => (a : ℝ≥0)) := by fun_prop
    have hS : MeasurableSet {a : Set.Iic i | τ ≤ (a : ℝ≥0) ∧ ((a : ℝ≥0) : ℝ) ≤ τ + ε} :=
      (measurableSet_le measurable_const hm').inter (measurableSet_le hm measurable_const)
    exact @measurable_fst _ _ Subtype.instMeasurableSpace (𝓕 i) _ hS
  · intro t ω
    unfold perturb
    split_ifs
    · exact hv0
    · exact hu.2.1 t ω
  · intro m hm
    have hS := hu.2.2 m hm
    set S := ⨆ t ≤ cp.T, ∫⁻ ω, ‖u t ω‖ₑ ^ m ∂P
    refine lt_of_le_of_lt (iSup₂_le (fun t ht => ?_ : ∀ t (_ : t ≤ cp.T),
        ∫⁻ ω, ‖perturb u D τ ε v0 t ω‖ₑ ^ m ∂P ≤ 2 ^ m * (‖v0‖ₑ ^ m + S)))
      (ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.2 ⟨by simp, hS⟩))
    have hpt : ∀ ω, ‖perturb u D τ ε v0 t ω‖ₑ ^ m ≤ 2 ^ m * (‖v0‖ₑ ^ m + ‖u t ω‖ₑ ^ m) := by
      intro ω
      have h1 : ‖perturb u D τ ε v0 t ω‖ₑ ≤ ‖v0‖ₑ + ‖u t ω‖ₑ := by
        rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm,
          ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (Ctl.perturb_norm_le t ω τ ε)
      exact (pow_le_pow_left' h1 m).trans (add_pow_le _ _ _)
    calc ∫⁻ ω, ‖perturb u D τ ε v0 t ω‖ₑ ^ m ∂P
        ≤ ∫⁻ ω, 2 ^ m * (‖v0‖ₑ ^ m + ‖u t ω‖ₑ ^ m) ∂P := lintegral_mono hpt
      _ = 2 ^ m * (‖v0‖ₑ ^ m + ∫⁻ ω, ‖u t ω‖ₑ ^ m ∂P) := by
        rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (by simp)),
          lintegral_add_left measurable_const]
        simp
      _ ≤ 2 ^ m * (‖v0‖ₑ ^ m + S) := by
        gcongr
        exact le_iSup₂ (f := fun t (_ : t ≤ cp.T) => ∫⁻ ω, ‖u t ω‖ₑ ^ m ∂P) t ht

theorem Ctl.memLp_at {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {X : ℝ≥0 → Ω → E} (hX : IsStronglyProgressive 𝓕 X) (hb : MomBdd P T 2 X) {t : ℝ≥0}
    (ht : t ≤ T) : MemLp (X t) 2 P := by
  refine ⟨((hX.stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by simp)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  exact lt_of_le_of_lt (le_iSup₂ (f := fun t (_ : t ≤ T) => ∫⁻ ω, ‖X t ω‖ₑ ^ 2 ∂P) t ht) hb

theorem perturb_costIntegrable (hB : IsStdBrownian P B) (h3 : Assumption3 cp)
    (hu : IsAdmissible cp (brownianFiltration hB) P u)
    (hy : SolvesState cp (brownianFiltration hB) P B u y) (hc : CostIntegrable cp P y u)
    (hv0 : v0 ∈ cp.U) (hD : ProgSet (brownianFiltration hB) D) (τ : ℝ≥0) (ε : ℝ)
    {x : ℝ≥0 → Ω → Fin n → ℝ}
    (hx : SolvesState cp (brownianFiltration hB) P B (perturb u D τ ε v0) x) :
    CostIntegrable cp P x (perturb u D τ ε v0) := by
  obtain ⟨C, hC⟩ := h3.bounds
  have hC0 : 0 ≤ C := Ctl.bounds_nonneg h3 hC
  have hw := perturb_admissible hu hv0 hD τ ε
  set w := perturb u D τ ε v0 with hw_def
  have hxp : IsStronglyProgressive (brownianFiltration hB) x := hx.1
  have hxb : MomBdd P cp.T 2 x := hx.2.1
  have hyp : IsStronglyProgressive (brownianFiltration hB) y := hy.1
  have hyb : MomBdd P cp.T 2 y := hy.2.1
  have hub : MomBdd P cp.T 2 u := hu.2.2 2 (by norm_num)

  have hl : ∀ (X X' : Fin n → ℝ) (v : Fin k → ℝ),
      ‖cp.l X v - cp.l X' v‖ ≤ C * (1 + ‖X‖ + ‖X'‖ + ‖v‖) * ‖X - X'‖ := fun X X' v =>
    diff_of_growth (fun z => cp.l z v) ((h3.l_c2 v).differentiable (by norm_num)) C ‖v‖ hC0
      (fun z => (hC z v).2.2.2.2.2.2.2.2.1) X X'
  have hh : ∀ (X X' : Fin n → ℝ),
      ‖cp.h X - cp.h X'‖ ≤ C * (1 + ‖X‖ + ‖X'‖ + 0) * ‖X - X'‖ := fun X X' =>
    diff_of_growth cp.h (h3.h_c2.differentiable (by norm_num)) C 0 hC0
      (fun z => by simpa using (hC z 0).2.2.2.2.2.2.2.2.2) X X'
  constructor
  · set μT := (volume.restrict (Set.Icc (0 : ℝ) cp.T)).prod P
    have hxm : MemLp (fun q : ℝ × Ω => x q.1.toNNReal q.2) 2 μT := by
      simpa using prog_memLp hxp cp.T P 2 two_ne_zero hxb
    have hym : MemLp (fun q : ℝ × Ω => y q.1.toNNReal q.2) 2 μT := by
      simpa using prog_memLp hyp cp.T P 2 two_ne_zero hyb
    have hum : MemLp (fun q : ℝ × Ω => u q.1.toNNReal q.2) 2 μT := by
      simpa using prog_memLp hu.1 cp.T P 2 two_ne_zero hub
    have hmeas : AEStronglyMeasurable
        (fun q : ℝ × Ω => cp.l (x q.1.toNNReal q.2) (w q.1.toNNReal q.2)) μT :=
      h3.l_cont.comp_aestronglyMeasurable ((prog_aesm hxp cp.T P).prodMk (prog_aesm hw.1 cp.T P))
    have hgi : Integrable (fun q : ℝ × Ω =>
        ‖cp.l (y q.1.toNNReal q.2) (u q.1.toNNReal q.2)‖ + ‖cp.l 0 v0‖
          + 10 * C * (1 + ‖v0‖) * (1 + ‖x q.1.toNNReal q.2‖ ^ 2 + ‖y q.1.toNNReal q.2‖ ^ 2
            + ‖u q.1.toNNReal q.2‖ ^ 2)) μT := by
      have i1 : Integrable (fun q : ℝ × Ω => 1 + ‖x q.1.toNNReal q.2‖ ^ 2
          + ‖y q.1.toNNReal q.2‖ ^ 2 + ‖u q.1.toNNReal q.2‖ ^ 2) μT :=
        (((integrable_const 1).add hxm.norm.integrable_sq).add hym.norm.integrable_sq).add
          hum.norm.integrable_sq
      exact (hc.1.norm.add (integrable_const _)).add (i1.const_mul (10 * C * (1 + ‖v0‖)))
    refine hgi.mono' hmeas (Filter.Eventually.of_forall (fun q => ?_))
    set a := ‖x q.1.toNNReal q.2‖
    set b := ‖y q.1.toNNReal q.2‖
    set c := ‖u q.1.toNNReal q.2‖
    set e := ‖v0‖
    have hW : ‖w q.1.toNNReal q.2‖ ≤ e + c := Ctl.perturb_norm_le _ _ τ ε
    have hxy : ‖x q.1.toNNReal q.2 - y q.1.toNNReal q.2‖ ≤ a + b := norm_sub_le _ _
    have h1 := hl (x q.1.toNNReal q.2) (y q.1.toNNReal q.2) (w q.1.toNNReal q.2)
    have h2 : ‖cp.l (y q.1.toNNReal q.2) (w q.1.toNNReal q.2)‖ ≤
        ‖cp.l (y q.1.toNNReal q.2) (u q.1.toNNReal q.2)‖ + ‖cp.l 0 v0‖ + C * (1 + b + e) * b := by
      have h0 := hl (y q.1.toNNReal q.2) 0 v0
      simp only [norm_zero, add_zero, sub_zero] at h0
      have hcase : w q.1.toNNReal q.2 = v0 ∨ w q.1.toNNReal q.2 = u q.1.toNNReal q.2 := by
        rw [hw_def]; unfold perturb; split_ifs <;> simp
      have hpos : 0 ≤ C * (1 + b + e) * b := by positivity
      rcases hcase with h | h
      · rw [h]
        have := norm_sub_norm_le (cp.l (y q.1.toNNReal q.2) v0) (cp.l 0 v0)
        linarith [norm_nonneg (cp.l (y q.1.toNNReal q.2) (u q.1.toNNReal q.2))]
      · rw [h]; linarith [norm_nonneg (cp.l 0 v0)]
    have h3' : C * (1 + a + b + ‖w q.1.toNNReal q.2‖) *
        ‖x q.1.toNNReal q.2 - y q.1.toNNReal q.2‖ ≤ C * (1 + a + b + c + e) * (a + b) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC0) hxy (norm_nonneg _)
        (by positivity)
    have h4 := poly_bound a b c e C (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) hC0
    have h5 := norm_sub_norm_le (cp.l (x q.1.toNNReal q.2) (w q.1.toNNReal q.2))
      (cp.l (y q.1.toNNReal q.2) (w q.1.toNNReal q.2))
    linarith
  · have hxm : MemLp (x cp.T) 2 P := Ctl.memLp_at hxp hxb le_rfl
    have hym : MemLp (y cp.T) 2 P := Ctl.memLp_at hyp hyb le_rfl
    have hmeas : AEStronglyMeasurable (fun ω => cp.h (x cp.T ω)) P :=
      h3.h_cont.comp_aestronglyMeasurable hxm.1
    have hgi : Integrable (fun ω => ‖cp.h (y cp.T ω)‖
        + 3 * C * (1 + ‖x cp.T ω‖ ^ 2 + ‖y cp.T ω‖ ^ 2)) P := by
      have i1 : Integrable (fun ω => 1 + ‖x cp.T ω‖ ^ 2 + ‖y cp.T ω‖ ^ 2) P :=
        ((integrable_const 1).add hxm.norm.integrable_sq).add hym.norm.integrable_sq
      exact hc.2.norm.add (i1.const_mul (3 * C))
    refine hgi.mono' hmeas (Filter.Eventually.of_forall (fun ω => ?_))
    have h1 := hh (x cp.T ω) (y cp.T ω)
    have hxy : ‖x cp.T ω - y cp.T ω‖ ≤ ‖x cp.T ω‖ + ‖y cp.T ω‖ := norm_sub_le _ _
    have h3' : C * (1 + ‖x cp.T ω‖ + ‖y cp.T ω‖ + 0) * ‖x cp.T ω - y cp.T ω‖ ≤
        C * (1 + ‖x cp.T ω‖ + ‖y cp.T ω‖ + 0) * (‖x cp.T ω‖ + ‖y cp.T ω‖) :=
      mul_le_mul_of_nonneg_left hxy (by positivity)
    have h4 := poly_bound2 ‖x cp.T ω‖ ‖y cp.T ω‖ C (norm_nonneg _) (norm_nonneg _) hC0
    have h5 := norm_sub_norm_le (cp.h (x cp.T ω)) (cp.h (y cp.T ω))
    simp only [Real.norm_eq_abs] at *
    linarith

end Peng1990.SMP
end

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {n k d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {cp : Peng1990.SMP.ControlProblem n k d} {y : ℝ≥0 → Ω → Fin n → ℝ}
  {u : ℝ≥0 → Ω → Fin k → ℝ} {D : Set (ℝ≥0 × Ω)} {v0 : Fin k → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B)
  (h3 : Peng1990.SMP.Assumption3 cp) (hu : Peng1990.SMP.IsAdmissible cp (Peng1990.SMP.brownianFiltration hB) P u)
  (hy : Peng1990.SMP.SolvesState cp (Peng1990.SMP.brownianFiltration hB) P B u y)
  (hc : Peng1990.SMP.CostIntegrable cp P y u) (hv0 : v0 ∈ cp.U)
  (hD : Peng1990.SMP.ProgSet (Peng1990.SMP.brownianFiltration hB) D) (τ : ℝ≥0) (ε : ℝ) {x : ℝ≥0 → Ω → Fin n → ℝ}
  (hx : Peng1990.SMP.SolvesState cp (Peng1990.SMP.brownianFiltration hB) P B (Peng1990.SMP.perturb u D τ ε v0) x) :
    CostIntegrable cp P x (perturb u D τ ε v0) := by
  apply Peng1990.SMP.perturb_costIntegrable <;> assumption

