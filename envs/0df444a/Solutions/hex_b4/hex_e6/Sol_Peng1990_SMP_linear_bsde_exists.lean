-- Prove2me | solution 1 for Peng1990.SMP.linear_bsde_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:41:04.256053+00:00
-- url     : https://prove2.me/submissions/6d63a95b-45f7-4ec8-8d0c-6593bc4d5322

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc
import Theorems.hex_5b.hex_2a.Thm_Peng1990_SMP_ito_add_B
import Theorems.hex_65.hex_75.Thm_Peng1990_SMP_ito_exists
import Theorems.hex_94.hex_be.Thm_Peng1990_SMP_ito_unique_ae
import Theorems.hex_7b.hex_51.Thm_Peng1990_SMP_mrt_nat
import Theorems.hex_73.hex_dc.Thm_Peng1990_SMP_semimart_add
import Theorems.hex_9f.hex_08.Thm_Peng1990_SMP_semimart_det_mul
import Theorems.hex_d9.hex_51.Thm_Peng1990_SMP_semimart_expect_mul
import Theorems.hex_71.hex_85.Thm_Peng1990_SMP_semimart_momBdd2

section
open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix

namespace Peng1990.SMP.BSDE

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

noncomputable abbrev μT (P : Measure Ω) (T : ℝ≥0) : Measure (ℝ × Ω) :=
  (volume.restrict (Set.Icc (0 : ℝ) T)).prod P

def hat {E : Type*} (φ : ℝ≥0 → Ω → E) : ℝ × Ω → E := fun q => φ q.1.toNNReal q.2

theorem ae_memT (P : Measure Ω) [SFinite P] (T : ℝ≥0) :
    ∀ᵐ q ∂(μT P T), q.1 ∈ Set.Icc (0 : ℝ) T :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)

theorem prog_restrict_sm {E : Type*} [TopologicalSpace E] {𝓕 : Filtration ℝ≥0 mΩ}
    {φ : ℝ≥0 → Ω → E} (hφ : IsStronglyProgressive 𝓕 φ) (T : ℝ≥0) :
    StronglyMeasurable (fun q : ℝ × Ω => φ (min q.1.toNNReal T) q.2) := by
  have h := hφ T
  have hm : @Measurable (ℝ × Ω) (Set.Iic T × Ω) _ (Subtype.instMeasurableSpace.prod (𝓕 T))
      (fun q => ((⟨min q.1.toNNReal T, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic T), q.2)) := by
    refine @Measurable.prodMk _ _ _ _ (Subtype.instMeasurableSpace) (𝓕 T) _ _ ?_ ?_
    · refine Measurable.subtype_mk ?_
      exact (measurable_real_toNNReal.comp measurable_fst).min measurable_const
    · exact (measurable_id.mono le_rfl (𝓕.le T)).comp measurable_snd
  exact h.comp_measurable hm

theorem hat_aesm {E : Type*} [TopologicalSpace E] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [SFinite P] {T : ℝ≥0} {φ : ℝ≥0 → Ω → E} (hφ : IsStronglyProgressive 𝓕 φ) :
    AEStronglyMeasurable (hat φ) (μT P T) := by
  refine ⟨_, prog_restrict_sm hφ T, ?_⟩
  filter_upwards [ae_memT P T] with q hq
  simp only [hat]
  congr 1
  rw [min_eq_left]
  exact Real.toNNReal_le_iff_le_coe.mpr hq.2

theorem lintegral_hat {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [SFinite P] {T : ℝ≥0} {φ : ℝ≥0 → Ω → E} (hφ : IsStronglyProgressive 𝓕 φ) :
    ∫⁻ q, ‖hat φ q‖ₑ ^ 2 ∂(μT P T) =
      ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ‖φ s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P := by
  rw [lintegral_prod_symm]
  · rfl
  · exact ((hat_aesm hφ).enorm.pow_const 2)

theorem l2f_iff {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [SFinite P] {T : ℝ≥0} {φ : ℝ≥0 → Ω → E} :
    L2F 𝓕 P T φ ↔ IsStronglyProgressive 𝓕 φ ∧ MemLp (hat φ) 2 (μT P T) := by
  constructor
  · rintro ⟨hp, hfin⟩
    refine ⟨hp, hat_aesm hp, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
    have : ∫⁻ q, ‖hat φ q‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(μT P T) = ∫⁻ q, ‖hat φ q‖ₑ ^ 2 ∂(μT P T) := by
      congr 1; ext q; simp
    rw [this, lintegral_hat hp]; exact hfin
  · rintro ⟨hp, hm⟩
    refine ⟨hp, ?_⟩
    rw [← lintegral_hat hp]
    have := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (μ := μT P T) (f := hat φ)
      (p := 2) (by norm_num) (by norm_num)).1 hm.2
    simpa [ENNReal.rpow_two] using this

theorem prog_integral {𝓕 : Filtration ℝ≥0 mΩ} {g : ℝ≥0 → Ω → ℝ}
    (hg : IsStronglyProgressive 𝓕 g) :
    IsStronglyProgressive 𝓕 (fun t ω => ∫ s in Set.Icc (0 : ℝ) t, g s.toNNReal ω) := by
  intro i
  let m : MeasurableSpace (Set.Iic i × Ω) := Subtype.instMeasurableSpace.prod (𝓕 i)
  have hG : StronglyMeasurable (fun p : Set.Iic i × Ω => g p.1 p.2) := hg i
  let e : (Set.Iic i × Ω) × ℝ → Set.Iic i × Ω :=
    fun q => ((⟨min q.2.toNNReal i, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic i), q.1.2)
  have he : Measurable e := by
    refine Measurable.prodMk ?_ ?_
    · exact Measurable.subtype_mk ((measurable_real_toNNReal.comp measurable_snd).min
        measurable_const)
    · exact measurable_snd.comp measurable_fst
  let S : Set ((Set.Iic i × Ω) × ℝ) := {q | 0 ≤ q.2 ∧ q.2 ≤ ((q.1.1 : ℝ≥0) : ℝ)}
  have hS : MeasurableSet S := by
    refine (measurableSet_le measurable_const measurable_snd).inter ?_
    exact measurableSet_le measurable_snd
      (measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)))
  let F : (Set.Iic i × Ω) → ℝ → ℝ := fun p s => S.indicator (fun q => g (e q).1 (e q).2) (p, s)
  have hF : StronglyMeasurable (Function.uncurry F) := by
    have : Function.uncurry F = S.indicator (fun q => g (e q).1 (e q).2) := by
      ext q; rfl
    rw [this]
    exact (hG.comp_measurable he).indicator hS
  have h := hF.integral_prod_right (ν := (volume : Measure ℝ))
  convert h using 1
  funext p
  simp only [F]
  rw [← integral_indicator measurableSet_Icc]
  congr 1; ext s
  simp only [Set.indicator, S, Set.mem_setOf_eq, Set.mem_Icc, e]
  split_ifs with h1
  · congr 2
    rw [min_eq_left]
    exact (Real.toNNReal_le_iff_le_coe.mpr h1.2).trans p.1.2
  · rfl

theorem isFiniteMeasure_μT (P : Measure Ω) [IsProbabilityMeasure P] (T : ℝ≥0) :
    IsFiniteMeasure (μT P T) := by
  unfold μT; infer_instance

theorem prog_comp {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {𝓕 : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → E} (hu : IsStronglyProgressive 𝓕 u) {c : E → F}
    (hc : Continuous c) : IsStronglyProgressive 𝓕 (fun t ω => c (u t ω)) :=
  fun i => hc.comp_stronglyMeasurable (hu i)

theorem prog_pi {ι : Type*} [Fintype ι] {𝓕 : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ι → ℝ}
    (h : ∀ i, IsStronglyProgressive 𝓕 (fun t ω => u t ω i)) : IsStronglyProgressive 𝓕 u := by
  intro t
  let _ : MeasurableSpace (Set.Iic t × Ω) := Subtype.instMeasurableSpace.prod (𝓕 t)
  exact (measurable_pi_iff.2 fun i => (h i t).measurable).stronglyMeasurable

variable {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0}

theorem l2f_component {ι : Type*} [Fintype ι] {u : ℝ≥0 → Ω → ι → ℝ} (hu : L2F 𝓕 P T u)
    (i : ι) : L2F 𝓕 P T (fun t ω => u t ω i) := by
  rw [l2f_iff] at hu ⊢
  exact ⟨prog_comp hu.1 (continuous_apply i), hu.2.eval i⟩

theorem l2f_of_components {ι : Type*} [Fintype ι] {u : ℝ≥0 → Ω → ι → ℝ}
    (hu : ∀ i, L2F 𝓕 P T (fun t ω => u t ω i)) : L2F 𝓕 P T u := by
  rw [l2f_iff]
  refine ⟨prog_pi fun i => ((l2f_iff).1 (hu i)).1, MemLp.of_eval fun i => ((l2f_iff).1 (hu i)).2⟩

theorem l2f_add {u v : ℝ≥0 → Ω → ℝ} (hu : L2F 𝓕 P T u) (hv : L2F 𝓕 P T v) :
    L2F 𝓕 P T (fun t ω => u t ω + v t ω) := by
  rw [l2f_iff] at hu hv ⊢
  exact ⟨hu.1.add hv.1, hu.2.add hv.2⟩

theorem l2f_sub {u v : ℝ≥0 → Ω → ℝ} (hu : L2F 𝓕 P T u) (hv : L2F 𝓕 P T v) :
    L2F 𝓕 P T (fun t ω => u t ω - v t ω) := by
  rw [l2f_iff] at hu hv ⊢
  exact ⟨hu.1.sub hv.1, hu.2.sub hv.2⟩

theorem l2f_neg {u : ℝ≥0 → Ω → ℝ} (hu : L2F 𝓕 P T u) : L2F 𝓕 P T (fun t ω => - u t ω) := by
  rw [l2f_iff] at hu ⊢
  exact ⟨prog_comp hu.1 continuous_neg, hu.2.neg⟩

theorem l2f_sum {γ : Type*} (s : Finset γ) {u : γ → ℝ≥0 → Ω → ℝ}
    (hu : ∀ c, L2F 𝓕 P T (u c)) : L2F 𝓕 P T (fun t ω => ∑ c ∈ s, u c t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [l2f_iff]
    exact ⟨isStronglyProgressive_const _ _, memLp_const _⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact l2f_add (hu a) ih

theorem l2f_mul_bdd {u a : ℝ≥0 → Ω → ℝ} (hu : L2F 𝓕 P T u) (ha : IsStronglyProgressive 𝓕 a)
    {L : ℝ} (hab : ∀ s ω, |a s ω| ≤ L) : L2F 𝓕 P T (fun t ω => a t ω * u t ω) := by
  rw [l2f_iff] at hu ⊢
  refine ⟨ha.mul hu.1, hu.2.of_le_mul (c := L) ((hat_aesm ha).mul (hat_aesm hu.1)) ?_⟩
  refine Eventually.of_forall fun q => ?_
  simp only [hat, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hab _ _) (abs_nonneg _)

theorem l2f_const (c : ℝ) : L2F 𝓕 P T (fun _ _ => c) := by
  rw [l2f_iff]
  exact ⟨isStronglyProgressive_const _ _, memLp_const _⟩

theorem l2f_of_momBdd {X : ℝ≥0 → Ω → ℝ} (hX : IsStronglyProgressive 𝓕 X) (hm : MomBdd P T 2 X) :
    L2F 𝓕 P T X := by
  refine ⟨hX, ?_⟩
  rw [← lintegral_hat hX, μT, lintegral_prod _ ((hat_aesm hX).enorm.pow_const 2)]
  calc ∫⁻ s, ∫⁻ ω, ‖hat X (s, ω)‖ₑ ^ 2 ∂P ∂(volume.restrict (Set.Icc (0 : ℝ) T))
      ≤ ∫⁻ s, (⨆ t ≤ T, ∫⁻ ω, ‖X t ω‖ₑ ^ 2 ∂P) ∂(volume.restrict (Set.Icc (0 : ℝ) T)) := by
        refine setLIntegral_mono_ae ?_ ?_
        · exact measurable_const.aemeasurable
        · refine Eventually.of_forall fun s hs => ?_
          exact le_iSup₂ (f := fun t (_ : t ≤ T) => ∫⁻ ω, ‖X t ω‖ₑ ^ 2 ∂P) s.toNNReal
            (Real.toNNReal_le_iff_le_coe.mpr hs.2)
    _ < ⊤ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top hm (by simp)

theorem sq_setIntegral_le {g : ℝ → ℝ} {S : Set ℝ} (hS : volume S < ⊤)
    (hg : MemLp g 2 (volume.restrict S)) :
    (∫ s in S, g s) ^ 2 ≤ (volume S).toReal * ∫ s in S, g s ^ 2 := by
  have h1 : |∫ s in S, g s| ≤ ∫ s in S, |g s| := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm g
  have hfin : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hS⟩
  have h2 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict S) (p := 2) (q := 2)
    Real.HolderConjugate.two_two (f := fun s => |g s|) (g := fun _ => (1 : ℝ))
    (Eventually.of_forall fun s => abs_nonneg _) (Eventually.of_forall fun _ => zero_le_one)
    (by simpa [Real.norm_eq_abs] using hg.norm) (by simpa using memLp_const (1 : ℝ))
  simp only [Real.rpow_two, mul_one, one_pow, integral_const, smul_eq_mul, Measure.real,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, sq_abs] at h2
  have h3 : 0 ≤ ∫ s in S, |g s| := integral_nonneg fun _ => abs_nonneg _
  have h4 : 0 ≤ ∫ s in S, g s ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h5 : 0 ≤ (volume S).toReal := ENNReal.toReal_nonneg
  calc (∫ s in S, g s) ^ 2 = |∫ s in S, g s| ^ 2 := (sq_abs _).symm
    _ ≤ (∫ s in S, |g s|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ ≤ ((∫ s in S, g s ^ 2) ^ (1 / (2 : ℝ)) * (volume S).toReal ^ (1 / (2 : ℝ))) ^ 2 :=
        pow_le_pow_left₀ h3 h2 2
    _ = (volume S).toReal * ∫ s in S, g s ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h4,
          ← Real.rpow_mul h5]
        norm_num; ring

theorem section_aesm {E : Type*} [TopologicalSpace E] {φ : ℝ≥0 → Ω → E}
    (hφ : IsStronglyProgressive 𝓕 φ) (ω : Ω) :
    AEStronglyMeasurable (fun s : ℝ => φ s.toNNReal ω) (volume.restrict (Set.Icc (0 : ℝ) T)) := by
  refine ⟨fun s => φ (min s.toNNReal T) ω,
    (prog_restrict_sm hφ T).comp_measurable measurable_prodMk_right, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2)]

theorem ae_section_memLp {F : ℝ≥0 → Ω → ℝ} (hF : L2F 𝓕 P T F) :
    ∀ᵐ ω ∂P, MemLp (fun s : ℝ => F s.toNNReal ω) 2 (volume.restrict (Set.Icc (0 : ℝ) T)) := by
  obtain ⟨hp, hm⟩ := l2f_iff.1 hF
  have hsq : Integrable (fun q => hat F q ^ 2) (μT P T) := hm.integrable_sq
  filter_upwards [hsq.prod_left_ae] with ω hω
  exact (memLp_two_iff_integrable_sq (section_aesm hp ω)).2 hω

theorem ae_section_integrable {F : ℝ≥0 → Ω → ℝ} (hF : L2F 𝓕 P T F) :
    ∀ᵐ ω ∂P, Integrable (fun s : ℝ => F s.toNNReal ω) (volume.restrict (Set.Icc (0 : ℝ) T)) := by
  filter_upwards [ae_section_memLp hF] with ω hω
  exact hω.integrable one_le_two

theorem memLp_timeIntegral {F : ℝ≥0 → Ω → ℝ} (hF : L2F 𝓕 P T F) :
    MemLp (fun ω => ∫ s in Set.Icc (0 : ℝ) T, F s.toNNReal ω) 2 P := by
  obtain ⟨hp, hm⟩ := l2f_iff.1 hF
  have hsm : StronglyMeasurable[𝓕 T] (fun ω => ∫ s in Set.Icc (0 : ℝ) (T : ℝ), F s.toNNReal ω) :=
    (prog_integral hp).stronglyAdapted T
  have haesm : AEStronglyMeasurable (fun ω => ∫ s in Set.Icc (0 : ℝ) T, F s.toNNReal ω) P :=
    (hsm.mono (𝓕.le T)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq haesm]
  have hsq : Integrable (fun q => hat F q ^ 2) (μT P T) := hm.integrable_sq
  have hint : Integrable (fun ω => ∫ s in Set.Icc (0 : ℝ) T, hat F (s, ω) ^ 2) P :=
    hsq.integral_prod_right
  refine (hint.const_mul (T : ℝ)).mono' (haesm.pow 2) ?_
  filter_upwards [ae_section_memLp hF] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have := sq_setIntegral_le (S := Set.Icc (0 : ℝ) T) (by simp) hω
  simpa [Real.volume_Icc, hat] using this

section Gen

variable {d : ℕ} {ι : Type*} [Fintype ι]

noncomputable def Fv (A : ℝ≥0 → Ω → Matrix ι ι ℝ) (C : Fin d → ℝ≥0 → Ω → Matrix ι ι ℝ)
    (f : ℝ≥0 → Ω → ι → ℝ) (p : ℝ≥0 → Ω → ι → ℝ) (K : Fin d → ℝ≥0 → Ω → ι → ℝ) :
    ℝ≥0 → Ω → ι → ℝ :=
  fun s ω => A s ω *ᵥ p s ω + ∑ j, C j s ω *ᵥ K j s ω + f s ω

def Good (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) (p : ℝ≥0 → Ω → ι → ℝ)
    (K : Fin d → ℝ≥0 → Ω → ι → ℝ) : Prop :=
  (∀ i, L2F 𝓕 P T (fun t ω => p t ω i)) ∧ ∀ j i, L2F 𝓕 P T (fun t ω => K j t ω i)

theorem Fv_apply (A : ℝ≥0 → Ω → Matrix ι ι ℝ) (C : Fin d → ℝ≥0 → Ω → Matrix ι ι ℝ)
    (f : ℝ≥0 → Ω → ι → ℝ) (p : ℝ≥0 → Ω → ι → ℝ) (K : Fin d → ℝ≥0 → Ω → ι → ℝ)
    (s : ℝ≥0) (ω : Ω) (i : ι) :
    Fv A C f p K s ω i = (∑ i', A s ω i i' * p s ω i'
      + ∑ j, ∑ i', C j s ω i i' * K j s ω i') + f s ω i := by
  simp [Fv, Matrix.mulVec, dotProduct, Finset.sum_apply]

theorem Fv_sub (A : ℝ≥0 → Ω → Matrix ι ι ℝ) (C : Fin d → ℝ≥0 → Ω → Matrix ι ι ℝ)
    (f : ℝ≥0 → Ω → ι → ℝ) (p p' : ℝ≥0 → Ω → ι → ℝ) (K K' : Fin d → ℝ≥0 → Ω → ι → ℝ)
    (s : ℝ≥0) (ω : Ω) (i : ι) :
    Fv A C f p K s ω i - Fv A C f p' K' s ω i = ∑ i', A s ω i i' * (p s ω i' - p' s ω i')
      + ∑ j, ∑ i', C j s ω i i' * (K j s ω i' - K' j s ω i') := by
  simp only [Fv_apply, mul_sub, Finset.sum_sub_distrib]
  ring

theorem Fv_l2f {A : ℝ≥0 → Ω → Matrix ι ι ℝ} {C : Fin d → ℝ≥0 → Ω → Matrix ι ι ℝ}
    {f : ℝ≥0 → Ω → ι → ℝ} {L : ℝ}
    (hA : ∀ i i', IsStronglyProgressive 𝓕 (fun s ω => A s ω i i'))
    (hC : ∀ j i i', IsStronglyProgressive 𝓕 (fun s ω => C j s ω i i'))
    (hAb : ∀ s ω i i', |A s ω i i'| ≤ L) (hCb : ∀ j s ω i i', |C j s ω i i'| ≤ L)
    (hf : L2F 𝓕 P T f) {p : ℝ≥0 → Ω → ι → ℝ} {K : Fin d → ℝ≥0 → Ω → ι → ℝ}
    (hg : Good 𝓕 P T p K) (i : ι) : L2F 𝓕 P T (fun s ω => Fv A C f p K s ω i) := by
  have e : (fun s ω => Fv A C f p K s ω i) = fun s ω => (∑ i', A s ω i i' * p s ω i'
      + ∑ j, ∑ i', C j s ω i i' * K j s ω i') + f s ω i := by
    funext s ω; rw [Fv_apply]
  rw [e]
  refine l2f_add (l2f_add ?_ ?_) (l2f_component hf i)
  · exact l2f_sum Finset.univ (u := fun i' s ω => A s ω i i' * p s ω i')
      fun i' => l2f_mul_bdd (hg.1 i') (hA i i') (fun s ω => hAb s ω i i')
  · refine l2f_sum Finset.univ (u := fun j s ω => ∑ i', C j s ω i i' * K j s ω i') fun j => ?_
    exact l2f_sum Finset.univ (u := fun i' s ω => C j s ω i i' * K j s ω i')
      fun i' => l2f_mul_bdd (hg.2 j i') (hC j i i') (fun s ω => hCb j s ω i i')

noncomputable def Mc (d : ℕ) (ι : Type*) [Fintype ι] (L : ℝ) : ℝ :=
  2 * (1 + d) * (Fintype.card ι : ℝ) ^ 2 * L ^ 2

theorem Mc_nonneg (L : ℝ) : 0 ≤ Mc d ι L := by unfold Mc; positivity

theorem gen_bound (a : ι → ι → ℝ) (c : Fin d → ι → ι → ℝ) (L : ℝ) (ha : ∀ i i', |a i i'| ≤ L)
    (hc : ∀ j i i', |c j i i'| ≤ L) (x : ι → ℝ) (y : Fin d → ι → ℝ) :
    ∑ i, (∑ i', a i i' * x i' + ∑ j, ∑ i', c j i i' * y j i') ^ 2 ≤
      Mc d ι L * (∑ i, x i ^ 2 + ∑ j, ∑ i, y j i ^ 2) := by
  set X := ∑ i, x i ^ 2
  set Y := ∑ j, ∑ i, y j i ^ 2
  set N : ℝ := (Fintype.card ι : ℝ)
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hY : 0 ≤ Y := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : ∀ z : ℝ, |z| ≤ L → z ^ 2 ≤ L ^ 2 := fun z hz => sq_le_sq.2 (hz.trans (le_abs_self L))
  have hrow : ∀ (b : ι → ℝ) (z : ι → ℝ), (∀ i', |b i'| ≤ L) →
      (∑ i', b i' * z i') ^ 2 ≤ (N * L ^ 2) * ∑ i', z i' ^ 2 := by
    intro b z hb
    calc (∑ i', b i' * z i') ^ 2 ≤ (∑ i', b i' ^ 2) * ∑ i', z i' ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (N * L ^ 2) * ∑ i', z i' ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          calc ∑ i', b i' ^ 2 ≤ ∑ _i' : ι, L ^ 2 := Finset.sum_le_sum fun i' _ => hsq _ (hb i')
            _ = N * L ^ 2 := by simp [N]
  have hper : ∀ i, (∑ i', a i i' * x i' + ∑ j, ∑ i', c j i i' * y j i') ^ 2 ≤
      2 * (N * L ^ 2) * X + 2 * d * (N * L ^ 2) * Y := by
    intro i
    have h1 := hrow (a i) x (ha i)
    have h2 : (∑ j, ∑ i', c j i i' * y j i') ^ 2 ≤ d * ((N * L ^ 2) * Y) := by
      calc (∑ j, ∑ i', c j i i' * y j i') ^ 2
          = (∑ j : Fin d, 1 * ∑ i', c j i i' * y j i') ^ 2 := by simp
        _ ≤ (∑ _j : Fin d, (1 : ℝ) ^ 2) * ∑ j, (∑ i', c j i i' * y j i') ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ d * ∑ j, (N * L ^ 2) * ∑ i', y j i' ^ 2 := by
          simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hrow _ _ (hc j i))
            (by positivity)
        _ = d * ((N * L ^ 2) * Y) := by rw [← Finset.mul_sum]
    have h3 : ∀ u v : ℝ, (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := fun u v => by
      nlinarith [sq_nonneg (u - v)]
    nlinarith [h3 (∑ i', a i i' * x i') (∑ j, ∑ i', c j i i' * y j i')]
  calc _ ≤ ∑ _i : ι, (2 * (N * L ^ 2) * X + 2 * d * (N * L ^ 2) * Y) :=
        Finset.sum_le_sum fun i _ => hper i
    _ = N * (2 * (N * L ^ 2) * X + 2 * d * (N * L ^ 2) * Y) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ Mc d ι L * (X + Y) := by
        unfold Mc
        have hN : 0 ≤ N := by positivity
        have hL : 0 ≤ L ^ 2 := sq_nonneg _
        have hd : (0 : ℝ) ≤ d := by positivity
        nlinarith [mul_nonneg (mul_nonneg hN hN) (mul_nonneg hL hX),
          mul_nonneg (mul_nonneg hN hN) (mul_nonneg hL hY),
          mul_nonneg (mul_nonneg (mul_nonneg hN hN) hL) (mul_nonneg hd hX)]

end Gen

section Brown

variable {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ} {ι : Type*} [Fintype ι]

private theorem bsde_itoAdd (hB : IsStdBrownian P B) {T : ℝ≥0} {j : Fin d}
    {H H' J J' : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H J)
    (hJ' : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H' J') :
    IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j)
      (fun s ω => H s ω + H' s ω) (fun t ω => J t ω + J' t ω) :=
  ito_add_B hB hJ hJ'

theorem scalar_step (hB : IsStdBrownian P B) (ξi : Ω → ℝ)
    (hξm : StronglyMeasurable[brownianFiltration hB T] ξi) (hξ : MemLp ξi 2 P)
    {F : ℝ≥0 → Ω → ℝ} (hF : L2F (brownianFiltration hB) P T F) :
    ∃ (K J : Fin d → ℝ≥0 → Ω → ℝ) (c : ℝ),
      (∀ j, IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) (K j) (J j)) ∧
      (∀ j, IsStronglyProgressive (brownianFiltration hB) (J j)) ∧
      ∀ᵐ ω ∂P, ξi ω = c + ∑ j, J j T ω - ∫ s in Set.Icc (0 : ℝ) T, F s.toNNReal ω := by
  set η : Ω → ℝ := fun ω => ξi ω + ∫ s in Set.Icc (0 : ℝ) T, F s.toNNReal ω with hη_def
  have hηm : StronglyMeasurable[brownianFiltration hB T] η :=
    hξm.add ((prog_integral hF.1).stronglyAdapted T)
  have hη : MemLp η 2 P := hξ.add (memLp_timeIntegral hF)
  obtain ⟨K, J0, hJ0, hrep⟩ := mrt_nat hB η hηm hη
  have hex : ∀ j, ∃ J, IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) (K j) J ∧
      IsStronglyProgressive (brownianFiltration hB) J := fun j => ito_exists hB j (hJ0 j).1
  choose J hJ hJp using hex
  refine ⟨K, J, ∫ ω, η ω ∂P, hJ, hJp, ?_⟩
  have hT : ∀ j, J j T =ᵐ[P] J0 j T := fun j =>
    ito_unique_ae hB (hJ j) (hJ0 j) (Eventually.of_forall fun _ => rfl) T le_rfl
  have hall : ∀ᵐ ω ∂P, ∀ j, J j T ω = J0 j T ω := ae_all_iff.2 hT
  filter_upwards [hrep, hall] with ω h1 h2
  have h1' : ξi ω + ∫ s in Set.Icc (0 : ℝ) T, F s.toNNReal ω
      = (∫ ω', η ω' ∂P) + ∑ j, J0 j T ω := h1
  rw [Finset.sum_congr rfl fun j _ => h2 j]
  linarith

def GSpec (hB : IsStdBrownian P B) (T : ℝ≥0) (ξ : Ω → ι → ℝ) (A : ℝ≥0 → Ω → Matrix ι ι ℝ)
    (C : Fin d → ℝ≥0 → Ω → Matrix ι ι ℝ) (f : ℝ≥0 → Ω → ι → ℝ) (p : ℝ≥0 → Ω → ι → ℝ)
    (K : Fin d → ℝ≥0 → Ω → ι → ℝ) (pt : ℝ≥0 → Ω → ι → ℝ) (Kt : Fin d → ℝ≥0 → Ω → ι → ℝ) :
    Prop :=
  ∃ (J : ι → Fin d → ℝ≥0 → Ω → ℝ) (c : ι → ℝ),
    (∀ i j, IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j)
      (fun s ω => Kt j s ω i) (J i j)) ∧
    (∀ i j, IsStronglyProgressive (brownianFiltration hB) (J i j)) ∧
    (∀ t ω i, pt t ω i = c i + ∑ j, J i j t ω
      - ∫ s in Set.Icc (0 : ℝ) t, Fv A C f p K s.toNNReal ω i) ∧
    (∀ i, ∀ᵐ ω ∂P, ξ ω i = c i + ∑ j, J i j T ω
      - ∫ s in Set.Icc (0 : ℝ) T, Fv A C f p K s.toNNReal ω i) ∧
    (∀ i, IsSemimart (brownianFiltration hB) P T B (fun t ω => pt t ω i) (fun _ => c i)
      (fun s ω => - Fv A C f p K s ω i) (fun j s ω => Kt j s ω i)) ∧
    (∀ i, (fun ω => pt T ω i) =ᵐ[P] fun ω => ξ ω i)

variable {ξ : Ω → ι → ℝ} {A : ℝ≥0 → Ω → Matrix ι ι ℝ} {C : Fin d → ℝ≥0 → Ω → Matrix ι ι ℝ}
  {f : ℝ≥0 → Ω → ι → ℝ} {L : ℝ}

theorem gamma_exists (hB : IsStdBrownian P B)
    (hξm : ∀ i, StronglyMeasurable[brownianFiltration hB T] (fun ω => ξ ω i))
    (hξ : ∀ i, MemLp (fun ω => ξ ω i) 2 P)
    (hA : ∀ i i', IsStronglyProgressive (brownianFiltration hB) (fun s ω => A s ω i i'))
    (hC : ∀ j i i', IsStronglyProgressive (brownianFiltration hB) (fun s ω => C j s ω i i'))
    (hAb : ∀ s ω i i', |A s ω i i'| ≤ L) (hCb : ∀ j s ω i i', |C j s ω i i'| ≤ L)
    (hf : L2F (brownianFiltration hB) P T f) {p : ℝ≥0 → Ω → ι → ℝ}
    {K : Fin d → ℝ≥0 → Ω → ι → ℝ} (hg : Good (brownianFiltration hB) P T p K) :
    ∃ pt Kt, Good (brownianFiltration hB) P T pt Kt ∧ GSpec hB T ξ A C f p K pt Kt := by
  have hF := Fv_l2f hA hC hAb hCb hf hg
  have hst := fun i => scalar_step hB (fun ω => ξ ω i) (hξm i) (hξ i) (hF i)
  choose Kc Jc c hJc hJcp hrep using hst
  have hprog : ∀ i, IsStronglyProgressive (brownianFiltration hB) (fun t ω => c i
      + ∑ j, Jc i j t ω - ∫ s in Set.Icc (0 : ℝ) t, Fv A C f p K s.toNNReal ω i) := fun i =>
    ((isStronglyProgressive_const _ _).add
      (IsStronglyProgressive.finsetSum (U := fun j => Jc i j) fun j _ => hJcp i j)).sub
      (prog_integral (hF i).1)
  have hsm : ∀ i, IsSemimart (brownianFiltration hB) P T B (fun t ω => c i + ∑ j, Jc i j t ω
      - ∫ s in Set.Icc (0 : ℝ) t, Fv A C f p K s.toNNReal ω i) (fun _ => c i)
      (fun s ω => - Fv A C f p K s ω i) (fun j s ω => Kc i j s ω) := by
    intro i
    refine ⟨hprog i, memLp_const _, l2f_neg (hF i), fun j => (hJc i j).1, Jc i, hJc i, ?_⟩
    intro t _
    refine Eventually.of_forall fun ω => ?_
    simp only [integral_neg]
    ring
  refine ⟨fun t ω i => c i + ∑ j, Jc i j t ω
      - ∫ s in Set.Icc (0 : ℝ) t, Fv A C f p K s.toNNReal ω i,
    fun j s ω i => Kc i j s ω,
    ⟨fun i => l2f_of_momBdd (hprog i) (semimart_momBdd2 hB (hsm i)), fun j i => (hJc i j).1⟩,
    Jc, c, hJc, hJcp, fun t ω i => rfl, hrep, hsm, fun i => ?_⟩
  filter_upwards [hrep i] with ω hω
  exact hω.symm

end Brown

noncomputable def wt (β : ℝ) (q : ℝ × Ω) : ℝ := Real.exp (β * (q.1.toNNReal : ℝ))

theorem wt_pos (β : ℝ) (q : ℝ × Ω) : 0 < wt β q := Real.exp_pos _

theorem one_le_wt {β : ℝ} (hβ : 0 ≤ β) (q : ℝ × Ω) : 1 ≤ wt β q :=
  Real.one_le_exp (mul_nonneg hβ (NNReal.coe_nonneg _))

theorem int_wt (β : ℝ) {g : ℝ × Ω → ℝ} (hg : Integrable g (μT P T)) :
    Integrable (fun q => wt β q * g q) (μT P T) := by
  refine hg.bdd_mul (c := Real.exp (|β| * T)) ?_ ?_
  · exact (Measurable.aestronglyMeasurable (by unfold wt; fun_prop))
  · filter_upwards [ae_memT P T] with q hq
    rw [Real.norm_eq_abs, abs_of_pos (wt_pos _ _)]
    unfold wt
    refine Real.exp_le_exp.2 ?_
    have h1 : ((q.1.toNNReal : ℝ≥0) : ℝ) ≤ T := by
      rw [Real.coe_toNNReal _ hq.1]; exact hq.2
    have h2 : (0 : ℝ) ≤ q.1.toNNReal := NNReal.coe_nonneg _
    calc β * (q.1.toNNReal : ℝ) ≤ |β| * (q.1.toNNReal : ℝ) :=
          mul_le_mul_of_nonneg_right (le_abs_self β) h2
      _ ≤ |β| * T := mul_le_mul_of_nonneg_left h1 (abs_nonneg β)

theorem int_mul {u v : ℝ≥0 → Ω → ℝ} (hu : L2F 𝓕 P T u) (hv : L2F 𝓕 P T v) :
    Integrable (fun q : ℝ × Ω => u q.1.toNNReal q.2 * v q.1.toNNReal q.2) (μT P T) :=
  (l2f_iff.1 hu).2.integrable_mul (l2f_iff.1 hv).2

theorem int_sq {u : ℝ≥0 → Ω → ℝ} (hu : L2F 𝓕 P T u) :
    Integrable (fun q : ℝ × Ω => u q.1.toNNReal q.2 ^ 2) (μT P T) :=
  (l2f_iff.1 hu).2.integrable_sq

section Brown2

variable {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ} {ι : Type*} [Fintype ι]

theorem energy (hB : IsStdBrownian P B) {X : ℝ≥0 → Ω → ℝ} {X0 : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ}
    {γ : Fin d → ℝ≥0 → Ω → ℝ} (hX : IsSemimart (brownianFiltration hB) P T B X X0 a γ)
    (hT : X T =ᵐ[P] 0) (β : ℝ) :
    ∫ ω, ∫ s in Set.Icc (0 : ℝ) T, Real.exp (β * (s.toNNReal : ℝ)) *
      (β * X s.toNNReal ω ^ 2 + ∑ j, γ j s.toNNReal ω ^ 2
        + 2 * a s.toNNReal ω * X s.toNNReal ω) ∂volume ∂P ≤ 0 := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s => Real.exp (β * s)) (β * Real.exp (β * s)) s := by
    intro s
    have := ((hasDerivAt_id s).const_mul β).exp
    simp only [id_eq, mul_one] at this
    convert this using 1
    ring
  have hφ := semimart_det_mul hB hX (fun s => Real.exp (β * s)) (fun s => β * Real.exp (β * s))
    hd (by fun_prop)
  have hE := semimart_expect_mul hB hφ hX (le_refl T)
  beta_reduce at hE
  have h0 : ∫ ω, (Real.exp (β * (T : ℝ)) * X T ω) * X T ω ∂P = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hT] with ω hω
    simp [hω]
  have hX0 : 0 ≤ ∫ ω, (Real.exp (β * 0) * X0 ω) * X0 ω ∂P :=
    integral_nonneg fun ω => by
      simp only [mul_zero, Real.exp_zero, one_mul]; exact mul_self_nonneg _
  have heq : ∀ (s : ℝ) (ω : Ω),
      (Real.exp (β * (s.toNNReal : ℝ)) * X s.toNNReal ω) * a s.toNNReal ω
        + (β * Real.exp (β * (s.toNNReal : ℝ)) * X s.toNNReal ω
          + Real.exp (β * (s.toNNReal : ℝ)) * a s.toNNReal ω) * X s.toNNReal ω
        + ∑ j, (Real.exp (β * (s.toNNReal : ℝ)) * γ j s.toNNReal ω) * γ j s.toNNReal ω
      = Real.exp (β * (s.toNNReal : ℝ)) * (β * X s.toNNReal ω ^ 2 + ∑ j, γ j s.toNNReal ω ^ 2
        + 2 * a s.toNNReal ω * X s.toNNReal ω) := by
    intro s ω
    have : ∑ j, (Real.exp (β * (s.toNNReal : ℝ)) * γ j s.toNNReal ω) * γ j s.toNNReal ω
        = Real.exp (β * (s.toNNReal : ℝ)) * ∑ j, γ j s.toNNReal ω ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]; ring
  simp_rw [heq] at hE
  linarith

theorem energy_prod (hB : IsStdBrownian P B) {X : ℝ≥0 → Ω → ℝ} {X0 : Ω → ℝ}
    {a : ℝ≥0 → Ω → ℝ} {γ : Fin d → ℝ≥0 → Ω → ℝ}
    (hX : IsSemimart (brownianFiltration hB) P T B X X0 a γ) (hT : X T =ᵐ[P] 0) (β : ℝ) :
    ∫ q, wt β q * (β * X q.1.toNNReal q.2 ^ 2 + ∑ j, γ j q.1.toNNReal q.2 ^ 2
        + 2 * a q.1.toNNReal q.2 * X q.1.toNNReal q.2) ∂(μT P T) ≤ 0 ∧
    Integrable (fun q => wt β q * (β * X q.1.toNNReal q.2 ^ 2 + ∑ j, γ j q.1.toNNReal q.2 ^ 2
        + 2 * a q.1.toNNReal q.2 * X q.1.toNNReal q.2)) (μT P T) := by
  have hXl : L2F (brownianFiltration hB) P T X := l2f_of_momBdd hX.1 (semimart_momBdd2 hB hX)
  have hal := hX.2.2.1
  have hγl := hX.2.2.2.1
  have hint : Integrable (fun q => wt β q * (β * X q.1.toNNReal q.2 ^ 2
      + ∑ j, γ j q.1.toNNReal q.2 ^ 2 + 2 * a q.1.toNNReal q.2 * X q.1.toNNReal q.2))
      (μT P T) := by
    refine int_wt β (((int_sq hXl).const_mul β).add
      (integrable_finsetSum _ fun j _ => int_sq (hγl j)) |>.add ?_)
    exact ((int_mul hal hXl).const_mul 2).congr (Eventually.of_forall fun q => by simp [mul_assoc])
  refine ⟨?_, hint⟩
  rw [μT, integral_prod_symm _ hint]
  exact energy hB hX hT β

theorem young_component (hB : IsStdBrownian P B) {X : ℝ≥0 → Ω → ℝ} {X0 : Ω → ℝ}
    {a : ℝ≥0 → Ω → ℝ} {γ : Fin d → ℝ≥0 → Ω → ℝ}
    (hX : IsSemimart (brownianFiltration hB) P T B X X0 a γ) (hT : X T =ᵐ[P] 0) {β : ℝ}
    (hβ : 0 < β) :
    ∫ q, wt β q * ((β / 2) * X q.1.toNNReal q.2 ^ 2 + ∑ j, γ j q.1.toNNReal q.2 ^ 2) ∂(μT P T)
      ≤ (2 / β) * ∫ q, wt β q * a q.1.toNNReal q.2 ^ 2 ∂(μT P T) := by
  obtain ⟨he, hint⟩ := energy_prod hB hX hT β
  have hXl : L2F (brownianFiltration hB) P T X := l2f_of_momBdd hX.1 (semimart_momBdd2 hB hX)
  have ha2 : Integrable (fun q => wt β q * a q.1.toNNReal q.2 ^ 2) (μT P T) :=
    int_wt β (int_sq hX.2.2.1)
  have hl : Integrable (fun q => wt β q * ((β / 2) * X q.1.toNNReal q.2 ^ 2
      + ∑ j, γ j q.1.toNNReal q.2 ^ 2)) (μT P T) :=
    int_wt β (((int_sq hXl).const_mul (β / 2)).add
      (integrable_finsetSum _ fun j _ => int_sq (hX.2.2.2.1 j)))
  calc _ ≤ ∫ q, (wt β q * (β * X q.1.toNNReal q.2 ^ 2 + ∑ j, γ j q.1.toNNReal q.2 ^ 2
        + 2 * a q.1.toNNReal q.2 * X q.1.toNNReal q.2)
        + (2 / β) * (wt β q * a q.1.toNNReal q.2 ^ 2)) ∂(μT P T) := by
        refine integral_mono hl (hint.add (ha2.const_mul _)) fun q => ?_
        have hw := wt_pos β q
        set x := X q.1.toNNReal q.2
        set y := a q.1.toNNReal q.2
        have key : 0 ≤ (β / 2) * x ^ 2 + 2 * y * x + (2 / β) * y ^ 2 := by
          have : (β / 2) * x ^ 2 + 2 * y * x + (2 / β) * y ^ 2 = (β * x + 2 * y) ^ 2 / (2 * β) := by
            field_simp; ring
          rw [this]; positivity
        nlinarith [mul_nonneg hw.le key]
    _ = ∫ q, wt β q * (β * X q.1.toNNReal q.2 ^ 2 + ∑ j, γ j q.1.toNNReal q.2 ^ 2
        + 2 * a q.1.toNNReal q.2 * X q.1.toNNReal q.2) ∂(μT P T)
        + (2 / β) * ∫ q, wt β q * a q.1.toNNReal q.2 ^ 2 ∂(μT P T) := by
        rw [integral_add hint (ha2.const_mul _), integral_const_mul]
    _ ≤ _ := by linarith

end Brown2

theorem eLpNorm_two_sqB {α : Type*} [MeasurableSpace α] {μ : Measure α} (g : α → ℝ) :
    eLpNorm g 2 μ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem ofReal_integral_sqB {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg : MemLp g 2 μ) : ENNReal.ofReal (∫ x, g x ^ 2 ∂μ) = eLpNorm g 2 μ ^ 2 := by
  rw [ofReal_integral_eq_lintegral_ofReal hg.integrable_sq (Eventually.of_forall fun x => by
    positivity), eLpNorm_two_sqB]
  congr 1; funext x
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

section Contr

variable {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ} {ι : Type*} [Fintype ι]
  {ξ : Ω → ι → ℝ} {A : ℝ≥0 → Ω → Matrix ι ι ℝ} {C : Fin d → ℝ≥0 → Ω → Matrix ι ι ℝ}
  {f : ℝ≥0 → Ω → ι → ℝ} {L : ℝ}

noncomputable def Nw (P : Measure Ω) (T : ℝ≥0) (β : ℝ) (p : ℝ≥0 → Ω → ι → ℝ)
    (K : Fin d → ℝ≥0 → Ω → ι → ℝ) : ℝ :=
  ∫ q, wt β q * (∑ i, p q.1.toNNReal q.2 i ^ 2 + ∑ j, ∑ i, K j q.1.toNNReal q.2 i ^ 2) ∂(μT P T)

def Dp (p p' : ℝ≥0 → Ω → ι → ℝ) : ℝ≥0 → Ω → ι → ℝ := fun t ω i => p t ω i - p' t ω i

def DK (K K' : Fin d → ℝ≥0 → Ω → ι → ℝ) : Fin d → ℝ≥0 → Ω → ι → ℝ :=
  fun j t ω i => K j t ω i - K' j t ω i

theorem Good_sub {p p' : ℝ≥0 → Ω → ι → ℝ} {K K' : Fin d → ℝ≥0 → Ω → ι → ℝ}
    (hg : Good 𝓕 P T p K) (hg' : Good 𝓕 P T p' K') : Good 𝓕 P T (Dp p p') (DK K K') :=
  ⟨fun i => l2f_sub (hg.1 i) (hg'.1 i), fun j i => l2f_sub (hg.2 j i) (hg'.2 j i)⟩

theorem Nw_integrable (β : ℝ) {p : ℝ≥0 → Ω → ι → ℝ} {K : Fin d → ℝ≥0 → Ω → ι → ℝ}
    (hg : Good 𝓕 P T p K) :
    Integrable (fun q => wt β q * (∑ i, p q.1.toNNReal q.2 i ^ 2
      + ∑ j, ∑ i, K j q.1.toNNReal q.2 i ^ 2)) (μT P T) :=
  int_wt β ((integrable_finsetSum _ fun i _ => int_sq (hg.1 i)).add
    (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => int_sq (hg.2 j i)))

theorem Nw_nonneg (β : ℝ) (p : ℝ≥0 → Ω → ι → ℝ) (K : Fin d → ℝ≥0 → Ω → ι → ℝ) :
    0 ≤ Nw P T β p K :=
  integral_nonneg fun q => mul_nonneg (wt_pos β q).le (by positivity)

theorem contraction (hB : IsStdBrownian P B)
    (hAb : ∀ s ω i i', |A s ω i i'| ≤ L) (hCb : ∀ j s ω i i', |C j s ω i i'| ≤ L)
    {p p' pt pt' : ℝ≥0 → Ω → ι → ℝ} {K K' Kt Kt' : Fin d → ℝ≥0 → Ω → ι → ℝ}
    (hg : Good (brownianFiltration hB) P T p K) (hg' : Good (brownianFiltration hB) P T p' K')
    (hs : GSpec hB T ξ A C f p K pt Kt) (hs' : GSpec hB T ξ A C f p' K' pt' Kt') :
    Nw P T (8 * Mc d ι L + 2) (Dp pt pt') (DK Kt Kt')
      ≤ (1 / 4) * Nw P T (8 * Mc d ι L + 2) (Dp p p') (DK K K') := by
  set β := 8 * Mc d ι L + 2 with hβdef
  have hM := Mc_nonneg (d := d) (ι := ι) L
  have hβ : 0 < β := by linarith
  have hb2 : (1 : ℝ) ≤ β / 2 := by linarith
  obtain ⟨J, c, -, -, -, -, hsemi, hterm⟩ := hs
  obtain ⟨J', c', -, -, -, -, hsemi', hterm'⟩ := hs'
  have hX := fun i => semimart_add hB (hsemi i) (hsemi' i) (-1)
  have hXT : ∀ i, (fun t ω => pt t ω i + -1 * pt' t ω i) T =ᵐ[P] 0 := fun i => by
    filter_upwards [hterm i, hterm' i] with ω h1 h2
    simp only [Pi.zero_apply]
    rw [h1, h2]; ring
  have hY := fun i => young_component hB (hX i) (hXT i) hβ
  have hXl : ∀ i, L2F (brownianFiltration hB) P T (fun t ω => pt t ω i + -1 * pt' t ω i) :=
    fun i => l2f_of_momBdd (hX i).1 (semimart_momBdd2 hB (hX i))
  have hγl : ∀ i j, L2F (brownianFiltration hB) P T
      (fun s ω => Kt j s ω i + -1 * Kt' j s ω i) := fun i j => (hX i).2.2.2.1 j
  have hal : ∀ i, L2F (brownianFiltration hB) P T
      (fun s ω => -Fv A C f p K s ω i + -1 * -Fv A C f p' K' s ω i) := fun i => (hX i).2.2.1
  have hgo : Good (brownianFiltration hB) P T pt Kt :=
    ⟨fun i => l2f_of_momBdd (hsemi i).1 (semimart_momBdd2 hB (hsemi i)),
      fun j i => (hsemi i).2.2.2.1 j⟩
  have hgo' : Good (brownianFiltration hB) P T pt' Kt' :=
    ⟨fun i => l2f_of_momBdd (hsemi' i).1 (semimart_momBdd2 hB (hsemi' i)),
      fun j i => (hsemi' i).2.2.2.1 j⟩
  have hL : ∀ i, Integrable (fun q => wt β q * ((β / 2) *
      (pt q.1.toNNReal q.2 i + -1 * pt' q.1.toNNReal q.2 i) ^ 2
      + ∑ j, (Kt j q.1.toNNReal q.2 i + -1 * Kt' j q.1.toNNReal q.2 i) ^ 2)) (μT P T) :=
    fun i => int_wt β (((int_sq (hXl i)).const_mul _).add
      (integrable_finsetSum _ fun j _ => int_sq (hγl i j)))
  have hR : ∀ i, Integrable (fun q => wt β q *
      (-Fv A C f p K q.1.toNNReal q.2 i + -1 * -Fv A C f p' K' q.1.toNNReal q.2 i) ^ 2)
      (μT P T) := fun i => int_wt β (int_sq (hal i))
  have hfin : 2 / β * Mc d ι L ≤ 1 / 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hβ]; linarith
  calc Nw P T β (Dp pt pt') (DK Kt Kt')
      ≤ ∫ q, ∑ i, wt β q * ((β / 2) *
          (pt q.1.toNNReal q.2 i + -1 * pt' q.1.toNNReal q.2 i) ^ 2
          + ∑ j, (Kt j q.1.toNNReal q.2 i + -1 * Kt' j q.1.toNNReal q.2 i) ^ 2) ∂(μT P T) := by
        refine integral_mono (Nw_integrable β (Good_sub hgo hgo'))
          (integrable_finsetSum _ fun i _ => hL i) fun q => ?_
        have hw := (wt_pos β q).le
        dsimp only
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ hw
        have hc : ∑ j, ∑ i, DK Kt Kt' j q.1.toNNReal q.2 i ^ 2
            = ∑ i, ∑ j, DK Kt Kt' j q.1.toNNReal q.2 i ^ 2 := Finset.sum_comm
        rw [hc, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have e1 : pt q.1.toNNReal q.2 i + -1 * pt' q.1.toNNReal q.2 i
            = Dp pt pt' q.1.toNNReal q.2 i := by simp only [Dp]; ring
        have e2 : ∀ j, Kt j q.1.toNNReal q.2 i + -1 * Kt' j q.1.toNNReal q.2 i
            = DK Kt Kt' j q.1.toNNReal q.2 i := fun j => by simp only [DK]; ring
        simp only [e1, e2]
        nlinarith [mul_le_mul_of_nonneg_right hb2 (sq_nonneg (Dp pt pt' q.1.toNNReal q.2 i))]
    _ = ∑ i, ∫ q, wt β q * ((β / 2) *
          (pt q.1.toNNReal q.2 i + -1 * pt' q.1.toNNReal q.2 i) ^ 2
          + ∑ j, (Kt j q.1.toNNReal q.2 i + -1 * Kt' j q.1.toNNReal q.2 i) ^ 2) ∂(μT P T) :=
        integral_finset_sum _ fun i _ => hL i
    _ ≤ ∑ i, (2 / β) * ∫ q, wt β q *
          (-Fv A C f p K q.1.toNNReal q.2 i + -1 * -Fv A C f p' K' q.1.toNNReal q.2 i) ^ 2
          ∂(μT P T) := Finset.sum_le_sum fun i _ => hY i
    _ = (2 / β) * ∫ q, ∑ i, wt β q *
          (-Fv A C f p K q.1.toNNReal q.2 i + -1 * -Fv A C f p' K' q.1.toNNReal q.2 i) ^ 2
          ∂(μT P T) := by
        rw [integral_finset_sum _ fun i _ => hR i, Finset.mul_sum]
    _ ≤ (2 / β) * ∫ q, Mc d ι L * (wt β q * (∑ i, Dp p p' q.1.toNNReal q.2 i ^ 2
          + ∑ j, ∑ i, DK K K' j q.1.toNNReal q.2 i ^ 2)) ∂(μT P T) := by
        refine mul_le_mul_of_nonneg_left (integral_mono
          (integrable_finsetSum _ fun i _ => hR i)
          ((Nw_integrable β (Good_sub hg hg')).const_mul _) fun q => ?_) (by positivity)
        have hw := (wt_pos β q).le
        dsimp only
        rw [← Finset.mul_sum]
        have e3 : Mc d ι L * (wt β q * (∑ i, Dp p p' q.1.toNNReal q.2 i ^ 2
            + ∑ j, ∑ i, DK K K' j q.1.toNNReal q.2 i ^ 2)) = wt β q * (Mc d ι L *
            (∑ i, Dp p p' q.1.toNNReal q.2 i ^ 2
            + ∑ j, ∑ i, DK K K' j q.1.toNNReal q.2 i ^ 2)) := by ring
        rw [e3]
        refine mul_le_mul_of_nonneg_left ?_ hw
        have e : ∀ i, (-Fv A C f p K q.1.toNNReal q.2 i + -1 * -Fv A C f p' K' q.1.toNNReal q.2 i)
            = -(Fv A C f p K q.1.toNNReal q.2 i - Fv A C f p' K' q.1.toNNReal q.2 i) :=
          fun i => by ring
        simp only [e, neg_sq, Fv_sub]
        exact gen_bound (A q.1.toNNReal q.2) (fun j => C j q.1.toNNReal q.2) L
          (hAb _ _) (fun j => hCb j _ _) (Dp p p' q.1.toNNReal q.2)
          (fun j => DK K K' j q.1.toNNReal q.2)
    _ = (2 / β * Mc d ι L) * Nw P T β (Dp p p') (DK K K') := by
        rw [integral_const_mul, Nw]; ring
    _ ≤ (1 / 4) * Nw P T β (Dp p p') (DK K K') :=
        mul_le_mul_of_nonneg_right hfin (Nw_nonneg _ _ _)

theorem comp_le_Nw {β : ℝ} (hβ : 0 ≤ β) {p : ℝ≥0 → Ω → ι → ℝ} {K : Fin d → ℝ≥0 → Ω → ι → ℝ}
    (hg : Good 𝓕 P T p K) {u : ℝ≥0 → Ω → ℝ} (hu : L2F 𝓕 P T u)
    (hle : ∀ q : ℝ × Ω, u q.1.toNNReal q.2 ^ 2 ≤
      ∑ i, p q.1.toNNReal q.2 i ^ 2 + ∑ j, ∑ i, K j q.1.toNNReal q.2 i ^ 2) :
    eLpNorm (hat u) 2 (μT P T) ≤ ENNReal.ofReal (Real.sqrt (Nw P T β p K)) := by
  have hm : MemLp (hat u) 2 (μT P T) := (l2f_iff.1 hu).2
  have h1 : ENNReal.ofReal (∫ q, hat u q ^ 2 ∂(μT P T)) = eLpNorm (hat u) 2 (μT P T) ^ 2 :=
    ofReal_integral_sqB hm
  have h2 : ∫ q, hat u q ^ 2 ∂(μT P T) ≤ Nw P T β p K := by
    refine integral_mono hm.integrable_sq (Nw_integrable β hg) fun q => ?_
    have hS : 0 ≤ ∑ i, p q.1.toNNReal q.2 i ^ 2 + ∑ j, ∑ i, K j q.1.toNNReal q.2 i ^ 2 := by
      positivity
    have := hle q
    have hw := one_le_wt hβ q
    simp only [hat]
    nlinarith
  have hne : eLpNorm (hat u) 2 (μT P T) ≠ ⊤ := hm.2.ne
  rw [← ENNReal.ofReal_toReal hne]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : (eLpNorm (hat u) 2 (μT P T)).toReal ^ 2 ≤ Nw P T β p K := by
    rw [← ENNReal.toReal_pow, ← h1, ENNReal.toReal_ofReal (integral_nonneg fun q => sq_nonneg _)]
    exact h2
  exact (le_abs_self _).trans (Real.abs_le_sqrt h3)

theorem comp_p_le (p : ℝ≥0 → Ω → ι → ℝ) (K : Fin d → ℝ≥0 → Ω → ι → ℝ) (i : ι) (q : ℝ × Ω) :
    p q.1.toNNReal q.2 i ^ 2 ≤
      ∑ i, p q.1.toNNReal q.2 i ^ 2 + ∑ j, ∑ i, K j q.1.toNNReal q.2 i ^ 2 := by
  have h1 : p q.1.toNNReal q.2 i ^ 2 ≤ ∑ i, p q.1.toNNReal q.2 i ^ 2 :=
    Finset.single_le_sum (f := fun i => p q.1.toNNReal q.2 i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : 0 ≤ ∑ j, ∑ i, K j q.1.toNNReal q.2 i ^ 2 := by positivity
  linarith

theorem comp_K_le (p : ℝ≥0 → Ω → ι → ℝ) (K : Fin d → ℝ≥0 → Ω → ι → ℝ) (j : Fin d) (i : ι)
    (q : ℝ × Ω) :
    K j q.1.toNNReal q.2 i ^ 2 ≤
      ∑ i, p q.1.toNNReal q.2 i ^ 2 + ∑ j, ∑ i, K j q.1.toNNReal q.2 i ^ 2 := by
  have h1 : K j q.1.toNNReal q.2 i ^ 2 ≤ ∑ i, K j q.1.toNNReal q.2 i ^ 2 :=
    Finset.single_le_sum (f := fun i => K j q.1.toNNReal q.2 i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : ∑ i, K j q.1.toNNReal q.2 i ^ 2 ≤ ∑ j, ∑ i, K j q.1.toNNReal q.2 i ^ 2 :=
    Finset.single_le_sum (f := fun j => ∑ i, K j q.1.toNNReal q.2 i ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ j)
  have h3 : 0 ≤ ∑ i, p q.1.toNNReal q.2 i ^ 2 := by positivity
  linarith

theorem Nw_le {β : ℝ} {p : ℝ≥0 → Ω → ι → ℝ} {K : Fin d → ℝ≥0 → Ω → ι → ℝ}
    (hg : Good 𝓕 P T p K) :
    Nw P T β p K ≤ Real.exp (|β| * T) * (∑ i, ∫ q, p q.1.toNNReal q.2 i ^ 2 ∂(μT P T)
      + ∑ j, ∑ i, ∫ q, K j q.1.toNNReal q.2 i ^ 2 ∂(μT P T)) := by
  have hi1 := fun i => int_sq (hg.1 i)
  have hi2 := fun j i => int_sq (hg.2 j i)
  have hS : Integrable (fun q : ℝ × Ω => ∑ i, p q.1.toNNReal q.2 i ^ 2
      + ∑ j, ∑ i, K j q.1.toNNReal q.2 i ^ 2) (μT P T) :=
    (integrable_finsetSum _ fun i _ => hi1 i).add
      (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => hi2 j i)
  calc Nw P T β p K ≤ ∫ q, Real.exp (|β| * T) * (∑ i, p q.1.toNNReal q.2 i ^ 2
      + ∑ j, ∑ i, K j q.1.toNNReal q.2 i ^ 2) ∂(μT P T) := by
        refine integral_mono_ae (Nw_integrable β hg) (hS.const_mul _) ?_
        filter_upwards [ae_memT P T] with q hq
        have hS0 : 0 ≤ ∑ i, p q.1.toNNReal q.2 i ^ 2 + ∑ j, ∑ i, K j q.1.toNNReal q.2 i ^ 2 := by
          positivity
        refine mul_le_mul_of_nonneg_right ?_ hS0
        unfold wt
        refine Real.exp_le_exp.2 ?_
        have h1 : ((q.1.toNNReal : ℝ≥0) : ℝ) ≤ T := by
          rw [Real.coe_toNNReal _ hq.1]; exact hq.2
        have h2 : (0 : ℝ) ≤ q.1.toNNReal := NNReal.coe_nonneg _
        calc β * (q.1.toNNReal : ℝ) ≤ |β| * (q.1.toNNReal : ℝ) :=
              mul_le_mul_of_nonneg_right (le_abs_self β) h2
          _ ≤ |β| * T := mul_le_mul_of_nonneg_left h1 (abs_nonneg β)
    _ = _ := by
        rw [integral_const_mul, integral_add (integrable_finsetSum _ fun i _ => hi1 i)
          (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => hi2 j i),
          integral_finset_sum _ fun i _ => hi1 i]
        congr 2
        rw [integral_finset_sum _ fun j _ => integrable_finsetSum _ fun i _ => hi2 j i]
        exact Finset.sum_congr rfl fun j _ => integral_finset_sum _ fun i _ => hi2 j i

end Contr

theorem prog_L2_limitB (K : ℕ → ℝ≥0 → Ω → ℝ) (hK : ∀ n, L2F 𝓕 P T (K n))
    (hcau : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ n ≥ N, ∀ m ≥ N,
      eLpNorm (hat (K n) - hat (K m)) 2 (μT P T) < ε) :
    ∃ L, L2F 𝓕 P T L ∧
      Tendsto (fun n => eLpNorm (hat (K n) - hat L) 2 (μT P T)) atTop (𝓝 0) := by
  choose M hM using fun N : ℕ => hcau ((1 / 2 : ℝ≥0∞) ^ N) (by simp [ENNReal.pow_pos])
  let φ : ℕ → ℕ := fun N => N + ∑ i ∈ Finset.range (N + 1), M i
  have hφM : ∀ N, M N ≤ φ N := fun N =>
    le_add_left (Finset.single_le_sum (f := M) (fun _ _ => Nat.zero_le _)
      (Finset.self_mem_range_succ N))
  have hφmono : Monotone φ := by
    intro a b hab
    exact Nat.add_le_add hab (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega)))
  have hφge : ∀ N, N ≤ φ N := fun N => Nat.le_add_right _ _
  let f : ℕ → ℝ × Ω → ℝ := fun k => hat (K (φ k))
  have hf : ∀ k, AEStronglyMeasurable (f k) (μT P T) := fun k => hat_aesm (hK _).1
  have hB : ∑' i, (1 / 2 : ℝ≥0∞) ^ i ≠ ∞ := by
    rw [ENNReal.tsum_geometric]; norm_num
  have hcau' : ∀ N n m : ℕ, N ≤ n → N ≤ m →
      eLpNorm (f n - f m) 2 (μT P T) < (1 / 2 : ℝ≥0∞) ^ N := fun N n m hn hm =>
    hM N (φ n) ((hφM N).trans (hφmono hn)) (φ m) ((hφM N).trans (hφmono hm))
  have hae := Lp.ae_tendsto_of_cauchy_eLpNorm hf (by norm_num : (1 : ℝ≥0∞) ≤ 2) hB hcau'
  let L : ℝ≥0 → Ω → ℝ := fun s ω => limUnder atTop (fun k => K (φ k) s ω)
  have hLprog : IsStronglyProgressive 𝓕 L := fun i => by
    let _ : MeasurableSpace (Set.Iic i × Ω) := Subtype.instMeasurableSpace.prod (𝓕 i)
    exact StronglyMeasurable.limUnder (fun k => (hK (φ k)).1 i)
  have hlim : ∀ᵐ q ∂(μT P T), Tendsto (fun k => f k q) atTop (𝓝 (hat L q)) := by
    filter_upwards [hae] with q hq
    obtain ⟨l, hl⟩ := hq
    have : hat L q = l := hl.limUnder_eq
    rw [this]; exact hl
  have hsub := Lp.cauchy_tendsto_of_tendsto hf (hat L) hB hcau' hlim
  have hLm : AEStronglyMeasurable (hat L) (μT P T) := hat_aesm hLprog
  refine ⟨L, l2f_iff.2 ⟨hLprog, hLm, ?_⟩, ?_⟩
  · obtain ⟨k, hk⟩ := (ENNReal.tendsto_atTop_zero.1 hsub) 1 one_pos
    have h1 := hk k le_rfl
    have h2 : hat L = (hat L - f k) + f k := by abel
    rw [h2]
    refine lt_of_le_of_lt (eLpNorm_add_le (hLm.sub (hf k)) (hf k) (by norm_num)) ?_
    refine ENNReal.add_lt_top.2 ⟨?_, (l2f_iff.1 (hK _)).2.2⟩
    rw [eLpNorm_sub_comm]; exact lt_of_le_of_lt h1 ENNReal.one_lt_top
  · rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    set ε' := min ε 1 with hε'
    have hε'pos : 0 < ε' := lt_min hε one_pos
    obtain ⟨N0, hN0⟩ := hcau (ε' / 2) (ENNReal.half_pos hε'pos.ne')
    obtain ⟨k0, hk0⟩ := (ENNReal.tendsto_atTop_zero.1 hsub) (ε' / 2) (ENNReal.half_pos hε'pos.ne')
    refine ⟨N0, fun n hn => ?_⟩
    have hk : k0 + N0 ≥ k0 := Nat.le_add_right _ _
    have hφk : φ (k0 + N0) ≥ N0 := (Nat.le_add_left N0 k0).trans (hφge _)
    have hm1 : AEStronglyMeasurable (hat (K n)) (μT P T) := hat_aesm (hK n).1
    calc eLpNorm (hat (K n) - hat L) 2 (μT P T)
        = eLpNorm ((hat (K n) - f (k0 + N0)) + (f (k0 + N0) - hat L)) 2 (μT P T) := by
          congr 1; abel
      _ ≤ eLpNorm (hat (K n) - f (k0 + N0)) 2 (μT P T)
            + eLpNorm (f (k0 + N0) - hat L) 2 (μT P T) :=
          eLpNorm_add_le (hm1.sub (hf _)) ((hf _).sub hLm) (by norm_num)
      _ ≤ ε' / 2 + ε' / 2 := add_le_add (hN0 n hn _ hφk).le (hk0 _ hk)
      _ = ε' := ENNReal.add_halves _
      _ ≤ ε := min_le_left _ _

theorem limit_of_geom {u : ℕ → ℝ≥0 → Ω → ℝ} (hu : ∀ n, L2F 𝓕 P T (u n)) (Cc : ℝ≥0∞)
    (hC : Cc ≠ ⊤)
    (h : ∀ n, eLpNorm (hat (u (n + 1)) - hat (u n)) 2 (μT P T) ≤ Cc * 2⁻¹ ^ n) :
    ∃ Lim, L2F 𝓕 P T Lim ∧
      Tendsto (fun n => eLpNorm (hat (u n) - hat Lim) 2 (μT P T)) atTop (𝓝 0) := by
  have hm : ∀ n, MemLp (hat (u n)) 2 (μT P T) := fun n => (l2f_iff.1 (hu n)).2
  let v : ℕ → Lp ℝ 2 (μT P T) := fun n => (hm n).toLp _
  have hv : CauchySeq v := by
    refine cauchySeq_of_edist_le_geometric 2⁻¹ Cc (by simp) hC fun n => ?_
    simp only [v]
    rw [Lp.edist_toLp_toLp, eLpNorm_sub_comm]
    exact h n
  refine prog_L2_limitB u hu fun ε hε => ?_
  obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 hv ε hε
  refine ⟨N, fun n hn m hm' => ?_⟩
  have := hN n hn m hm'
  simp only [v] at this
  rwa [Lp.edist_toLp_toLp] at this

theorem tendsto_int_sq {u : ℕ → ℝ≥0 → Ω → ℝ} {Lim : ℝ≥0 → Ω → ℝ} (hu : ∀ n, L2F 𝓕 P T (u n))
    (hL : L2F 𝓕 P T Lim)
    (h : Tendsto (fun n => eLpNorm (hat (u n) - hat Lim) 2 (μT P T)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ q, (Lim q.1.toNNReal q.2 - u n q.1.toNNReal q.2) ^ 2 ∂(μT P T))
      atTop (𝓝 0) := by
  have e : ∀ n, ∫ q, (Lim q.1.toNNReal q.2 - u n q.1.toNNReal q.2) ^ 2 ∂(μT P T)
      = (eLpNorm (hat (u n) - hat Lim) 2 (μT P T) ^ 2).toReal := by
    intro n
    have hm : MemLp (hat (fun t ω => Lim t ω - u n t ω)) 2 (μT P T) :=
      (l2f_iff.1 (l2f_sub hL (hu n))).2
    have h1 := ofReal_integral_sqB hm
    rw [eLpNorm_sub_comm]
    change _ = (eLpNorm (hat (fun t ω => Lim t ω - u n t ω)) 2 (μT P T) ^ 2).toReal
    rw [← h1, ENNReal.toReal_ofReal (integral_nonneg fun q => sq_nonneg _)]
    rfl
  simp_rw [e]
  have h2 : Tendsto (fun n => eLpNorm (hat (u n) - hat Lim) 2 (μT P T) ^ 2)
      atTop (𝓝 0) := by
    have := ((ENNReal.continuous_pow 2).tendsto 0).comp h
    rw [show (0 : ℝ≥0∞) ^ 2 = 0 by norm_num] at this
    exact this
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
  rw [ENNReal.toReal_zero] at this
  exact this

theorem hat_sub (a b : ℝ≥0 → Ω → ℝ) : hat a - hat b = hat (fun t ω => a t ω - b t ω) := rfl

theorem ae_eq_of_approx {a b : ℝ≥0 → Ω → ℝ} (ha : L2F 𝓕 P T a) (hb : L2F 𝓕 P T b)
    {x : ℕ → ℝ≥0 → Ω → ℝ} (hx : ∀ n, L2F 𝓕 P T (x n)) {r : ℕ → ℝ≥0∞}
    (hr : Tendsto r atTop (𝓝 0))
    (h1 : ∀ n, eLpNorm (hat a - hat (x n)) 2 (μT P T) ≤ r n)
    (h2 : Tendsto (fun n => eLpNorm (hat (x n) - hat b) 2 (μT P T)) atTop (𝓝 0)) :
    ∀ᵐ q ∂(μT P T), a q.1.toNNReal q.2 = b q.1.toNNReal q.2 := by
  have hsum : Tendsto (fun n => r n + eLpNorm (hat (x n) - hat b) 2 (μT P T))
      atTop (𝓝 0) := by
    rw [← add_zero (0 : ℝ≥0∞)]; exact hr.add h2
  have hX : eLpNorm (hat a - hat b) 2 (μT P T) ≤ 0 := by
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds hsum fun n => ?_
    calc eLpNorm (hat a - hat b) 2 (μT P T)
        = eLpNorm ((hat a - hat (x n)) + (hat (x n) - hat b)) 2
            (μT P T) := by rw [sub_add_sub_cancel]
      _ ≤ eLpNorm (hat a - hat (x n)) 2 (μT P T)
          + eLpNorm (hat (x n) - hat b) 2 (μT P T) :=
          eLpNorm_add_le ((hat_aesm ha.1).sub (hat_aesm (hx n).1))
            ((hat_aesm (hx n).1).sub (hat_aesm hb.1)) one_le_two
      _ ≤ _ := add_le_add (h1 n) le_rfl
  have hz := nonpos_iff_eq_zero.1 hX
  have h0 := (eLpNorm_eq_zero_iff ((hat_aesm ha.1).sub (hat_aesm hb.1)) two_ne_zero).1 hz
  filter_upwards [h0] with q hq
  have hq' : a q.1.toNNReal q.2 - b q.1.toNNReal q.2 = 0 := hq
  linarith

section Main

variable {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ} {ι : Type*} [Fintype ι]
  {ξ : Ω → ι → ℝ} {A : ℝ≥0 → Ω → Matrix ι ι ℝ} {C : Fin d → ℝ≥0 → Ω → Matrix ι ι ℝ}
  {f : ℝ≥0 → Ω → ι → ℝ} {L : ℝ}

theorem picard_limit (hB : IsStdBrownian P B)
    (hAb : ∀ s ω i i', |A s ω i i'| ≤ L) (hCb : ∀ j s ω i i', |C j s ω i i'| ≤ L)
    (Z : ℕ → (ℝ≥0 → Ω → ι → ℝ) × (Fin d → ℝ≥0 → Ω → ι → ℝ))
    (hZg : ∀ n, Good (brownianFiltration hB) P T (Z n).1 (Z n).2)
    (hspec : ∀ n, GSpec hB T ξ A C f (Z n).1 (Z n).2 (Z (n + 1)).1 (Z (n + 1)).2) :
    ∃ (ps : ℝ≥0 → Ω → ι → ℝ) (Ks : Fin d → ℝ≥0 → Ω → ι → ℝ),
      Good (brownianFiltration hB) P T ps Ks ∧
      (∀ i, Tendsto (fun n => eLpNorm (hat (fun t ω => (Z n).1 t ω i)
        - hat (fun t ω => ps t ω i)) 2 (μT P T)) atTop (𝓝 0)) ∧
      (∀ j i, Tendsto (fun n => eLpNorm (hat (fun t ω => (Z n).2 j t ω i)
        - hat (fun t ω => Ks j t ω i)) 2 (μT P T)) atTop (𝓝 0)) := by
  set β : ℝ := 8 * Mc d ι L + 2 with hβdef
  have hM := Mc_nonneg (d := d) (ι := ι) L
  have hβ0 : 0 ≤ β := by linarith
  obtain ⟨e, he_def⟩ : ∃ e : ℕ → ℝ, ∀ n,
      e n = Nw P T β (Dp (Z (n + 1)).1 (Z n).1) (DK (Z (n + 1)).2 (Z n).2) := ⟨_, fun n => rfl⟩
  have he : ∀ n, e (n + 1) ≤ (1 / 4) * e n := fun n => by
    rw [he_def, he_def]
    exact contraction hB hAb hCb (hZg (n + 1)) (hZg n) (hspec (n + 1)) (hspec n)
  have hgeom : ∀ n, e n ≤ (1 / 4) ^ n * e 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc e (n + 1) ≤ 1 / 4 * e n := he n
        _ ≤ 1 / 4 * ((1 / 4) ^ n * e 0) := by gcongr
        _ = (1 / 4) ^ (n + 1) * e 0 := by ring
  have he0 : 0 ≤ e 0 := by rw [he_def]; exact Nw_nonneg _ _ _
  have hsq : ∀ n, ENNReal.ofReal (Real.sqrt (e n)) ≤
      ENNReal.ofReal (Real.sqrt (e 0)) * 2⁻¹ ^ n := by
    intro n
    have h4 : ((1 : ℝ) / 4) ^ n = ((1 / 2) ^ n) ^ 2 := by
      rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
    calc ENNReal.ofReal (Real.sqrt (e n)) ≤ ENNReal.ofReal (Real.sqrt (e 0) * (1 / 2) ^ n) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc Real.sqrt (e n) ≤ Real.sqrt ((1 / 4) ^ n * e 0) := Real.sqrt_le_sqrt (hgeom n)
            _ = Real.sqrt (e 0) * (1 / 2) ^ n := by
              rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_comm]
      _ = ENNReal.ofReal (Real.sqrt (e 0)) * 2⁻¹ ^ n := by
          rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_pow (by norm_num),
            one_div, ENNReal.ofReal_inv_of_pos two_pos]
          simp
  have hcp : ∀ n i, eLpNorm (hat (fun t ω => (Z (n + 1)).1 t ω i)
      - hat (fun t ω => (Z n).1 t ω i)) 2 (μT P T)
      ≤ ENNReal.ofReal (Real.sqrt (e 0)) * 2⁻¹ ^ n := by
    intro n i
    refine le_trans ?_ (hsq n)
    rw [he_def, hat_sub]
    exact comp_le_Nw hβ0 (Good_sub (hZg (n + 1)) (hZg n))
      (l2f_sub ((hZg (n + 1)).1 i) ((hZg n).1 i))
      (fun q => comp_p_le (Dp (Z (n + 1)).1 (Z n).1) (DK (Z (n + 1)).2 (Z n).2) i q)
  have hcK : ∀ n j i, eLpNorm (hat (fun t ω => (Z (n + 1)).2 j t ω i)
      - hat (fun t ω => (Z n).2 j t ω i)) 2 (μT P T)
      ≤ ENNReal.ofReal (Real.sqrt (e 0)) * 2⁻¹ ^ n := by
    intro n j i
    refine le_trans ?_ (hsq n)
    rw [he_def, hat_sub]
    exact comp_le_Nw hβ0 (Good_sub (hZg (n + 1)) (hZg n))
      (l2f_sub ((hZg (n + 1)).2 j i) ((hZg n).2 j i))
      (fun q => comp_K_le (Dp (Z (n + 1)).1 (Z n).1) (DK (Z (n + 1)).2 (Z n).2) j i q)
  have hlp := fun i => limit_of_geom (fun n => (hZg n).1 i) _ ENNReal.ofReal_ne_top
    (fun n => hcp n i)
  have hlK := fun j i => limit_of_geom (fun n => (hZg n).2 j i) _ ENNReal.ofReal_ne_top
    (fun n => hcK n j i)
  choose Lp hLp hLpt using hlp
  choose LK hLK hLKt using hlK
  exact ⟨fun t ω i => Lp i t ω, fun j t ω i => LK j i t ω, ⟨hLp, fun j i => hLK j i⟩, hLpt, hLKt⟩

theorem nu_int_p (Z : ℕ → (ℝ≥0 → Ω → ι → ℝ) × (Fin d → ℝ≥0 → Ω → ι → ℝ))
    (hZg : ∀ n, Good 𝓕 P T (Z n).1 (Z n).2)
    {ps : ℝ≥0 → Ω → ι → ℝ} {Ks : Fin d → ℝ≥0 → Ω → ι → ℝ} (hgs : Good 𝓕 P T ps Ks)
    (hpt : ∀ i, Tendsto (fun n => eLpNorm (hat (fun t ω => (Z n).1 t ω i)
        - hat (fun t ω => ps t ω i)) 2 (μT P T)) atTop (𝓝 0)) (i : ι) :
    Tendsto (fun n => ∫ q, Dp ps (Z n).1 q.1.toNNReal q.2 i ^ 2 ∂(μT P T)) atTop (𝓝 0) :=
  tendsto_int_sq (fun n => (hZg n).1 i) (hgs.1 i) (hpt i)

theorem nu_int_K (Z : ℕ → (ℝ≥0 → Ω → ι → ℝ) × (Fin d → ℝ≥0 → Ω → ι → ℝ))
    (hZg : ∀ n, Good 𝓕 P T (Z n).1 (Z n).2)
    {ps : ℝ≥0 → Ω → ι → ℝ} {Ks : Fin d → ℝ≥0 → Ω → ι → ℝ} (hgs : Good 𝓕 P T ps Ks)
    (hKt : ∀ j i, Tendsto (fun n => eLpNorm (hat (fun t ω => (Z n).2 j t ω i)
        - hat (fun t ω => Ks j t ω i)) 2 (μT P T)) atTop (𝓝 0)) (j : Fin d) (i : ι) :
    Tendsto (fun n => ∫ q, DK Ks (Z n).2 j q.1.toNNReal q.2 i ^ 2 ∂(μT P T)) atTop (𝓝 0) :=
  tendsto_int_sq (fun n => (hZg n).2 j i) (hgs.2 j i) (hKt j i)

theorem nu_tendsto (β : ℝ) (Z : ℕ → (ℝ≥0 → Ω → ι → ℝ) × (Fin d → ℝ≥0 → Ω → ι → ℝ))
    (hZg : ∀ n, Good 𝓕 P T (Z n).1 (Z n).2)
    {ps : ℝ≥0 → Ω → ι → ℝ} {Ks : Fin d → ℝ≥0 → Ω → ι → ℝ} (hgs : Good 𝓕 P T ps Ks)
    (hpt : ∀ i, Tendsto (fun n => eLpNorm (hat (fun t ω => (Z n).1 t ω i)
        - hat (fun t ω => ps t ω i)) 2 (μT P T)) atTop (𝓝 0))
    (hKt : ∀ j i, Tendsto (fun n => eLpNorm (hat (fun t ω => (Z n).2 j t ω i)
        - hat (fun t ω => Ks j t ω i)) 2 (μT P T)) atTop (𝓝 0)) :
    Tendsto (fun n => ENNReal.ofReal (Real.sqrt
      (Nw P T β (Dp ps (Z n).1) (DK Ks (Z n).2)))) atTop (𝓝 0) := by
  have hip := nu_int_p Z hZg hgs hpt
  have hiK := nu_int_K Z hZg hgs hKt
  have h1 : Tendsto (fun n => ∑ i, ∫ q, Dp ps (Z n).1 q.1.toNNReal q.2 i ^ 2 ∂(μT P T))
      atTop (𝓝 0) := by
    have := tendsto_finset_sum (Finset.univ : Finset ι) fun i _ => hip i
    rwa [Finset.sum_const_zero] at this
  have h2 : Tendsto (fun n => ∑ j, ∑ i, ∫ q, DK Ks (Z n).2 j q.1.toNNReal q.2 i ^ 2 ∂(μT P T))
      atTop (𝓝 0) := by
    have h2' : ∀ j, Tendsto (fun n => ∑ i, ∫ q, DK Ks (Z n).2 j q.1.toNNReal q.2 i ^ 2
        ∂(μT P T)) atTop (𝓝 0) := fun j => by
      have := tendsto_finset_sum (Finset.univ : Finset ι) fun i _ => hiK j i
      rwa [Finset.sum_const_zero] at this
    have := tendsto_finset_sum (Finset.univ : Finset (Fin d)) fun j _ => h2' j
    rwa [Finset.sum_const_zero] at this
  have h3 := (h1.add h2).const_mul (Real.exp (|β| * T))
  rw [add_zero, mul_zero] at h3
  have hν : Tendsto (fun n => Nw P T β (Dp ps (Z n).1) (DK Ks (Z n).2)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
      (fun n => Nw_nonneg _ _ _) (fun n => Nw_le (Good_sub hgs (hZg n)))
  have h := ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto 0).comp hν)
  rw [Real.sqrt_zero, ENNReal.ofReal_zero] at h
  exact h

theorem fixed_point_eq (hB : IsStdBrownian P B)
    (hAb : ∀ s ω i i', |A s ω i i'| ≤ L) (hCb : ∀ j s ω i i', |C j s ω i i'| ≤ L)
    (Z : ℕ → (ℝ≥0 → Ω → ι → ℝ) × (Fin d → ℝ≥0 → Ω → ι → ℝ))
    (hZg : ∀ n, Good (brownianFiltration hB) P T (Z n).1 (Z n).2)
    (hspec : ∀ n, GSpec hB T ξ A C f (Z n).1 (Z n).2 (Z (n + 1)).1 (Z (n + 1)).2)
    {ps : ℝ≥0 → Ω → ι → ℝ} {Ks : Fin d → ℝ≥0 → Ω → ι → ℝ}
    (hgs : Good (brownianFiltration hB) P T ps Ks)
    (hpt : ∀ i, Tendsto (fun n => eLpNorm (hat (fun t ω => (Z n).1 t ω i)
        - hat (fun t ω => ps t ω i)) 2 (μT P T)) atTop (𝓝 0))
    (hKt : ∀ j i, Tendsto (fun n => eLpNorm (hat (fun t ω => (Z n).2 j t ω i)
        - hat (fun t ω => Ks j t ω i)) 2 (μT P T)) atTop (𝓝 0))
    {pt : ℝ≥0 → Ω → ι → ℝ} {Kt : Fin d → ℝ≥0 → Ω → ι → ℝ}
    (hWg : Good (brownianFiltration hB) P T pt Kt) (hWs : GSpec hB T ξ A C f ps Ks pt Kt) :
    (∀ i, ∀ᵐ q ∂(μT P T), pt q.1.toNNReal q.2 i = ps q.1.toNNReal q.2 i) ∧
    (∀ j i, ∀ᵐ q ∂(μT P T), Kt j q.1.toNNReal q.2 i = Ks j q.1.toNNReal q.2 i) := by
  have hM := Mc_nonneg (d := d) (ι := ι) L
  have hβ0 : 0 ≤ 8 * Mc d ι L + 2 := by linarith
  have hr := nu_tendsto (8 * Mc d ι L + 2) Z hZg hgs hpt hKt
  have hnn : ∀ n, 0 ≤ Nw P T (8 * Mc d ι L + 2) (Dp ps (Z n).1) (DK Ks (Z n).2) :=
    fun n => Nw_nonneg _ _ _
  have hcontr : ∀ n, Nw P T (8 * Mc d ι L + 2) (Dp pt (Z (n + 1)).1) (DK Kt (Z (n + 1)).2)
      ≤ Nw P T (8 * Mc d ι L + 2) (Dp ps (Z n).1) (DK Ks (Z n).2) := fun n =>
    (contraction hB hAb hCb hgs (hZg n) hWs (hspec n)).trans (by linarith [hnn n])
  have hbound : ∀ n, ENNReal.ofReal (Real.sqrt (Nw P T (8 * Mc d ι L + 2)
      (Dp pt (Z (n + 1)).1) (DK Kt (Z (n + 1)).2))) ≤ ENNReal.ofReal (Real.sqrt
      (Nw P T (8 * Mc d ι L + 2) (Dp ps (Z n).1) (DK Ks (Z n).2))) := fun n =>
    ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hcontr n))
  have hg1 : ∀ n, Good (brownianFiltration hB) P T (Dp pt (Z (n + 1)).1) (DK Kt (Z (n + 1)).2) :=
    fun n => Good_sub hWg (hZg (n + 1))
  refine ⟨fun i => ?_, fun j i => ?_⟩
  · refine ae_eq_of_approx (hWg.1 i) (hgs.1 i) (fun n => (hZg (n + 1)).1 i) hr (fun n => ?_)
      ((hpt i).comp (tendsto_add_atTop_nat 1))
    rw [hat_sub]
    exact (comp_le_Nw hβ0 (hg1 n) ((hg1 n).1 i)
      (fun q => comp_p_le (Dp pt (Z (n + 1)).1) (DK Kt (Z (n + 1)).2) i q)).trans (hbound n)
  · refine ae_eq_of_approx (hWg.2 j i) (hgs.2 j i) (fun n => (hZg (n + 1)).2 j i) hr
      (fun n => ?_) ((hKt j i).comp (tendsto_add_atTop_nat 1))
    rw [hat_sub]
    exact (comp_le_Nw hβ0 (hg1 n) ((hg1 n).2 j i)
      (fun q => comp_K_le (Dp pt (Z (n + 1)).1) (DK Kt (Z (n + 1)).2) j i q)).trans (hbound n)

theorem assemble (hB : IsStdBrownian P B)
    (hA : ∀ i i', IsStronglyProgressive (brownianFiltration hB) (fun s ω => A s ω i i'))
    (hC : ∀ j i i', IsStronglyProgressive (brownianFiltration hB) (fun s ω => C j s ω i i'))
    (hAb : ∀ s ω i i', |A s ω i i'| ≤ L) (hCb : ∀ j s ω i i', |C j s ω i i'| ≤ L)
    (hf : L2F (brownianFiltration hB) P T f)
    {ps : ℝ≥0 → Ω → ι → ℝ} {Ks : Fin d → ℝ≥0 → Ω → ι → ℝ}
    (hgs : Good (brownianFiltration hB) P T ps Ks)
    {pt : ℝ≥0 → Ω → ι → ℝ} {Kt : Fin d → ℝ≥0 → Ω → ι → ℝ}
    (hWg : Good (brownianFiltration hB) P T pt Kt) (hWs : GSpec hB T ξ A C f ps Ks pt Kt)
    (hfp : ∀ i, ∀ᵐ q ∂(μT P T), pt q.1.toNNReal q.2 i = ps q.1.toNNReal q.2 i)
    (hfK : ∀ j i, ∀ᵐ q ∂(μT P T), Kt j q.1.toNNReal q.2 i = Ks j q.1.toNNReal q.2 i) :
    SolvesBSDE (brownianFiltration hB) P T B ξ
      (fun s ω p' K' => A s ω *ᵥ p' + ∑ j, C j s ω *ᵥ K' j + f s ω) pt Kt := by
  obtain ⟨J, c, hJ, -, hfor, hrep, -, -⟩ := hWs
  refine ⟨l2f_of_components hWg.1, fun j => l2f_of_components fun i => hWg.2 j i,
    J, hJ, ?_⟩
  intro t ht
  have hFs := Fv_l2f hA hC hAb hCb hf hgs
  have hFw := Fv_l2f hA hC hAb hCb hf hWg
  have hgen : ∀ᵐ q ∂(μT P T), ∀ i,
      Fv A C f pt Kt q.1.toNNReal q.2 i = Fv A C f ps Ks q.1.toNNReal q.2 i := by
    filter_upwards [ae_all_iff.2 hfp, ae_all_iff.2 fun j => ae_all_iff.2 (hfK j)] with q hq1 hq2 i
    rw [Fv_apply, Fv_apply]
    simp only [hq1, hq2]
  have hsec : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ∀ i,
      Fv A C f pt Kt s.toNNReal ω i = Fv A C f ps Ks s.toNNReal ω i := by
    have h := (Measure.measurePreserving_swap (μ := P)
      (ν := volume.restrict (Set.Icc (0 : ℝ) T))).quasiMeasurePreserving.ae hgen
    exact Measure.ae_ae_of_ae_prod h
  have ht0 : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
  have htT : (t : ℝ) ≤ T := NNReal.coe_le_coe.2 ht
  have hsub : Set.Icc (t : ℝ) T ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ht0 le_rfl
  filter_upwards [hsec, ae_all_iff.2 fun i => ae_section_integrable (hFs i),
    ae_all_iff.2 fun i => ae_section_integrable (hFw i), ae_all_iff.2 hrep]
    with ω hω hIs hIw hξr
  have hIv : Integrable (fun s : ℝ => Fv A C f pt Kt s.toNNReal ω)
      (volume.restrict (Set.Icc (t : ℝ) T)) :=
    Integrable.of_eval fun i => IntegrableOn.mono_set (hIw i) hsub
  refine ⟨hIv, fun i => ?_⟩
  have hev : (∫ s in Set.Icc (t : ℝ) T, Fv A C f pt Kt s.toNNReal ω) i
      = ∫ s in Set.Icc (t : ℝ) T, Fv A C f pt Kt s.toNNReal ω i :=
    eval_integral (fun i => IntegrableOn.mono_set (hIw i) hsub) i
  have hcongr : ∫ s in Set.Icc (t : ℝ) T, Fv A C f pt Kt s.toNNReal ω i
      = ∫ s in Set.Icc (t : ℝ) T, Fv A C f ps Ks s.toNNReal ω i := by
    refine integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub ?_)
    filter_upwards [hω] with s hs
    exact hs i
  have hsplit : ∫ s in Set.Icc (0 : ℝ) T, Fv A C f ps Ks s.toNNReal ω i
      = (∫ s in Set.Icc (0 : ℝ) t, Fv A C f ps Ks s.toNNReal ω i)
        + ∫ s in Set.Icc (t : ℝ) T, Fv A C f ps Ks s.toNNReal ω i := by
    have hI : IntegrableOn (fun s : ℝ => Fv A C f ps Ks s.toNNReal ω i) (Set.Icc 0 T) := hIs i
    have hT0 : (0 : ℝ) ≤ T := ht0.trans htT
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT0,
      ← intervalIntegral.integral_of_le ht0, ← intervalIntegral.integral_of_le htT]
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht0).2
        (hI.mono_set (Set.Icc_subset_Icc le_rfl htT)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le htT).2 (hI.mono_set hsub))).symm
  have hf1 := hfor t ω i
  have hf2 := hξr i
  show pt t ω i = ξ ω i + (∫ s in Set.Icc (t : ℝ) T, Fv A C f pt Kt s.toNNReal ω) i
    - ∑ j, (J i j T ω - J i j t ω)
  rw [Finset.sum_sub_distrib, hev, hcongr]
  linarith

theorem main (hB : IsStdBrownian P B) (ξ : Ω → ι → ℝ)
    (hξm : ∀ i, StronglyMeasurable[brownianFiltration hB T] (fun ω => ξ ω i))
    (hξ : ∀ i, MemLp (fun ω => ξ ω i) 2 P)
    (A : ℝ≥0 → Ω → Matrix ι ι ℝ) (C : Fin d → ℝ≥0 → Ω → Matrix ι ι ℝ) (L : ℝ)
    (hA : ∀ i i', IsStronglyProgressive (brownianFiltration hB) (fun s ω => A s ω i i'))
    (hC : ∀ j i i', IsStronglyProgressive (brownianFiltration hB) (fun s ω => C j s ω i i'))
    (hAb : ∀ s ω i i', |A s ω i i'| ≤ L) (hCb : ∀ j s ω i i', |C j s ω i i'| ≤ L)
    (f : ℝ≥0 → Ω → ι → ℝ) (hf : L2F (brownianFiltration hB) P T f) :
    ∃ p K, SolvesBSDE (brownianFiltration hB) P T B ξ
      (fun s ω p' K' => A s ω *ᵥ p' + ∑ j, C j s ω *ᵥ K' j + f s ω) p K := by
  classical
  have hΓ : ∀ Z : (ℝ≥0 → Ω → ι → ℝ) × (Fin d → ℝ≥0 → Ω → ι → ℝ),
      ∃ W : (ℝ≥0 → Ω → ι → ℝ) × (Fin d → ℝ≥0 → Ω → ι → ℝ),
      Good (brownianFiltration hB) P T Z.1 Z.2 →
        Good (brownianFiltration hB) P T W.1 W.2 ∧ GSpec hB T ξ A C f Z.1 Z.2 W.1 W.2 := by
    intro Z
    by_cases hZ : Good (brownianFiltration hB) P T Z.1 Z.2
    · obtain ⟨pt, Kt, h1, h2⟩ := gamma_exists hB hξm hξ hA hC hAb hCb hf hZ
      exact ⟨(pt, Kt), fun _ => ⟨h1, h2⟩⟩
    · exact ⟨Z, fun h => absurd h hZ⟩
  choose Γ hΓ using hΓ
  obtain ⟨Z, hZ0, hZs⟩ : ∃ Z : ℕ → (ℝ≥0 → Ω → ι → ℝ) × (Fin d → ℝ≥0 → Ω → ι → ℝ),
      Z 0 = (fun _ _ _ => 0, fun _ _ _ _ => 0) ∧ ∀ n, Z (n + 1) = Γ (Z n) :=
    ⟨fun n => Γ^[n] (fun _ _ _ => 0, fun _ _ _ _ => 0), rfl,
      fun n => Function.iterate_succ_apply' Γ n _⟩
  have hZg : ∀ n, Good (brownianFiltration hB) P T (Z n).1 (Z n).2 := by
    intro n
    induction n with
    | zero => rw [hZ0]; exact ⟨fun i => l2f_const 0, fun j i => l2f_const 0⟩
    | succ n ih => rw [hZs]; exact (hΓ _ ih).1
  have hspec : ∀ n, GSpec hB T ξ A C f (Z n).1 (Z n).2 (Z (n + 1)).1 (Z (n + 1)).2 := by
    intro n; rw [hZs n]; exact (hΓ _ (hZg n)).2
  obtain ⟨ps, Ks, hgs, hpt, hKt⟩ := picard_limit hB hAb hCb Z hZg hspec
  obtain ⟨pt, Kt, hWg, hWs⟩ : ∃ (pt : ℝ≥0 → Ω → ι → ℝ) (Kt : Fin d → ℝ≥0 → Ω → ι → ℝ),
      Good (brownianFiltration hB) P T pt Kt ∧ GSpec hB T ξ A C f ps Ks pt Kt :=
    ⟨_, _, hΓ (ps, Ks) hgs⟩
  obtain ⟨hfp, hfK⟩ := fixed_point_eq hB hAb hCb Z hZg hspec hgs hpt hKt hWg hWs
  exact ⟨pt, Kt, assemble hB hA hC hAb hCb hf hgs hWg hWs hfp hfK⟩

end Main

end Peng1990.SMP.BSDE

namespace Peng1990.SMP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0}

theorem linear_bsde_exists (hB : IsStdBrownian P B) {ι : Type*} [Fintype ι] (ξ : Ω → ι → ℝ)
    (hξm : ∀ i, StronglyMeasurable[brownianFiltration hB T] (fun ω => ξ ω i))
    (hξ : ∀ i, MemLp (fun ω => ξ ω i) 2 P)
    (A : ℝ≥0 → Ω → Matrix ι ι ℝ) (C : Fin d → ℝ≥0 → Ω → Matrix ι ι ℝ) (L : ℝ)
    (hA : ∀ i i', IsStronglyProgressive (brownianFiltration hB) (fun s ω => A s ω i i'))
    (hC : ∀ j i i', IsStronglyProgressive (brownianFiltration hB) (fun s ω => C j s ω i i'))
    (hAb : ∀ s ω i i', |A s ω i i'| ≤ L) (hCb : ∀ j s ω i i', |C j s ω i i'| ≤ L)
    (f : ℝ≥0 → Ω → ι → ℝ) (hf : L2F (brownianFiltration hB) P T f) :
    ∃ p K, SolvesBSDE (brownianFiltration hB) P T B ξ
      (fun s ω p' K' => A s ω *ᵥ p' + ∑ j, C j s ω *ᵥ K' j + f s ω) p K := by
  exact BSDE.main hB ξ hξm hξ A C L hA hC hAb hCb f hf

end Peng1990.SMP
end

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0} (hB : Peng1990.SMP.IsStdBrownian P B) {ι : Type*}
  [Fintype ι] (ξ : Ω → ι → ℝ) (hξm : ∀ (i : ι), StronglyMeasurable[Peng1990.SMP.brownianFiltration hB T] fun (ω : Ω) => ξ ω i)
  (hξ : ∀ (i : ι), MemLp (fun (ω : Ω) => ξ ω i) 2 P) (A : ℝ≥0 → Ω → Matrix ι ι ℝ) (C : Fin d → ℝ≥0 → Ω → Matrix ι ι ℝ)
  (L : ℝ)
  (hA : ∀ (i i' : ι), IsStronglyProgressive (Peng1990.SMP.brownianFiltration hB) fun (s : ℝ≥0) (ω : Ω) => A s ω i i')
  (hC :
    ∀ (j : Fin d) (i i' : ι),
      IsStronglyProgressive (Peng1990.SMP.brownianFiltration hB) fun (s : ℝ≥0) (ω : Ω) => C j s ω i i')
  (hAb : ∀ (s : ℝ≥0) (ω : Ω) (i i' : ι), |A s ω i i'| ≤ L)
  (hCb : ∀ (j : Fin d) (s : ℝ≥0) (ω : Ω) (i i' : ι), |C j s ω i i'| ≤ L) (f : ℝ≥0 → Ω → ι → ℝ)
  (hf : Peng1990.SMP.L2F (Peng1990.SMP.brownianFiltration hB) P T f) :
    ∃ p K, SolvesBSDE (brownianFiltration hB) P T B ξ
      (fun s ω p' K' => A s ω *ᵥ p' + ∑ j, C j s ω *ᵥ K' j + f s ω) p K := by
  apply Peng1990.SMP.linear_bsde_exists <;> assumption

