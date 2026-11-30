-- Prove2me | solution 1 for DuffieHedge.Optimal.exists_Gstar
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:52:37.923855+00:00
-- url     : https://prove2.me/submissions/dfa87abf-53a3-44c6-a90c-baeaeb79eb8a

import Mathlib
import Definitions.hex_f3.hex_4b.Def_DuffieHedge_Optimal_Basic
import Theorems.hex_ba.hex_75.Thm_Peng1990_SMP_sde_exists
import Theorems.hex_7f.hex_f5.Thm_Peng1990_SMP_sde_unique_ae
import Theorems.hex_b7.hex_3b.Thm_Peng1990_SMP_ito_congr_integrand
import Theorems.hex_58.hex_0c.Thm_DuffieHedge_Optimal_F_pos

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Matrix

namespace DuffieHedge.Optimal.EX
open Peng1990.SMP

section Gen
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {T : ℝ≥0}

theorem prog_det {f : ℝ≥0 → ℝ} (hf : Measurable f) :
    IsStronglyProgressive 𝓕 (fun s (_ : Ω) => f s) := by
  intro i
  have : Measurable[Subtype.instMeasurableSpace.prod (𝓕 i)] (fun p : Set.Iic i × Ω => f p.1) :=
    hf.comp (measurable_subtype_coe.comp measurable_fst)
  exact this.stronglyMeasurable

theorem prog_inv {F : ℝ≥0 → Ω → ℝ} (hF : IsStronglyProgressive 𝓕 F) :
    IsStronglyProgressive 𝓕 (fun s ω => 1 / F s ω) := by
  intro i
  have : Measurable[Subtype.instMeasurableSpace.prod (𝓕 i)]
      (fun p : Set.Iic i × Ω => 1 / F p.1 p.2) := by
    have h := (hF i).measurable
    simp only [one_div]; exact measurable_inv.comp h
  exact this.stronglyMeasurable

theorem prog_pi {ι : Type*} [Fintype ι] {z : ℝ≥0 → Ω → ι → ℝ}
    (h : ∀ i, IsStronglyProgressive 𝓕 (fun s ω => z s ω i)) : IsStronglyProgressive 𝓕 z := by
  intro t
  let mα : MeasurableSpace (Set.Iic t × Ω) := Subtype.instMeasurableSpace.prod (𝓕 t)
  have : Measurable[mα] (fun p : Set.Iic t × Ω => z p.1 p.2) :=
    measurable_pi_iff.2 fun i => (h i t).measurable
  exact this.stronglyMeasurable

theorem prog_apply {ι : Type*} [Fintype ι] {z : ℝ≥0 → Ω → ι → ℝ}
    (hz : IsStronglyProgressive 𝓕 z) (i : ι) : IsStronglyProgressive 𝓕 (fun s ω => z s ω i) :=
  fun t => (continuous_apply i).comp_stronglyMeasurable (hz t)

theorem prog_sm_min {E : Type*} [TopologicalSpace E]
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

theorem toNNReal_le_of_mem {s : ℝ} {t : ℝ≥0} (hs : s ∈ Set.Icc (0 : ℝ) t) : s.toNNReal ≤ t :=
  Real.toNNReal_le_iff_le_coe.2 hs.2

theorem lint_swap {E : Type*} [NormedAddCommGroup E] [SFinite P] {z : ℝ≥0 → Ω → E}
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

theorem aemeas_time_lint_nat {E : Type*} [NormedAddCommGroup E] [SFinite P]
    {H : ℝ≥0 → Ω → E} (hH : IsStronglyProgressive 𝓕 H) {t : ℝ≥0} (ht : t ≤ T) (m : ℕ) :
    AEMeasurable (fun s : ℝ => ∫⁻ ω, ‖H s.toNNReal ω‖ₑ ^ m ∂P)
      (volume.restrict (Set.Icc (0 : ℝ) t)) := by
  have hm : Measurable (fun s : ℝ => ∫⁻ ω, ‖H (min s.toNNReal T) ω‖ₑ ^ m ∂P) :=
    ((prog_sm_min hH T).enorm.pow_const m).lintegral_prod_right'
  refine hm.aemeasurable.congr ?_
  refine (ae_restrict_mem measurableSet_Icc).mono fun s hs => ?_
  simp only [min_eq_of_mem ht hs]

theorem allLmF_of_allMom {E : Type*} [NormedAddCommGroup E] [SFinite P] {z : ℝ≥0 → Ω → E}
    (hz : IsStronglyProgressive 𝓕 z) (hm : AllMom P T z) : AllLmF 𝓕 P T z := by
  intro m
  refine ⟨hz, ?_⟩
  rw [lint_swap hz m]
  calc ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖z s.toNNReal ω‖ₑ ^ m ∂P
      ≤ ∫⁻ s in Set.Icc (0 : ℝ) T, (⨆ t ≤ T, ∫⁻ ω, ‖z t ω‖ₑ ^ m ∂P) :=
        setLIntegral_mono' measurableSet_Icc fun s hs =>
          le_iSup₂ (f := fun t (_ : t ≤ T) => ∫⁻ ω, ‖z t ω‖ₑ ^ m ∂P) s.toNNReal
            (toNNReal_le_of_mem hs)
    _ < ⊤ := by
        rw [setLIntegral_const, Real.volume_Icc]
        exact ENNReal.mul_lt_top (hm m) ENNReal.ofReal_lt_top

theorem add_pow_le' (a b : ℝ≥0∞) (m : ℕ) : (a + b) ^ m ≤ 2 ^ m * a ^ m + 2 ^ m * b ^ m := by
  rw [← mul_add]
  rcases le_total a b with h | h
  · calc (a + b) ^ m ≤ (2 * b) ^ m := by gcongr; rw [two_mul]; exact add_le_add h le_rfl
      _ = 2 ^ m * b ^ m := mul_pow _ _ _
      _ ≤ 2 ^ m * (a ^ m + b ^ m) := by gcongr; exact le_add_self
  · calc (a + b) ^ m ≤ (2 * a) ^ m := by gcongr; rw [two_mul]; exact add_le_add le_rfl h
      _ = 2 ^ m * a ^ m := mul_pow _ _ _
      _ ≤ 2 ^ m * (a ^ m + b ^ m) := by gcongr; exact le_self_add

theorem lmF_of_bound {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] [SFinite P] {z : ℝ≥0 → Ω → E} {w : ℝ≥0 → Ω → F} {v : ℝ≥0 → Ω → G}
    {m : ℕ} {α β : ℝ≥0∞} (hα : α ≠ ⊤) (hβ : β ≠ ⊤) (hz : IsStronglyProgressive 𝓕 z)
    (hw : LmF 𝓕 P T m w) (hv : LmF 𝓕 P T m v)
    (h : ∀ s ω, ‖z s ω‖ₑ ^ m ≤ α * ‖w s ω‖ₑ ^ m + β * ‖v s ω‖ₑ ^ m) : LmF 𝓕 P T m z := by
  refine ⟨hz, ?_⟩
  have hw2 := hw.2; have hv2 := hv.2
  rw [lint_swap hz m]
  rw [lint_swap hw.1 m] at hw2
  rw [lint_swap hv.1 m] at hv2
  have hwm : ∀ s : ℝ, Measurable fun ω => ‖w s.toNNReal ω‖ₑ ^ m := fun s =>
    (((hw.1.stronglyAdapted s.toNNReal).mono (𝓕.le _)).enorm).pow_const m
  calc ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖z s.toNNReal ω‖ₑ ^ m ∂P
      ≤ ∫⁻ s in Set.Icc (0 : ℝ) T, (α * ∫⁻ ω, ‖w s.toNNReal ω‖ₑ ^ m ∂P
          + β * ∫⁻ ω, ‖v s.toNNReal ω‖ₑ ^ m ∂P) := by
        refine lintegral_mono fun s => ?_
        rw [← lintegral_const_mul _ (hwm s), ← lintegral_const_mul' _ _ hβ,
          ← lintegral_add_left ((hwm s).const_mul α)]
        exact lintegral_mono fun ω => h _ _
    _ = α * (∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖w s.toNNReal ω‖ₑ ^ m ∂P)
          + β * (∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖v s.toNNReal ω‖ₑ ^ m ∂P) := by
        rw [lintegral_add_left' ((aemeas_time_lint_nat hw.1 le_rfl m).const_mul α),
          lintegral_const_mul'' _ (aemeas_time_lint_nat hw.1 le_rfl m),
          lintegral_const_mul'' _ (aemeas_time_lint_nat hv.1 le_rfl m)]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top hα.lt_top hw2,
        ENNReal.mul_lt_top hβ.lt_top hv2⟩

theorem lmF_const {E : Type*} [NormedAddCommGroup E] [IsFiniteMeasure P] (m : ℕ) (c : E) :
    LmF 𝓕 P T m (fun _ _ => c) := by
  refine ⟨isStronglyProgressive_const _ _, ?_⟩
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top enorm_lt_top)
    ENNReal.ofReal_lt_top) (measure_lt_top _ _)

theorem norm_mulVec_le {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {L : ℝ} (h : ∀ i i', |M i i'| ≤ L)
    (w : ι → ℝ) : ‖M *ᵥ w‖ ≤ (Fintype.card ι * |L|) * ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have hw : ∀ i', |w i'| ≤ ‖w‖ := fun i' => by simpa [Real.norm_eq_abs] using norm_le_pi_norm w i'
  calc ‖(M *ᵥ w) i‖ = |∑ i', M i i' * w i'| := by
        simp [Matrix.mulVec, dotProduct, Real.norm_eq_abs]
    _ ≤ ∑ i', |M i i' * w i'| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i' : ι, |L| * ‖w‖ := Finset.sum_le_sum fun i' _ => by
        rw [abs_mul]
        exact mul_le_mul ((h i i').trans (le_abs_self L)) (hw i') (abs_nonneg _) (abs_nonneg _)
    _ = (Fintype.card ι * |L|) * ‖w‖ := by
        simp [Finset.sum_const, Finset.card_univ]; ring

theorem lin_lipCoeff {ι : Type*} [Fintype ι] {A : ℝ≥0 → Ω → Matrix ι ι ℝ} {a : ℝ≥0 → Ω → ι → ℝ}
    {L : ℝ} (hA : ∀ i i', IsStronglyProgressive 𝓕 (fun s ω => A s ω i i'))
    (hAb : ∀ s ω i i', |A s ω i i'| ≤ L) (ha : AllLmF 𝓕 P T a) :
    LipCoeff 𝓕 P T (fun s ω z => A s ω *ᵥ z + a s ω) (Fintype.card ι * |L|) where
  prog z := by
    refine prog_pi fun i => ?_
    have e : (fun s ω => (A s ω *ᵥ z + a s ω) i)
        = fun s ω => ∑ i', A s ω i i' * z i' + a s ω i := by
      funext s ω; simp [Matrix.mulVec, dotProduct]
    rw [e]
    exact (IsStronglyProgressive.finsetSum (U := fun i' s ω => A s ω i i' * z i')
      fun i' _ => (hA i i').mul (isStronglyProgressive_const _ _)).add (prog_apply (ha 0).1 i)
  lip s ω z z' := by
    rw [add_sub_add_right_eq_sub, ← Matrix.mulVec_sub]
    exact norm_mulVec_le (hAb s ω) _
  zero := by
    intro m
    convert ha m using 1
    funext s ω
    simp

theorem unit_norm (x : Unit → ℝ) : ‖x‖ = |x ()| := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun u => ?_) ?_
  · cases u; exact (Real.norm_eq_abs _).le
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm x ()

theorem unit_enorm (x : Unit → ℝ) : ‖x‖ₑ = ‖x ()‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, unit_norm, Real.norm_eq_abs]

theorem ae_fst_mem {ν : Measure Ω} [SFinite ν] (t : ℝ) :
    ∀ᵐ q ∂((volume.restrict (Set.Icc (0 : ℝ) t)).prod ν), q.1 ∈ Set.Icc (0 : ℝ) t := by
  have : (volume.restrict (Set.Icc (0 : ℝ) t)).prod ν =
      ((volume : Measure ℝ).prod ν).restrict (Set.Icc 0 t ×ˢ Set.univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [this]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with q hq using hq.1

theorem prog_sm {E : Type*} [TopologicalSpace E] {X : ℝ≥0 → Ω → E}
    (hX : IsStronglyProgressive 𝓕 X) (T : ℝ≥0) :
    ∃ g : ℝ × Ω → E, StronglyMeasurable g ∧ ∀ r ω, r ≤ (T : ℝ) → g (r, ω) = X r.toNNReal ω :=
  ⟨_, prog_sm_min hX T, fun r ω hr => by
    simp only; rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr)]⟩

/-- measurability of `a ↦ ∫ x in a..b, f x` -/
theorem meas_intervalIntegral_left {f : ℝ → ℝ} (hf : Measurable f) (b : ℝ) :
    Measurable (fun a : ℝ => ∫ x in a..b, f x) := by
  have h1 : StronglyMeasurable (fun a : ℝ => ∫ x, (Set.Ioc a b).indicator f x) := by
    have e : (fun p : ℝ × ℝ => (Set.Ioc p.1 b).indicator f p.2)
        = {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ b}.indicator (fun p => f p.2) := by
      ext p; simp [Set.indicator_apply, Set.mem_Ioc]
    have : StronglyMeasurable (fun p : ℝ × ℝ => (Set.Ioc p.1 b).indicator f p.2) := by
      rw [e]
      exact (hf.comp measurable_snd).stronglyMeasurable.indicator
        ((measurableSet_lt measurable_fst measurable_snd).inter
          (measurableSet_le measurable_snd measurable_const))
    exact this.integral_prod_right'
  have h2 : StronglyMeasurable (fun a : ℝ => ∫ x, (Set.Ioc b a).indicator f x) := by
    have e : (fun p : ℝ × ℝ => (Set.Ioc b p.1).indicator f p.2)
        = {p : ℝ × ℝ | b < p.2 ∧ p.2 ≤ p.1}.indicator (fun p => f p.2) := by
      ext p; simp [Set.indicator_apply, Set.mem_Ioc]
    have : StronglyMeasurable (fun p : ℝ × ℝ => (Set.Ioc b p.1).indicator f p.2) := by
      rw [e]
      exact (hf.comp measurable_snd).stronglyMeasurable.indicator
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd measurable_fst))
    exact this.integral_prod_right'
  have e : (fun a => ∫ x in a..b, f x)
      = fun a => (∫ x, (Set.Ioc a b).indicator f x) - ∫ x, (Set.Ioc b a).indicator f x := by
    funext a
    rw [intervalIntegral, integral_indicator measurableSet_Ioc,
      integral_indicator measurableSet_Ioc]
  rw [e]
  exact h1.measurable.sub h2.measurable

/-- Congruence for Itô processes: change the drift on a null set of `[0,T]` for a.e. `ω`, and
the diffusion on a product-null set. -/
theorem ito_congr' {ι : Type*} [Fintype ι] {d : ℕ} [SFinite P] {B : ℝ≥0 → Ω → Fin d → ℝ}
    {ξ : ι → ℝ} {a a' : ℝ≥0 → Ω → ι → ℝ} {γ γ' : Fin d → ℝ≥0 → Ω → ι → ℝ}
    {x : ℝ≥0 → Ω → ι → ℝ} (hx : IsItoProcess 𝓕 P T B ξ a γ x)
    (ha : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      a' s.toNNReal ω = a s.toNNReal ω)
    (hγ' : ∀ i j, L2F 𝓕 P T (fun s ω => γ' j s ω i))
    (hγ : ∀ i j, ∀ᵐ q ∂((volume : Measure ℝ).restrict (Set.Icc 0 (T : ℝ))).prod P,
      γ j q.1.toNNReal q.2 i = γ' j q.1.toNNReal q.2 i) :
    IsItoProcess 𝓕 P T B ξ a' γ' x := by
  obtain ⟨hprog, hsup, J, hJ, hrep⟩ := hx
  refine ⟨hprog, hsup, J, fun i j => ito_congr_integrand (hJ i j) (hγ' i j) (hγ i j),
    fun t ht => ?_⟩
  filter_upwards [hrep t ht, ha] with ω h1 h2
  have h2' : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) t)), a s.toNNReal ω = a' s.toNNReal ω :=
    (ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc le_rfl (by exact_mod_cast ht))
      h2).mono fun s hs => hs.symm
  refine ⟨h1.1.congr_fun_ae h2', fun i => ?_⟩
  rw [h1.2 i, integral_congr_ae h2']

/-- Pointwise-on-`[0,T]` version. -/
theorem ito_congr_le {ι : Type*} [Fintype ι] {d : ℕ} [SFinite P] {B : ℝ≥0 → Ω → Fin d → ℝ}
    {ξ : ι → ℝ} {a a' : ℝ≥0 → Ω → ι → ℝ} {γ γ' : Fin d → ℝ≥0 → Ω → ι → ℝ}
    {x : ℝ≥0 → Ω → ι → ℝ} (hx : IsItoProcess 𝓕 P T B ξ a γ x)
    (ha : ∀ s ≤ T, ∀ ω, a' s ω = a s ω)
    (hγp : ∀ i j, IsStronglyProgressive 𝓕 (fun s ω => γ' j s ω i))
    (hγ : ∀ j, ∀ s ≤ T, ∀ ω, γ' j s ω = γ j s ω) :
    IsItoProcess 𝓕 P T B ξ a' γ' x := by
  have hJ := hx.2.2
  refine ito_congr' hx (Eventually.of_forall fun ω => ?_) (fun i j => ?_) (fun i j => ?_)
  · rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun s hs => ha _ (toNNReal_le_of_mem hs) ω
  · obtain ⟨J, hJ, -⟩ := hJ
    refine ⟨hγp i j, lt_of_le_of_lt (le_of_eq ?_) (hJ i j).1.2⟩
    refine lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    dsimp only; rw [hγ j _ (toNNReal_le_of_mem hs)]
  · filter_upwards [ae_fst_mem (ν := P) (T : ℝ)] with q hq
    rw [hγ j _ (toNNReal_le_of_mem hq)]

theorem lmF_affine [IsFiniteMeasure P] {c1 c2 : ℝ≥0 → ℝ} (h1 : Measurable c1) (h2 : Measurable c2)
    {C1 C2 : ℝ} (hc1 : ∀ s, |c1 s| ≤ C1) (hc2 : ∀ s, |c2 s| ≤ C2) {X : ℝ≥0 → Ω → ℝ} {m : ℕ}
    (hX : LmF 𝓕 P T m X) : LmF 𝓕 P T m (fun s ω => c1 s + c2 s * X s ω) := by
  have hC1 : 0 ≤ C1 := (abs_nonneg _).trans (hc1 0)
  have hC2 : 0 ≤ C2 := (abs_nonneg _).trans (hc2 0)
  refine lmF_of_bound (α := 2 ^ m * ENNReal.ofReal C1 ^ m) (β := 2 ^ m * ENNReal.ofReal C2 ^ m)
    (ENNReal.mul_ne_top (by simp) (by simp)) (ENNReal.mul_ne_top (by simp) (by simp))
    ((prog_det h1).add ((prog_det h2).mul hX.1)) (lmF_const m (1 : ℝ)) hX fun s ω => ?_
  have hb : ‖c1 s + c2 s * X s ω‖ₑ ≤ ENNReal.ofReal C1 + ENNReal.ofReal C2 * ‖X s ω‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm (X s ω), ← ENNReal.ofReal_mul hC2,
      ← ENNReal.ofReal_add hC1 (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    calc |c1 s + c2 s * X s ω| ≤ |c1 s| + |c2 s| * |X s ω| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ C1 + C2 * |X s ω| :=
          add_le_add (hc1 s) (mul_le_mul_of_nonneg_right (hc2 s) (abs_nonneg _))
  calc ‖c1 s + c2 s * X s ω‖ₑ ^ m ≤ (ENNReal.ofReal C1 + ENNReal.ofReal C2 * ‖X s ω‖ₑ) ^ m := by
        gcongr
    _ ≤ 2 ^ m * ENNReal.ofReal C1 ^ m + 2 ^ m * (ENNReal.ofReal C2 * ‖X s ω‖ₑ) ^ m :=
        add_pow_le' _ _ _
    _ = _ := by simp [mul_pow, mul_assoc]

theorem ae_swap_of_ae_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {p : α × β → Prop}
    (h : ∀ᵐ q ∂μ.prod ν, p q) : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, p (x, y) := by
  have h2 : ∀ᵐ q ∂ν.prod μ, p q.swap :=
    (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod h2

theorem memLp2_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (h : ∫⁻ a, ‖f a‖ₑ ^ 2 ∂μ < ⊤) : MemLp f 2 μ := by
  refine ⟨hf, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by simp)]
  simpa [ENNReal.rpow_natCast] using h

theorem lmF_unit {m : ℕ} {f : ℝ≥0 → Ω → Unit → ℝ}
    (h : LmF 𝓕 P T m (fun s ω => f s ω ())) : LmF 𝓕 P T m f :=
  ⟨prog_pi fun i => by cases i; exact h.1, by simpa [unit_enorm] using h.2⟩

theorem prog_trunc {f : ℝ≥0 → Ω → ℝ} (hf : IsStronglyProgressive 𝓕 f) (T : ℝ≥0) :
    IsStronglyProgressive 𝓕 (fun s ω => if s ≤ T then f s ω else 0) := by
  have := (prog_det (𝓕 := 𝓕) (Ω := Ω) (f := fun s => if s ≤ T then (1 : ℝ) else 0)
    (Measurable.ite measurableSet_Iic measurable_const measurable_const)).mul hf
  convert this using 2 with s ω
  split_ifs <;> simp

theorem enorm_sq_le {a b c C : ℝ} (hC : 0 ≤ C) (h : a ^ 2 ≤ C * b ^ 2 + C * c ^ 2) :
    ‖a‖ₑ ^ 2 ≤ ENNReal.ofReal C * ‖b‖ₑ ^ 2 + ENNReal.ofReal C * ‖c‖ₑ ^ 2 := by
  simp only [Real.enorm_eq_ofReal_abs]
  rw [← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_pow (abs_nonneg _),
    ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul hC,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [sq_abs] using h

theorem enorm_sq_le_mul {a b C : ℝ} (hC : 0 ≤ C) (h : a ^ 2 ≤ C * b ^ 2) :
    ‖a‖ₑ ^ 2 ≤ ENNReal.ofReal C * ‖b‖ₑ ^ 2 := by
  simp only [Real.enorm_eq_ofReal_abs]
  rw [← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_pow (abs_nonneg _),
    ← ENNReal.ofReal_mul hC]
  apply ENNReal.ofReal_le_ofReal
  simpa only [sq_abs] using h

end Gen

section Market
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem coef_bounds (M : Market Ω) (hM : M.Standing) : ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧
    ∀ t ≤ M.T, |M.μ t| ≤ K ∧ |M.σ t| ≤ K ∧ |M.m t| ≤ K ∧ |M.v t| ≤ K ∧ |M.ρ t| ≤ 1 ∧
      δ ≤ |M.v t| := by
  obtain ⟨-, -, -, -, -, -, -, ⟨K, hK⟩, ⟨δ, hδ, hδv⟩, hρ1, -⟩ := hM
  refine ⟨K, δ, (abs_nonneg _).trans (hK 0 bot_le).1, hδ, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3, h4, -⟩ := hK t ht
  exact ⟨h1, h2, h3, h4, abs_le.2 ⟨(hρ1 t ht).1, (hρ1 t ht).2⟩, hδv t ht⟩

theorem S_prog (M : Market Ω) (hM : M.Standing) : IsStronglyProgressive M.filt M.S := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hSI, -⟩ := hM
  exact prog_apply hSI.1 ()

theorem F_prog (M : Market Ω) (hM : M.Standing) : IsStronglyProgressive M.filt M.F := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hFI⟩ := hM
  exact prog_apply hFI.1 ()

theorem γ_meas (M : Market Ω) (hM : M.Standing) : Measurable M.γ := by
  obtain ⟨-, -, hμ, hσ, hm, hv, hρ, -⟩ := hM
  exact (((hm.mul hσ).mul hρ).div hv).sub hμ

theorem xiLoad_meas (M : Market Ω) (hM : M.Standing) (j : Fin 2) : Measurable (M.xiLoad j) := by
  obtain ⟨-, -, -, -, -, -, hρ, -⟩ := hM
  unfold Market.xiLoad
  by_cases hj : j = 0
  · simp only [hj, if_true]; exact hρ
  · simp only [hj, if_false]
    exact (measurable_const.sub (hρ.pow_const 2)).sqrt

theorem xiLoad_abs (M : Market Ω) (hM : M.Standing) (j : Fin 2) (t : ℝ≥0) (ht : t ≤ M.T) :
    |M.xiLoad j t| ≤ 1 := by
  obtain ⟨K, δ, -, -, hb⟩ := coef_bounds M hM
  have hρ := (hb t ht).2.2.2.2.1
  unfold Market.xiLoad
  by_cases hj : j = 0
  · simp only [hj, if_true]; exact hρ
  · simp only [hj, if_false]
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (1 - M.ρ t ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (M.ρ t)])
      _ = 1 := Real.sqrt_one

theorem xiLoad_sq (M : Market Ω) (hM : M.Standing) (t : ℝ≥0) (ht : t ≤ M.T) :
    M.xiLoad 0 t ^ 2 + M.xiLoad 1 t ^ 2 = 1 := by
  obtain ⟨K, δ, -, -, hb⟩ := coef_bounds M hM
  have hρ := (hb t ht).2.2.2.2.1
  have h1 : M.ρ t ^ 2 ≤ 1 := by nlinarith [abs_le.1 hρ]
  simp only [Market.xiLoad, if_true, show (1 : Fin 2) ≠ 0 by decide, if_false]
  rw [Real.sq_sqrt (by linarith)]; ring

/-- the deterministic factor of the tracking process -/
noncomputable def Zc (M : Market Ω) (k : ℝ) (s : ℝ≥0) : ℝ :=
  k * Real.exp (-∫ x in (s : ℝ)..(M.T : ℝ), M.γ x.toNNReal)

theorem Z_eq (M : Market Ω) (k : ℝ) (s : ℝ≥0) (ω : Ω) : M.Z k s ω = Zc M k s * M.S s ω := rfl

theorem Zc_meas (M : Market Ω) (hM : M.Standing) (k : ℝ) : Measurable (Zc M k) := by
  unfold Zc
  exact measurable_const.mul (Real.measurable_exp.comp
    ((meas_intervalIntegral_left ((γ_meas M hM).comp measurable_real_toNNReal) _).neg.comp
      measurable_coe_nnreal_real))

theorem Z_prog (M : Market Ω) (hM : M.Standing) (k : ℝ) : IsStronglyProgressive M.filt (M.Z k) :=
  (prog_det (Zc_meas M hM k)).mul (S_prog M hM)

theorem Zc_bound (M : Market Ω) (hM : M.Standing) (k : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ s ≤ M.T, |Zc M k s| ≤ C := by
  obtain ⟨K, δ, hK, hδ, hb⟩ := coef_bounds M hM
  set Kγ := K * K * 1 / δ + K with hKγ
  have hγb : ∀ t ≤ M.T, |M.γ t| ≤ Kγ := by
    intro t ht
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hb t ht
    have hv0 : 0 < |M.v t| := lt_of_lt_of_le hδ h6
    show |M.m t * M.σ t * M.ρ t / M.v t - M.μ t| ≤ Kγ
    calc |M.m t * M.σ t * M.ρ t / M.v t - M.μ t|
        ≤ |M.m t * M.σ t * M.ρ t / M.v t| + |M.μ t| := abs_sub _ _
      _ = |M.m t| * |M.σ t| * |M.ρ t| / |M.v t| + |M.μ t| := by
          rw [abs_div, abs_mul, abs_mul]
      _ ≤ K * K * 1 / δ + K := by
          gcongr
  refine ⟨|k| * Real.exp (Kγ * M.T), by positivity, fun s hs => ?_⟩
  unfold Zc
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  gcongr
  have hI : ‖∫ x in (s : ℝ)..(M.T : ℝ), M.γ x.toNNReal‖ ≤ Kγ * |(M.T : ℝ) - s| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    have hsT : (s : ℝ) ≤ M.T := by exact_mod_cast hs
    rw [Set.uIoc_of_le hsT] at hx
    rw [Real.norm_eq_abs]
    exact hγb _ (Real.toNNReal_le_iff_le_coe.2 hx.2)
  have hsT : (s : ℝ) ≤ M.T := by exact_mod_cast hs
  have h2 : |(M.T : ℝ) - s| ≤ M.T := by
    rw [abs_of_nonneg (by linarith)]; linarith [s.2]
  have hKγ0 : 0 ≤ Kγ := by positivity
  rw [Real.norm_eq_abs] at hI
  calc -∫ x in (s : ℝ)..(M.T : ℝ), M.γ x.toNNReal ≤ |∫ x in (s : ℝ)..(M.T : ℝ), M.γ x.toNNReal| :=
        neg_le_abs _
    _ ≤ Kγ * |(M.T : ℝ) - s| := hI
    _ ≤ Kγ * M.T := mul_le_mul_of_nonneg_left h2 hKγ0

/-- `S` has moments of all orders on `[0,T] × Ω` (via uniqueness for the linear SDE). -/
theorem S_lmF (M : Market Ω) (hM : M.Standing) (m : ℕ) : LmF M.filt M.P M.T m M.S := by
  have hM' := hM
  obtain ⟨hP, -, hμ, hσ, -, -, -, -, -, -, -, -, hSI, -⟩ := hM'
  obtain ⟨K, δ, hK, hδ, hb⟩ := coef_bounds M hM
  have := hP
  let μh : ℝ≥0 → ℝ := fun s => if s ≤ M.T then M.μ s else 0
  let σh : ℝ≥0 → ℝ := fun s => if s ≤ M.T then M.σ s else 0
  have hμh : Measurable μh := Measurable.ite measurableSet_Iic hμ measurable_const
  have hσh : Measurable σh := Measurable.ite measurableSet_Iic hσ measurable_const
  have hμb : ∀ s, |μh s| ≤ K := fun s => by
    simp only [μh]; split_ifs with h
    · exact (hb s h).1
    · simpa using hK
  have hσb : ∀ s, |σh s| ≤ K := fun s => by
    simp only [σh]; split_ifs with h
    · exact (hb s h).2.1
    · simpa using hK
  let A1 : ℝ≥0 → Ω → Matrix Unit Unit ℝ := fun s _ _ _ => μh s
  let C1 : Fin 2 → ℝ≥0 → Ω → Matrix Unit Unit ℝ := fun j s _ _ _ => if j = 0 then σh s else 0
  have h0 : AllLmF M.filt M.P M.T (fun (_ : ℝ≥0) (_ : Ω) => (0 : Unit → ℝ)) :=
    fun m => lmF_const m _
  have hbL := lin_lipCoeff (P := M.P) (T := M.T) (𝓕 := M.filt) (A := A1) (L := K)
    (fun _ _ => prog_det hμh) (fun s _ _ _ => hμb s) h0
  have hcL : ∀ j, LipCoeff M.filt M.P M.T
      (fun s ω z => C1 j s ω *ᵥ z + (fun (_ : ℝ≥0) (_ : Ω) => (0 : Unit → ℝ)) s ω)
      (Fintype.card Unit * |K|) := by
    intro j
    refine lin_lipCoeff (fun _ _ => ?_) (fun s _ _ _ => ?_) h0
    · by_cases hj : j = 0
      · simp only [C1, hj, if_true]; exact prog_det hσh
      · simp only [C1, hj, if_false]; exact isStronglyProgressive_const _ _
    · by_cases hj : j = 0
      · simp only [C1, hj, if_true]; exact hσb s
      · simp only [C1, hj, if_false]; simpa using hK
  obtain ⟨xS, hxS, hmom⟩ := Peng1990.SMP.sde_exists M.hBE (fun _ : Unit => M.S0) hbL hcL
  have hSsde : SolvesSDE M.filt M.P M.T M.BE (fun _ : Unit => M.S0)
      (fun s ω z => A1 s ω *ᵥ z + (fun (_ : ℝ≥0) (_ : Ω) => (0 : Unit → ℝ)) s ω)
      (fun j s ω z => C1 j s ω *ᵥ z + (fun (_ : ℝ≥0) (_ : Ω) => (0 : Unit → ℝ)) s ω)
      (fun t ω _ => M.S t ω) := by
    refine ito_congr_le hSI (fun s hs ω => ?_) (fun i j => ?_) (fun j s hs ω => ?_)
    · funext u; simp [A1, μh, hs, Matrix.mulVec, dotProduct]
    · have : (fun s ω => (C1 j s ω *ᵥ (fun _ => M.S s ω) + 0) i)
          = fun s ω => (if j = 0 then σh s else 0) * M.S s ω := by
        funext s ω; simp [C1, Matrix.mulVec, dotProduct]
      simp only [Pi.zero_def] at this ⊢
      rw [this]
      exact (prog_det (f := fun s => if j = 0 then σh s else 0)
        (by by_cases hj : j = 0 <;> simp [hj, hσh])).mul (S_prog M hM)
    · funext u
      by_cases hj : j = 0 <;> simp [C1, σh, hs, hj, Matrix.mulVec, dotProduct]
  have hu := Peng1990.SMP.sde_unique_ae M.hBE hbL hcL hSsde hxS
  have hmomS : AllMom M.P M.T (fun t ω (_ : Unit) => M.S t ω) := by
    intro p
    refine lt_of_le_of_lt (iSup₂_mono fun t ht => (lintegral_congr_ae ((hu t ht).mono
      fun ω h => by simp only [h])).le) (hmom p)
  have hL := allLmF_of_allMom hSI.1 hmomS m
  refine ⟨S_prog M hM, ?_⟩
  have := hL.2
  simpa [unit_enorm] using this

theorem F_pos_prod (M : Market Ω) (hM : M.Standing) :
    ∀ᵐ q ∂((volume : Measure ℝ).restrict (Set.Icc 0 (M.T : ℝ))).prod M.P,
      0 < M.F q.1.toNNReal q.2 := by
  have hP : IsProbabilityMeasure M.P := hM.1
  obtain ⟨g, hg, hgF⟩ := prog_sm (F_prog M hM) M.T
  set N : Set (ℝ × Ω) := (Prod.fst ⁻¹' Set.Icc (0 : ℝ) M.T) ∩ {q | g q ≤ 0} with hNdef
  have hN : MeasurableSet N :=
    (measurableSet_Icc.preimage measurable_fst).inter (measurableSet_le hg.measurable measurable_const)
  have h0 : ((volume : Measure ℝ).restrict (Set.Icc 0 (M.T : ℝ))).prod M.P N = 0 := by
    rw [Measure.measure_prod_null hN]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have := DuffieHedge.Optimal.F_pos M hM s.toNNReal (toNNReal_le_of_mem hs)
    rw [ae_iff] at this
    refine measure_mono_null (fun ω hω => ?_) this
    simp only [hNdef, Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq] at hω ⊢
    rw [hgF s ω hω.1.2] at hω; exact not_lt.2 hω.2
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, ae_fst_mem (ν := M.P) (M.T : ℝ)] with q hq hq1
  rw [← hgF q.1 q.2 hq1.2]
  simp only [hNdef, Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, not_and, not_le] at hq
  exact hq hq1

theorem F_pos_ae_ae (M : Market Ω) (hM : M.Standing) :
    ∀ᵐ ω ∂M.P, ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) M.T)), 0 < M.F s.toNNReal ω := by
  have hP : IsProbabilityMeasure M.P := hM.1
  exact ae_swap_of_ae_prod (F_pos_prod M hM)

/-! ### Coefficients of the linear SDE (10) -/

noncomputable def mh (M : Market Ω) (s : ℝ≥0) : ℝ := if s ≤ M.T then M.m s else 0
noncomputable def chj (M : Market Ω) (j : Fin 2) (s : ℝ≥0) : ℝ :=
  if s ≤ M.T then M.v s * M.xiLoad j s else 0
noncomputable def Ah (M : Market Ω) (s : ℝ≥0) : ℝ := M.m s / M.v s ^ 2
noncomputable def Bh (M : Market Ω) (s : ℝ≥0) : ℝ := M.σ s * M.ρ s / M.v s
noncomputable def br (M : Market Ω) (k L : ℝ) (s : ℝ≥0) (ω : Ω) (g : ℝ) : ℝ :=
  Ah M s * (L - M.Z k s ω - g) - Bh M s * M.Z k s ω
noncomputable def Ab (M : Market Ω) (s : ℝ≥0) (_ω : Ω) : Matrix Unit Unit ℝ :=
  fun _ _ => -(mh M s * Ah M s)
noncomputable def ab (M : Market Ω) (k L : ℝ) (s : ℝ≥0) (ω : Ω) : Unit → ℝ :=
  fun _ => mh M s * (Ah M s * (L - M.Z k s ω) - Bh M s * M.Z k s ω)
noncomputable def Cb (M : Market Ω) (j : Fin 2) (s : ℝ≥0) (_ω : Ω) : Matrix Unit Unit ℝ :=
  fun _ _ => -(chj M j s * Ah M s)
noncomputable def cb (M : Market Ω) (k L : ℝ) (j : Fin 2) (s : ℝ≥0) (ω : Ω) : Unit → ℝ :=
  fun _ => chj M j s * (Ah M s * (L - M.Z k s ω) - Bh M s * M.Z k s ω)

theorem feedback_eq (M : Market Ω) (k L : ℝ) (Gs : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    M.feedback k L Gs s ω = 1 / M.F s ω * br M k L s ω (Gs s ω) := rfl

theorem b_eval (M : Market Ω) (k L : ℝ) (s : ℝ≥0) (ω : Ω) (z : Unit → ℝ) (u : Unit) :
    (Ab M s ω *ᵥ z + ab M k L s ω) u = mh M s * br M k L s ω (z ()) := by
  simp only [Ab, ab, br, Matrix.mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton,
    Pi.add_apply]
  ring

theorem c_eval (M : Market Ω) (k L : ℝ) (j : Fin 2) (s : ℝ≥0) (ω : Ω) (z : Unit → ℝ) (u : Unit) :
    (Cb M j s ω *ᵥ z + cb M k L j s ω) u = chj M j s * br M k L s ω (z ()) := by
  simp only [Cb, cb, br, Matrix.mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton,
    Pi.add_apply]
  ring

theorem coef_meas (M : Market Ω) (hM : M.Standing) :
    Measurable (mh M) ∧ (∀ j, Measurable (chj M j)) ∧ Measurable (Ah M) ∧ Measurable (Bh M) := by
  have hM' := hM
  obtain ⟨-, -, -, hσ, hm, hv, hρ, -⟩ := hM'
  refine ⟨Measurable.ite measurableSet_Iic hm measurable_const, fun j =>
    Measurable.ite measurableSet_Iic (hv.mul (xiLoad_meas M hM j)) measurable_const,
    hm.div (hv.pow_const 2), (hσ.mul hρ).div hv⟩

theorem coef_bd (M : Market Ω) (hM : M.Standing) : ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧
    (∀ s, |mh M s| ≤ K) ∧ (∀ j s, |chj M j s| ≤ K) ∧ (∀ s ≤ M.T, |Ah M s| ≤ K / δ ^ 2) ∧
    (∀ s ≤ M.T, |Bh M s| ≤ K / δ) ∧ (∀ s, M.T < s → mh M s = 0 ∧ ∀ j, chj M j s = 0) ∧
    (∀ s ≤ M.T, δ ^ 2 ≤ chj M 0 s ^ 2 + chj M 1 s ^ 2) ∧ (∀ s ≤ M.T, mh M s = M.m s) ∧
    (∀ j, ∀ s ≤ M.T, chj M j s = M.v s * M.xiLoad j s) ∧ (∀ s ≤ M.T, M.v s ≠ 0) := by
  obtain ⟨K, δ, hK, hδ, hb⟩ := coef_bounds M hM
  have hv2 : ∀ s ≤ M.T, δ ^ 2 ≤ M.v s ^ 2 := fun s hs => by
    rw [← sq_abs (M.v s)]; exact pow_le_pow_left₀ hδ.le (hb s hs).2.2.2.2.2 2
  have hvpos : ∀ s ≤ M.T, 0 < |M.v s| := fun s hs => lt_of_lt_of_le hδ (hb s hs).2.2.2.2.2
  refine ⟨K, δ, hK, hδ, fun s => ?_, fun j s => ?_, fun s hs => ?_, fun s hs => ?_,
    fun s hs => ⟨?_, fun j => ?_⟩, fun s hs => ?_, fun s hs => ?_, fun j s hs => ?_,
    fun s hs => ?_⟩
  · unfold mh; split_ifs with h
    · exact (hb s h).2.2.1
    · simpa using hK
  · unfold chj; split_ifs with h
    · rw [abs_mul]
      calc |M.v s| * |M.xiLoad j s| ≤ K * 1 :=
            mul_le_mul (hb s h).2.2.2.1 (xiLoad_abs M hM j s h) (abs_nonneg _) hK
        _ = K := mul_one K
    · simpa using hK
  · unfold Ah
    rw [abs_div, abs_of_nonneg (sq_nonneg (M.v s))]
    exact div_le_div₀ hK (hb s hs).2.2.1 (by positivity) (hv2 s hs)
  · unfold Bh
    rw [abs_div, abs_mul]
    calc |M.σ s| * |M.ρ s| / |M.v s| ≤ K * 1 / δ := by
          gcongr
          · exact (hb s hs).2.1
          · exact (hb s hs).2.2.2.2.1
          · exact (hb s hs).2.2.2.2.2
      _ = K / δ := by rw [mul_one]
  · unfold mh; rw [if_neg (not_le.2 hs)]
  · unfold chj; rw [if_neg (not_le.2 hs)]
  · unfold chj; rw [if_pos hs, if_pos hs, mul_pow, mul_pow, ← mul_add, xiLoad_sq M hM s hs,
      mul_one]
    exact hv2 s hs
  · unfold mh; rw [if_pos hs]
  · unfold chj; rw [if_pos hs]
  · exact abs_pos.1 (hvpos s hs)

theorem ab_lmF (M : Market Ω) (hM : M.Standing) (k L : ℝ) (m : ℕ) :
    LmF M.filt M.P M.T m (ab M k L) := by
  have hP : IsProbabilityMeasure M.P := hM.1
  obtain ⟨K, δ, hK, hδ, hmh, hch, hAh, hBh, hzero, -⟩ := coef_bd M hM
  obtain ⟨hmhm, hchm, hAhm, hBhm⟩ := coef_meas M hM
  obtain ⟨CZ, hCZ, hZb⟩ := Zc_bound M hM k
  refine lmF_unit ?_
  have := lmF_affine (𝓕 := M.filt) (P := M.P) (T := M.T)
    (c1 := fun s => mh M s * Ah M s * L) (c2 := fun s => -(mh M s * (Ah M s + Bh M s) * Zc M k s))
    ((hmhm.mul hAhm).mul measurable_const) (((hmhm.mul (hAhm.add hBhm)).mul (Zc_meas M hM k)).neg)
    (C1 := K * (K / δ ^ 2) * |L|) (C2 := K * (K / δ ^ 2 + K / δ) * CZ) ?_ ?_ (S_lmF M hM m)
  · have e : (fun s ω => ab M k L s ω ()) = fun s ω => mh M s * Ah M s * L
        + -(mh M s * (Ah M s + Bh M s) * Zc M k s) * M.S s ω := by
      funext s ω; simp only [ab, Z_eq]; ring
    rw [e]; exact this
  · intro s
    by_cases hs : s ≤ M.T
    · rw [abs_mul, abs_mul]
      gcongr
      · exact hmh s
      · exact hAh s hs
    · rw [(hzero s (not_le.1 hs)).1]; simp only [zero_mul, abs_zero]; positivity
  · intro s
    by_cases hs : s ≤ M.T
    · rw [abs_neg, abs_mul, abs_mul]
      gcongr
      · exact hmh s
      · exact (abs_add_le _ _).trans (add_le_add (hAh s hs) (hBh s hs))
      · exact hZb s hs
    · rw [(hzero s (not_le.1 hs)).1]; simp only [zero_mul, neg_zero, abs_zero]; positivity

theorem cb_lmF (M : Market Ω) (hM : M.Standing) (k L : ℝ) (j : Fin 2) (m : ℕ) :
    LmF M.filt M.P M.T m (cb M k L j) := by
  have hP : IsProbabilityMeasure M.P := hM.1
  obtain ⟨K, δ, hK, hδ, hmh, hch, hAh, hBh, hzero, -⟩ := coef_bd M hM
  obtain ⟨hmhm, hchm, hAhm, hBhm⟩ := coef_meas M hM
  obtain ⟨CZ, hCZ, hZb⟩ := Zc_bound M hM k
  refine lmF_unit ?_
  have := lmF_affine (𝓕 := M.filt) (P := M.P) (T := M.T)
    (c1 := fun s => chj M j s * Ah M s * L)
    (c2 := fun s => -(chj M j s * (Ah M s + Bh M s) * Zc M k s))
    (((hchm j).mul hAhm).mul measurable_const)
    ((((hchm j).mul (hAhm.add hBhm)).mul (Zc_meas M hM k)).neg)
    (C1 := K * (K / δ ^ 2) * |L|) (C2 := K * (K / δ ^ 2 + K / δ) * CZ) ?_ ?_ (S_lmF M hM m)
  · have e : (fun s ω => cb M k L j s ω ()) = fun s ω => chj M j s * Ah M s * L
        + -(chj M j s * (Ah M s + Bh M s) * Zc M k s) * M.S s ω := by
      funext s ω; simp only [cb, Z_eq]; ring
    rw [e]; exact this
  · intro s
    by_cases hs : s ≤ M.T
    · rw [abs_mul, abs_mul]
      gcongr
      · exact hch j s
      · exact hAh s hs
    · rw [(hzero s (not_le.1 hs)).2 j]; simp only [zero_mul, abs_zero]; positivity
  · intro s
    by_cases hs : s ≤ M.T
    · rw [abs_neg, abs_mul, abs_mul]
      gcongr
      · exact hch j s
      · exact (abs_add_le _ _).trans (add_le_add (hAh s hs) (hBh s hs))
      · exact hZb s hs
    · rw [(hzero s (not_le.1 hs)).2 j]; simp only [zero_mul, neg_zero, abs_zero]; positivity

theorem x_exists (M : Market Ω) (hM : M.Standing) (k L : ℝ) :
    ∃ x, SolvesSDE M.filt M.P M.T M.BE (fun _ : Unit => 0)
      (fun s ω z => Ab M s ω *ᵥ z + ab M k L s ω)
      (fun j s ω z => Cb M j s ω *ᵥ z + cb M k L j s ω) x ∧ AllMom M.P M.T x := by
  have hP : IsProbabilityMeasure M.P := hM.1
  obtain ⟨K, δ, hK, hδ, hmh, hch, hAh, hBh, hzero, -⟩ := coef_bd M hM
  obtain ⟨hmhm, hchm, hAhm, hBhm⟩ := coef_meas M hM
  have hbL := lin_lipCoeff (𝓕 := M.filt) (P := M.P) (T := M.T) (A := Ab M) (a := ab M k L)
    (L := K * (K / δ ^ 2)) (fun _ _ => prog_det (f := fun s => -(mh M s * Ah M s))
      (hmhm.mul hAhm).neg) (fun s ω _ _ => ?_) (fun m => ab_lmF M hM k L m)
  have hcL : ∀ j, LipCoeff M.filt M.P M.T (fun s ω z => Cb M j s ω *ᵥ z + cb M k L j s ω)
      (Fintype.card Unit * |K * (K / δ ^ 2)|) := fun j =>
    lin_lipCoeff (𝓕 := M.filt) (P := M.P) (T := M.T) (A := Cb M j) (a := cb M k L j)
      (L := K * (K / δ ^ 2)) (fun _ _ => prog_det (f := fun s => -(chj M j s * Ah M s))
        ((hchm j).mul hAhm).neg) (fun s ω _ _ => by
          show |-(chj M j s * Ah M s)| ≤ _
          by_cases hs : s ≤ M.T
          · rw [abs_neg, abs_mul]
            exact mul_le_mul (hch j s) (hAh s hs) (abs_nonneg _) hK
          · rw [(hzero s (not_le.1 hs)).2 j]; simp only [zero_mul, neg_zero, abs_zero]
            positivity) (fun m => cb_lmF M hM k L j m)
  · exact Peng1990.SMP.sde_exists M.hBE (fun _ => 0) hbL hcL
  · show |-(mh M s * Ah M s)| ≤ _
    by_cases hs : s ≤ M.T
    · rw [abs_neg, abs_mul]
      exact mul_le_mul (hmh s) (hAh s hs) (abs_nonneg _) hK
    · rw [(hzero s (not_le.1 hs)).1]; simp only [zero_mul, neg_zero, abs_zero]; positivity

theorem main (M : Market Ω) (hM : M.Standing) (k L : ℝ) :
    ∃ Gs : ℝ≥0 → Ω → ℝ, M.SolvesEq10 k L Gs ∧ ∀ t ≤ M.T, MemLp (Gs t) 2 M.P := by
  have hP : IsProbabilityMeasure M.P := hM.1
  obtain ⟨K, δ, hK, hδ, hmh, hch, hAh, hBh, hzero, hch2, hmhe, hche, hv0⟩ := coef_bd M hM
  obtain ⟨hmhm, hchm, hAhm, hBhm⟩ := coef_meas M hM
  have hvm : Measurable M.v := hM.2.2.2.2.2.1
  obtain ⟨x, hx, hmom⟩ := x_exists M hM k L
  let Gs : ℝ≥0 → Ω → ℝ := fun t ω => x t ω ()
  have hGp : IsStronglyProgressive M.filt Gs := prog_apply hx.1 ()
  have hbrp : IsStronglyProgressive M.filt (fun s ω => br M k L s ω (Gs s ω)) :=
    ((prog_det hAhm).mul (((isStronglyProgressive_const _ L).sub (Z_prog M hM k)).sub hGp)).sub
      ((prog_det hBhm).mul (Z_prog M hM k))
  have hcL2 : ∀ j, L2F M.filt M.P M.T (fun s ω => chj M j s * br M k L s ω (Gs s ω)) := by
    intro j
    obtain ⟨J, hJ, -⟩ := hx.2.2
    have h : L2F M.filt M.P M.T (fun s ω => (Cb M j s ω *ᵥ x s ω + cb M k L j s ω) ()) :=
      (hJ () j).1
    simpa only [c_eval] using h
  have hzt : LmF M.filt M.P M.T 2
      (fun s ω => if s ≤ M.T then br M k L s ω (Gs s ω) else 0) := by
    refine lmF_of_bound (α := ENNReal.ofReal (1 / δ ^ 2)) (β := ENNReal.ofReal (1 / δ ^ 2))
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (prog_trunc hbrp M.T) (hcL2 0) (hcL2 1)
      fun s ω => ?_
    split_ifs with hs
    · apply enorm_sq_le (by positivity)
      have h2 := hch2 s hs
      set b := br M k L s ω (Gs s ω)
      have e : 1 / δ ^ 2 * (chj M 0 s * b) ^ 2 + 1 / δ ^ 2 * (chj M 1 s * b) ^ 2
          = 1 / δ ^ 2 * ((chj M 0 s ^ 2 + chj M 1 s ^ 2) * b ^ 2) := by ring
      rw [e]
      calc b ^ 2 = 1 / δ ^ 2 * (δ ^ 2 * b ^ 2) := by field_simp
        _ ≤ 1 / δ ^ 2 * ((chj M 0 s ^ 2 + chj M 1 s ^ 2) * b ^ 2) := by gcongr
    · simp
  have hfb : ∀ s ω, M.F s ω ≠ 0 →
      M.feedback k L Gs s ω * M.F s ω = br M k L s ω (Gs s ω) := by
    intro s ω h; rw [feedback_eq]; field_simp
  have hTS : M.IsTradingStrategy (M.feedback k L Gs) := by
    refine ⟨(prog_inv (F_prog M hM)).mul hbrp, ?_⟩
    refine lt_of_le_of_lt (le_of_eq ?_) hzt.2
    refine lintegral_congr_ae ?_
    filter_upwards [F_pos_ae_ae M hM] with ω hω
    refine lintegral_congr_ae ?_
    filter_upwards [hω, ae_restrict_mem measurableSet_Icc] with s hs1 hs2
    rw [hfb _ _ hs1.ne', if_pos (toNNReal_le_of_mem hs2)]
  have hGain : M.IsGain (M.feedback k L Gs) Gs := by
    refine ito_congr' hx ?_ ?_ ?_
    · filter_upwards [F_pos_ae_ae M hM] with ω hω
      filter_upwards [hω, ae_restrict_mem measurableSet_Icc] with s hs1 hs2
      funext u
      show M.feedback k L Gs s.toNNReal ω * M.m s.toNNReal * M.F s.toNNReal ω
        = (Ab M s.toNNReal ω *ᵥ x s.toNNReal ω + ab M k L s.toNNReal ω) u
      rw [b_eval, hmhe _ (toNNReal_le_of_mem hs2)]
      have := hfb _ _ hs1.ne'
      calc M.feedback k L Gs s.toNNReal ω * M.m s.toNNReal * M.F s.toNNReal ω
          = M.m s.toNNReal * (M.feedback k L Gs s.toNNReal ω * M.F s.toNNReal ω) := by ring
        _ = _ := by rw [this]
    · intro i j
      refine ⟨((((prog_inv (F_prog M hM)).mul hbrp).mul (prog_det hvm)).mul (F_prog M hM)).mul
        (prog_det (xiLoad_meas M hM j)), ?_⟩
      refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := K ^ 2)) hTS.2)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun ω => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
      apply enorm_sq_le_mul (sq_nonneg K)
      have hc := hch j s.toNNReal
      rw [hche j _ (toNNReal_le_of_mem hs)] at hc
      have hc2 : (M.v s.toNNReal * M.xiLoad j s.toNNReal) ^ 2 ≤ K ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc 2
      calc (M.feedback k L Gs s.toNNReal ω * M.v s.toNNReal * M.F s.toNNReal ω
            * M.xiLoad j s.toNNReal) ^ 2
          = (M.v s.toNNReal * M.xiLoad j s.toNNReal) ^ 2
            * (M.feedback k L Gs s.toNNReal ω * M.F s.toNNReal ω) ^ 2 := by ring
        _ ≤ K ^ 2 * (M.feedback k L Gs s.toNNReal ω * M.F s.toNNReal ω) ^ 2 :=
          mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)
    · intro i j
      filter_upwards [F_pos_prod M hM, ae_fst_mem (ν := M.P) (M.T : ℝ)] with q hq1 hq2
      show (Cb M j q.1.toNNReal q.2 *ᵥ x q.1.toNNReal q.2 + cb M k L j q.1.toNNReal q.2) i
        = M.feedback k L Gs q.1.toNNReal q.2 * M.v q.1.toNNReal * M.F q.1.toNNReal q.2
          * M.xiLoad j q.1.toNNReal
      rw [c_eval, hche j _ (toNNReal_le_of_mem hq2)]
      have := hfb _ _ hq1.ne'
      calc M.v q.1.toNNReal * M.xiLoad j q.1.toNNReal * br M k L q.1.toNNReal q.2 (x q.1.toNNReal q.2 ())
          = M.v q.1.toNNReal * M.xiLoad j q.1.toNNReal
            * (M.feedback k L Gs q.1.toNNReal q.2 * M.F q.1.toNNReal q.2) := by rw [this]
        _ = _ := by ring
  refine ⟨Gs, ⟨hTS, hGain⟩, fun t ht => ?_⟩
  refine memLp2_of_lintegral
    (((hGp.stronglyAdapted t).mono (M.filt.le t)).aestronglyMeasurable) ?_
  refine lt_of_le_of_lt ?_ (hmom 2)
  refine le_trans (le_of_eq ?_)
    (le_iSup₂ (f := fun t (_ : t ≤ M.T) => ∫⁻ ω, ‖x t ω‖ₑ ^ 2 ∂M.P) t ht)
  refine lintegral_congr fun ω => ?_
  rw [unit_enorm]

end Market

end DuffieHedge.Optimal.EX

theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : DuffieHedge.Optimal.Market Ω)
    (hM : M.Standing) (k L : ℝ) :
    ∃ Gs : ℝ≥0 → Ω → ℝ, M.SolvesEq10 k L Gs ∧ ∀ t ≤ M.T, MemLp (Gs t) 2 M.P :=
  DuffieHedge.Optimal.EX.main M hM k L
