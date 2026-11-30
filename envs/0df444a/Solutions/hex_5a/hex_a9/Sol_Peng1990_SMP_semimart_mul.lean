-- Prove2me | solution 1 for Peng1990.SMP.semimart_mul
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:40:20.633637+00:00
-- url     : https://prove2.me/submissions/e3ed3d90-6f42-44ff-8597-1c756bb12133

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc
import Theorems.hex_5b.hex_2a.Thm_Peng1990_SMP_ito_add_B
import Theorems.hex_4d.hex_be.Thm_Peng1990_SMP_ito_condExp_cov
import Theorems.hex_20.hex_5b.Thm_Peng1990_SMP_ito_condExp_increment
import Theorems.hex_b7.hex_3b.Thm_Peng1990_SMP_ito_congr_integrand
import Theorems.hex_65.hex_75.Thm_Peng1990_SMP_ito_exists
import Theorems.hex_d9.hex_b6.Thm_Peng1990_SMP_ito_isometry
import Theorems.hex_83.hex_c2.Thm_Peng1990_SMP_ito_memLp
import Theorems.hex_78.hex_fd.Thm_Peng1990_SMP_ito_moment
import Theorems.hex_50.hex_0b.Thm_Peng1990_SMP_ito_moment_memLp
import Theorems.hex_33.hex_22.Thm_Peng1990_SMP_ito_smul
import Theorems.hex_17.hex_7f.Thm_Peng1990_SMP_ito_zero_at_zero
import Theorems.hex_71.hex_85.Thm_Peng1990_SMP_semimart_momBdd2
import Theorems.hex_e1.hex_23.Thm_Peng1990_SMP_semimart_moment

section
open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix

namespace Peng1990.SMP

namespace ProdRule

section Generic

variable {α : Type*} [MeasurableSpace α]

theorem sq_integral_le {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ x, f x ^ 2 ∂μ := by
  set c := μ.real Set.univ with hcdef
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := Set.univ)) with hc | hc
  · have hμ : μ = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      have := (measureReal_eq_zero_iff (μ := μ) (s := Set.univ)).1 hc.symm
      exact this
    simp [hμ]
  · set F := ∫ x, f x ∂μ
    set m := F / c
    have h0 : 0 ≤ ∫ x, (f x - m) ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
    have e : (fun x => (f x - m) ^ 2) = fun x => (f x ^ 2 - (2 * m) * f x) + m ^ 2 := by
      funext x; ring
    have hint : ∫ x, (f x - m) ^ 2 ∂μ = ∫ x, f x ^ 2 ∂μ - 2 * m * F + m ^ 2 * c := by
      rw [e, integral_add (f := fun x => f x ^ 2 - (2 * m) * f x) (g := fun _ => m ^ 2)
        (hf2.sub (hf.const_mul _)) (integrable_const _),
        integral_sub (f := fun x => f x ^ 2) (g := fun x => (2 * m) * f x) hf2 (hf.const_mul _),
        integral_const_mul, integral_const, smul_eq_mul]
      ring
    rw [hint] at h0
    have hm : m * c = F := div_mul_cancel₀ F hc.ne'
    nlinarith [hm]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem integral_abs_le_sqrt {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, |f ω| ∂P ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) := by
  have h1 : Integrable (fun ω => |f ω|) P := (hf.integrable one_le_two).abs
  have h2 : Integrable (fun ω => |f ω| ^ 2) P := by
    simpa [sq_abs] using hf.integrable_sq
  have := sq_integral_le h1 h2
  simp only [probReal_univ, one_mul, sq_abs] at this
  exact Real.le_sqrt_of_sq_le this

theorem ce_mul_eq {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {X Z W : Ω → ℝ}
    (hX : StronglyMeasurable[m] X) (hXZ : Integrable (fun ω => X ω * Z ω) P)
    (hZ : Integrable Z P) (hXW : Integrable (fun ω => X ω * W ω) P) (hW : Integrable W P)
    (h : P[Z | m] =ᵐ[P] P[W | m]) :
    ∫ ω, X ω * Z ω ∂P = ∫ ω, X ω * W ω ∂P := by
  have e1 : ∫ ω, X ω * Z ω ∂P = ∫ ω, (X * P[Z | m]) ω ∂P := by
    rw [← integral_condExp hm (f := fun ω => X ω * Z ω)]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hX hXZ hZ)
  have e2 : ∫ ω, X ω * W ω ∂P = ∫ ω, (X * P[W | m]) ω ∂P := by
    rw [← integral_condExp hm (f := fun ω => X ω * W ω)]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hX hXW hW)
  rw [e1, e2]
  refine integral_congr_ae ?_
  filter_upwards [h] with ω hω
  simp [hω]

theorem md_sum_sq {m : ℕ → MeasurableSpace Ω} (hm : ∀ i, m i ≤ mΩ) (hmono : Monotone m)
    (D : ℕ → Ω → ℝ) (hD2 : ∀ i, MemLp (D i) 2 P)
    (hDm : ∀ i, StronglyMeasurable[m (i + 1)] (D i)) (hD0 : ∀ i, P[D i | m i] =ᵐ[P] 0)
    (N : ℕ) :
    ∫ ω, (∑ i ∈ Finset.range N, D i ω) ^ 2 ∂P = ∑ i ∈ Finset.range N, ∫ ω, D i ω ^ 2 ∂P := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hS2 : MemLp (fun ω => ∑ i ∈ Finset.range N, D i ω) 2 P :=
      memLp_finsetSum _ (fun i _ => hD2 i)
    have hSm : StronglyMeasurable[m N] (fun ω => ∑ i ∈ Finset.range N, D i ω) := by
      refine Finset.stronglyMeasurable_fun_sum _ (fun i hi => ?_)
      exact (hDm i).mono (hmono (Finset.mem_range.1 hi))
    have hcross : ∫ ω, (∑ i ∈ Finset.range N, D i ω) * D N ω ∂P = 0 := by
      have := ce_mul_eq (hm N) hSm (hS2.integrable_mul (hD2 N))
        ((hD2 N).integrable one_le_two) (W := fun _ => 0) (by simp) (integrable_const _)
        (by filter_upwards [hD0 N] with ω hω; simp [hω, condExp_const (hm N)])
      simpa using this
    simp_rw [Finset.sum_range_succ]
    have e : (fun ω => (∑ i ∈ Finset.range N, D i ω + D N ω) ^ 2) =
        fun ω => ((∑ i ∈ Finset.range N, D i ω) ^ 2
          + 2 * ((∑ i ∈ Finset.range N, D i ω) * D N ω)) + D N ω ^ 2 := by
      funext ω; ring
    rw [e, integral_add, integral_add, integral_const_mul, hcross, ih]
    · ring
    · exact hS2.integrable_sq
    · exact (hS2.integrable_mul (hD2 N)).const_mul _
    · exact hS2.integrable_sq.add ((hS2.integrable_mul (hD2 N)).const_mul _)
    · exact (hD2 N).integrable_sq

end Generic

instance holder442 : ENNReal.HolderTriple 4 4 2 := ⟨by
  rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
    ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩

instance holder221 : ENNReal.HolderTriple 2 2 1 := ⟨by
  rw [← ENNReal.add_halves (1 : ℝ≥0∞)⁻¹]; simp⟩

section Prog

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem prog_sm {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {φ : ℝ≥0 → Ω → E} (h : IsStronglyProgressive 𝓕 φ) :
    StronglyMeasurable (fun q : ℝ × Ω => φ q.1.toNNReal q.2) := by
  have hn : ∀ n : ℕ, StronglyMeasurable
      (fun q : ℝ × Ω => φ (min q.1.toNNReal (n : ℝ≥0)) q.2) := by
    intro n
    have hg : @Measurable (ℝ × Ω) (Set.Iic (n : ℝ≥0) × Ω) _
        (Subtype.instMeasurableSpace.prod (𝓕 (n : ℝ≥0)))
        (fun q : ℝ × Ω => ((⟨min q.1.toNNReal (n : ℝ≥0), Set.mem_Iic.2 (min_le_right _ _)⟩ :
          Set.Iic (n : ℝ≥0)), q.2)) := by
      refine Measurable.prodMk ?_ ?_
      · exact (measurable_fst.real_toNNReal.min measurable_const).subtype_mk
      · exact measurable_snd.mono le_rfl (𝓕.le _)
    exact (h (n : ℝ≥0)).comp_measurable hg
  refine stronglyMeasurable_of_tendsto atTop hn ?_
  rw [tendsto_pi_nhds]; intro q
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈q.1⌉₊] with n hn
  have : q.1.toNNReal ≤ (n : ℝ≥0) := by
    rw [Real.toNNReal_le_iff_le_coe]
    exact (Nat.le_ceil q.1).trans (by exact_mod_cast hn)
  simp [min_eq_left this]

theorem prog_sm_comp {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {φ : ℝ≥0 → Ω → E} (h : IsStronglyProgressive 𝓕 φ) {f : ℝ → ℝ} (hf : Measurable f) :
    StronglyMeasurable (fun q : ℝ × Ω => φ (f q.1).toNNReal q.2) :=
  (prog_sm h).comp_measurable (hf.prodMap measurable_id)

theorem prog_section {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {φ : ℝ≥0 → Ω → E} (h : IsStronglyProgressive 𝓕 φ) (ω : Ω) :
    StronglyMeasurable (fun s : ℝ => φ s.toNNReal ω) :=
  (prog_sm h).comp_measurable measurable_prodMk_right

variable {P : Measure Ω} [IsProbabilityMeasure P]

noncomputable abbrev ρ (P : Measure Ω) (T : ℝ≥0) : Measure (ℝ × Ω) :=
  (volume.restrict (Set.Icc (0 : ℝ) T)).prod P

instance (T : ℝ≥0) : IsFiniteMeasure (ρ P T) := by
  unfold ρ; infer_instance

theorem lmf_memLp {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {φ : ℝ≥0 → Ω → E} {m : ℕ} (hm : 1 ≤ m) (h : LmF 𝓕 P T m φ) :
    MemLp (fun q : ℝ × Ω => φ q.1.toNNReal q.2) m (ρ P T) := by
  refine ⟨(prog_sm h.1).aestronglyMeasurable, ?_⟩
  have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hm0 (by simp)]
  simp only [ENNReal.toReal_natCast, ENNReal.rpow_natCast]
  rw [lintegral_prod_symm _ ((prog_sm h.1).aestronglyMeasurable.enorm.pow_const _)]
  exact h.2

theorem lmf_of_memLp {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {φ : ℝ≥0 → Ω → E} {m : ℕ} (hm : 1 ≤ m) (hp : IsStronglyProgressive 𝓕 φ)
    (h : MemLp (fun q : ℝ × Ω => φ q.1.toNNReal q.2) m (ρ P T)) : LmF 𝓕 P T m φ := by
  refine ⟨hp, ?_⟩
  have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have h2 := h.2
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hm0 (by simp)] at h2
  simp only [ENNReal.toReal_natCast, ENNReal.rpow_natCast] at h2
  rw [lintegral_prod_symm _ ((prog_sm hp).aestronglyMeasurable.enorm.pow_const _)] at h2
  exact h2

theorem momBdd_lmf {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {X : ℝ≥0 → Ω → E} {m : ℕ} (hp : IsStronglyProgressive 𝓕 X) (h : MomBdd P T m X) :
    LmF 𝓕 P T m X := by
  refine ⟨hp, ?_⟩
  set C := ⨆ t ≤ T, ∫⁻ ω, ‖X t ω‖ₑ ^ m ∂P
  have hmeas : Measurable (fun q : ℝ × Ω => ‖X q.1.toNNReal q.2‖ₑ ^ m) :=
    ((prog_sm hp).enorm.pow_const _)
  rw [← lintegral_prod_symm' _ hmeas, lintegral_prod _ hmeas.aemeasurable]
  calc ∫⁻ s, ∫⁻ ω, ‖X s.toNNReal ω‖ₑ ^ m ∂P ∂(volume.restrict (Set.Icc (0 : ℝ) T))
      ≤ ∫⁻ s, C ∂(volume.restrict (Set.Icc (0 : ℝ) T)) := by
        refine setLIntegral_mono measurable_const (fun s hs => ?_)
        exact le_iSup₂ (f := fun t (_ : t ≤ T) => ∫⁻ ω, ‖X t ω‖ₑ ^ m ∂P) s.toNNReal
          (by rw [Real.toNNReal_le_iff_le_coe]; exact hs.2)
    _ < ⊤ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top h (by simp [Real.volume_Icc])

theorem momBdd_memLp {E : Type*} [NormedAddCommGroup E] {T : ℝ≥0}
    {X : ℝ≥0 → Ω → E} {m : ℕ} (hm : 1 ≤ m) (h : MomBdd P T m X) {t : ℝ≥0} (ht : t ≤ T)
    (hX : AEStronglyMeasurable (X t) P) : MemLp (X t) m P := by
  refine ⟨hX, ?_⟩
  have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hm0 (by simp)]
  simp only [ENNReal.toReal_natCast, ENNReal.rpow_natCast]
  exact lt_of_le_of_lt (le_iSup₂ (f := fun t (_ : t ≤ T) => ∫⁻ ω, ‖X t ω‖ₑ ^ m ∂P) t ht) h

theorem l2f_ae_intOn {𝓕 : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {a : ℝ≥0 → Ω → ℝ}
    (ha : L2F 𝓕 P T a) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ => a s.toNNReal ω) (Set.Icc 0 T) := by
  have hmeas : Measurable (fun q : ℝ × Ω => ‖a q.1.toNNReal q.2‖ₑ ^ 2) :=
    ((prog_sm ha.1).measurable.enorm.pow_const _)
  have hF : Measurable (fun ω => ∫⁻ s in Set.Icc (0 : ℝ) T, ‖a s.toNNReal ω‖ₑ ^ 2) :=
    hmeas.lintegral_prod_left'
  filter_upwards [ae_lt_top hF ha.2.ne] with ω hω
  refine ⟨(prog_section ha.1 ω).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  calc ∫⁻ s in Set.Icc (0 : ℝ) T, ‖a s.toNNReal ω‖ₑ
      ≤ ∫⁻ s in Set.Icc (0 : ℝ) T, (1 + ‖a s.toNNReal ω‖ₑ ^ 2) := by
        refine lintegral_mono (fun s => ?_)
        rcases le_total ‖a s.toNNReal ω‖ₑ 1 with h | h
        · exact h.trans le_self_add
        · calc ‖a s.toNNReal ω‖ₑ = ‖a s.toNNReal ω‖ₑ ^ 1 := (pow_one _).symm
            _ ≤ ‖a s.toNNReal ω‖ₑ ^ 2 := pow_le_pow_right₀ h (by norm_num)
            _ ≤ _ := le_add_self
    _ < ⊤ := by
        rw [lintegral_add_left measurable_const, lintegral_const]
        exact ENNReal.add_lt_top.2 ⟨by simp [Real.volume_Icc], hω⟩

end Prog

section Semi

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0}

private theorem prodRule_itoAdd (hB : IsStdBrownian P B) {T : ℝ≥0} {j : Fin d}
    {H H' J J' : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H J)
    (hJ' : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H' J') :
    IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j)
      (fun s ω => H s ω + H' s ω) (fun t ω => J t ω + J' t ω) :=
  ito_add_B hB hJ hJ'

theorem Icc_Ioc_disj {s u : ℝ} : Disjoint (Set.Icc 0 s) (Set.Ioc s u) :=
  Set.disjoint_left.2 fun _ hx hx' => absurd hx.2 (not_le.2 hx'.1)

theorem sm_incr {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {X0 : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ}
    {J : Fin d → ℝ≥0 → Ω → ℝ} (ha : L2F 𝓕 P T a)
    (heq : ∀ t ≤ T, ∀ᵐ ω ∂P,
      X t ω = X0 ω + (∫ s in Set.Icc (0 : ℝ) t, a s.toNNReal ω) + ∑ j, J j t ω)
    {s u : ℝ≥0} (hsu : s ≤ u) (hu : u ≤ T) :
    ∀ᵐ ω ∂P, X u ω - X s ω =
      (∫ r in Set.Ioc (s : ℝ) u, a r.toNNReal ω) + ∑ j, (J j u ω - J j s ω) := by
  filter_upwards [heq u hu, heq s (hsu.trans hu), l2f_ae_intOn ha] with ω h1 h2 h3
  have hI : IntegrableOn (fun r : ℝ => a r.toNNReal ω) (Set.Icc 0 (u : ℝ)) :=
    h3.mono_set (Set.Icc_subset_Icc le_rfl (by exact_mod_cast hu))
  rw [h1, h2, ← Set.Icc_union_Ioc_eq_Icc (by positivity : (0 : ℝ) ≤ s)
    (by exact_mod_cast hsu : (s : ℝ) ≤ u),
    setIntegral_union Icc_Ioc_disj measurableSet_Ioc
      (hI.mono_set (Set.Icc_subset_Icc le_rfl (by exact_mod_cast hsu)))
      (hI.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc
        (by positivity) le_rfl)))]
  rw [Finset.sum_sub_distrib]; ring

noncomputable def cut (u : ℝ≥0) (H : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun r ω => if u < r then H r ω else 0

theorem cut_prog {𝓕 : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyProgressive 𝓕 H)
    (u : ℝ≥0) : IsStronglyProgressive 𝓕 (cut u H) := by
  intro i
  have hs : MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 i)]
      {p : Set.Iic i × Ω | u < (p.1 : ℝ≥0)} :=
    measurable_fst (measurableSet_lt measurable_const measurable_subtype_coe)
  exact StronglyMeasurable.ite hs (hH i) stronglyMeasurable_const

theorem cut_enorm_le (u : ℝ≥0) (H : ℝ≥0 → Ω → ℝ) (r : ℝ≥0) (ω : Ω) :
    ‖cut u H r ω‖ₑ ≤ ‖H r ω‖ₑ := by
  unfold cut; split_ifs <;> simp

theorem cut_lmf {𝓕 : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → ℝ} {m : ℕ} (hH : LmF 𝓕 P T m H)
    (u : ℝ≥0) : LmF 𝓕 P T m (cut u H) := by
  refine ⟨cut_prog hH.1 u, lt_of_le_of_lt ?_ hH.2⟩
  refine lintegral_mono (fun ω => lintegral_mono (fun r => ?_))
  exact pow_le_pow_left₀ (by positivity) (cut_enorm_le u H _ ω) m

theorem cut_eq_zero {u : ℝ≥0} {H : ℝ≥0 → Ω → ℝ} {r : ℝ} (hr : r ≤ u) (ω : Ω) :
    cut u H r.toNNReal ω = 0 := by
  unfold cut
  rw [if_neg]
  rw [not_lt, Real.toNNReal_le_iff_le_coe]; exact hr

theorem cut_eq_self {u : ℝ≥0} {H : ℝ≥0 → Ω → ℝ} {r : ℝ} (hr : (u : ℝ) < r) (ω : Ω) :
    cut u H r.toNNReal ω = H r.toNNReal ω := by
  unfold cut
  rw [if_pos]
  exact Real.lt_toNNReal_iff_coe_lt.2 hr

theorem ae_zero_of_integral_sq {Z : Ω → ℝ} (hZ : MemLp Z 2 P) (h : ∫ ω, Z ω ^ 2 ∂P = 0) :
    Z =ᵐ[P] 0 := by
  have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (Z ω)) hZ.integrable_sq).1 h
  filter_upwards [this] with ω hω
  simpa using hω

theorem inc_ito (hB : IsStdBrownian P B) {j : Fin d} {H J : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H J)
    {u s : ℝ≥0} (hus : u ≤ s) (hs : s ≤ T) :
    ∃ J', IsItoIntegral (brownianFiltration hB) P T (fun r ω => B r ω j) (cut u H) J' ∧
      (fun ω => J s ω - J u ω) =ᵐ[P] J' s := by
  have hG : L2F (brownianFiltration hB) P T (cut u H) := cut_lmf (m := 2) hJ.1 u
  obtain ⟨J', hJ', -⟩ := ito_exists hB j hG
  refine ⟨J', hJ', ?_⟩
  have hu : u ≤ T := hus.trans hs

  have hJ'u : J' u =ᵐ[P] 0 := by
    refine ae_zero_of_integral_sq (ito_memLp hB hJ' hu) ?_
    have := ito_isometry hB hJ' hJ' hu
    simp only [if_true] at this
    rw [show (fun ω => J' u ω ^ 2) = fun ω => J' u ω * J' u ω by funext ω; ring, this]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ω => ?_)
    refine setIntegral_eq_zero_of_forall_eq_zero (fun r hr => ?_)
    simp [cut_eq_zero hr.2 ω]

  have hL := prodRule_itoAdd hB hJ (ito_smul hJ' (-1))
  set L : ℝ≥0 → Ω → ℝ := fun t ω => J t ω + -1 * J' t ω with hLdef
  set F : ℝ≥0 → Ω → ℝ := fun s ω => H s ω + -1 * cut u H s ω with hFdef
  have hFz : ∀ r : ℝ, (u : ℝ) < r → ∀ ω, F r.toNNReal ω = 0 := by
    intro r hr ω; simp [hFdef, cut_eq_self hr ω]
  have hLs := ito_memLp hB hL hs
  have hLu := ito_memLp hB hL hu
  have iss := ito_isometry hB hL hL hs
  have iuu := ito_isometry hB hL hL hu
  simp only [if_true] at iss iuu
  have hsame : ∫ ω, ∫ r in Set.Icc (0 : ℝ) s, F r.toNNReal ω * F r.toNNReal ω ∂volume ∂P =
      ∫ ω, ∫ r in Set.Icc (0 : ℝ) u, F r.toNNReal ω * F r.toNNReal ω ∂volume ∂P := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
      (Set.Icc_subset_Icc le_rfl (by exact_mod_cast hus)) (fun r hr => ?_)
    have : (u : ℝ) < r := lt_of_not_ge (fun h => hr.2 ⟨hr.1.1, h⟩)
    simp [hFz r this ω]
  have hcross : ∫ ω, L u ω * (L s ω - L u ω) ∂P = 0 := by
    have hm := (brownianFiltration hB).le u
    have hce := ito_condExp_increment hB hL hus hs
    have := ce_mul_eq hm (hL.2.1 u) (hLu.integrable_mul (hLs.sub hLu))
      ((hLs.sub hLu).integrable one_le_two) (W := fun _ => 0) (by simp) (integrable_const _)
      (by filter_upwards [hce] with ω hω; rw [condExp_const hm]; exact hω)
    simpa using this
  have hLeq : (fun ω => L s ω - L u ω) =ᵐ[P] 0 := by
    refine ae_zero_of_integral_sq (hLs.sub hLu) ?_
    have e : (fun ω => (L s ω - L u ω) ^ 2) = fun ω =>
        L s ω * L s ω - 2 * (L u ω * (L s ω - L u ω)) - L u ω * L u ω := by
      funext ω; ring
    rw [e, integral_sub, integral_sub, integral_const_mul, hcross, iss, iuu, hsame]
    · ring
    · exact hLs.integrable_mul hLs
    · exact (hLu.integrable_mul (hLs.sub hLu)).const_mul _
    · exact (hLs.integrable_mul hLs).sub ((hLu.integrable_mul (hLs.sub hLu)).const_mul _)
    · exact hLu.integrable_mul hLu
  filter_upwards [hLeq, hJ'u] with ω h1 h2
  simp only [hLdef, Pi.zero_apply] at h1 h2
  linarith

end Semi

section Tools

variable {α : Type*} [MeasurableSpace α]

theorem ofReal_integral_le {μ : Measure α} (g : α → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ENNReal.ofReal (∫ x, g x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
  by_cases hi : Integrable g μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hg)]
  · rw [integral_undef hi]; simp

theorem enorm_pow_eq_ofReal (x : ℝ) (k : ℕ) : ‖x‖ₑ ^ k = ENNReal.ofReal (|x| ^ k) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs]

theorem rpow_half_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

theorem lintegral_sq_le {μ : Measure α} (f : α → ℝ≥0∞) (hf : AEMeasurable f μ) :
    (∫⁻ x, f x ∂μ) ^ 2 ≤ μ Set.univ * ∫⁻ x, f x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at h
  calc (∫⁻ x, f x ∂μ) ^ 2
      ≤ ((∫⁻ x, f x ^ (2:ℝ) ∂μ) ^ (1 / 2 : ℝ) * μ Set.univ ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h 2
    _ = μ Set.univ * ∫⁻ x, f x ^ 2 ∂μ := by
        rw [mul_pow, rpow_half_sq, rpow_half_sq, mul_comm]
        simp only [ENNReal.rpow_two]

theorem pow4_integral_le {μ : Measure α} {S : Set α} (f : α → ℝ)
    (hf : AEStronglyMeasurable f (μ.restrict S)) :
    ‖∫ s in S, f s ∂μ‖ₑ ^ 4 ≤ μ S ^ 3 * ∫⁻ s in S, ‖f s‖ₑ ^ 4 ∂μ := by
  have h1 := enorm_integral_le_lintegral_enorm (μ := μ.restrict S) f
  have h2 := lintegral_sq_le (μ := μ.restrict S) (fun s => ‖f s‖ₑ) hf.enorm
  have h3 := lintegral_sq_le (μ := μ.restrict S) (fun s => ‖f s‖ₑ ^ 2) (hf.enorm.pow_const 2)
  rw [Measure.restrict_apply_univ] at h2 h3
  have e4 : ∀ x : ℝ≥0∞, (x ^ 2) ^ 2 = x ^ 4 := fun x => by ring
  simp only [e4] at h3
  calc ‖∫ s in S, f s ∂μ‖ₑ ^ 4 = (‖∫ s in S, f s ∂μ‖ₑ ^ 2) ^ 2 := (e4 _).symm
    _ ≤ ((∫⁻ s in S, ‖f s‖ₑ ∂μ) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) h1 2) 2
    _ ≤ (μ S * ∫⁻ s in S, ‖f s‖ₑ ^ 2 ∂μ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    _ = μ S ^ 2 * (∫⁻ s in S, ‖f s‖ₑ ^ 2 ∂μ) ^ 2 := mul_pow _ _ _
    _ ≤ μ S ^ 2 * (μ S * ∫⁻ s in S, ‖f s‖ₑ ^ 4 ∂μ) := by gcongr
    _ = _ := by ring

theorem mul_le_split (x y e : ℝ≥0∞) (he0 : e ≠ 0) (het : e ≠ ⊤) :
    x * y ≤ e⁻¹ * x ^ 2 + e * y ^ 2 := by
  rcases le_total x (e * y) with h | h
  · calc x * y ≤ e * y * y := by gcongr
      _ = e * y ^ 2 := by ring
      _ ≤ _ := le_add_self
  · have hy : y ≤ e⁻¹ * x := by
      calc y = e⁻¹ * (e * y) := by rw [← mul_assoc, ENNReal.inv_mul_cancel he0 het, one_mul]
        _ ≤ e⁻¹ * x := by gcongr
    calc x * y ≤ x * (e⁻¹ * x) := by gcongr
      _ = e⁻¹ * x ^ 2 := by ring
      _ ≤ _ := le_self_add

theorem add_pow_le' (a b : ℝ≥0∞) (m : ℕ) : (a + b) ^ m ≤ 2 ^ m * (a ^ m + b ^ m) := by
  have h1 : a + b ≤ 2 * max a b := by
    rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
  calc (a + b) ^ m ≤ (2 * max a b) ^ m := pow_le_pow_left' h1 m
    _ = 2 ^ m * (max a b) ^ m := mul_pow _ _ _
    _ ≤ 2 ^ m * (a ^ m + b ^ m) := by
      gcongr
      rcases le_total a b with h | h
      · rw [max_eq_right h]; exact le_add_self
      · rw [max_eq_left h]; exact le_self_add

theorem sum_pow_le {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) (m : ℕ) (hm : m ≠ 0) :
    (∑ i ∈ s, f i) ^ m ≤ 2 ^ (m * s.card) * ∑ i ∈ s, f i ^ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    calc (f a + ∑ i ∈ s, f i) ^ m ≤ 2 ^ m * (f a ^ m + (∑ i ∈ s, f i) ^ m) := add_pow_le' _ _ m
      _ ≤ 2 ^ m * (2 ^ (m * s.card) * f a ^ m + 2 ^ (m * s.card) * ∑ i ∈ s, f i ^ m) := by
        gcongr
        exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
      _ = 2 ^ (m * (s.card + 1)) * (f a ^ m + ∑ i ∈ s, f i ^ m) := by ring

theorem enorm_add_sum_pow4 {d : ℕ} (x : ℝ) (y : Fin d → ℝ) :
    ‖x + ∑ j, y j‖ₑ ^ 4 ≤ 2 ^ 4 * (‖x‖ₑ ^ 4 + 2 ^ (4 * d) * ∑ j, ‖y j‖ₑ ^ 4) := by
  calc ‖x + ∑ j, y j‖ₑ ^ 4 ≤ (‖x‖ₑ + ∑ j, ‖y j‖ₑ) ^ 4 :=
        pow_le_pow_left₀ (by positivity)
          ((enorm_add_le _ _).trans (by gcongr; exact enorm_sum_le _ _)) 4
    _ ≤ 2 ^ 4 * (‖x‖ₑ ^ 4 + (∑ j, ‖y j‖ₑ) ^ 4) := add_pow_le' _ _ 4
    _ ≤ _ := by
        gcongr
        simpa using sum_pow_le (Finset.univ : Finset (Fin d)) (fun j => ‖y j‖ₑ) 4 (by norm_num)

theorem cut_lint {u r : ℝ} (φ ψ : ℝ → ℝ≥0∞) (h0 : ∀ s, s ≤ u → φ s = 0)
    (h1 : ∀ s, u < s → φ s ≤ ψ s) :
    ∫⁻ s in Set.Icc 0 r, φ s ≤ ∫⁻ s in Set.Ioc u r, ψ s := by
  have hsub : Set.Icc 0 r ⊆ Set.Iic u ∪ Set.Ioc u r := by
    intro s hs
    rcases le_or_gt s u with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hs.2⟩
  have hA : ∫⁻ s in Set.Iic u, φ s ≤ 0 :=
    (setLIntegral_mono' measurableSet_Iic (fun s hs => (h0 s hs).le)).trans (by simp)
  have hB' : ∫⁻ s in Set.Ioc u r, φ s ≤ ∫⁻ s in Set.Ioc u r, ψ s :=
    setLIntegral_mono' measurableSet_Ioc (fun s hs => h1 s hs.1)
  have hU : ∫⁻ s in Set.Iic u ∪ Set.Ioc u r, φ s ≤
      (∫⁻ s in Set.Iic u, φ s) + ∫⁻ s in Set.Ioc u r, φ s := by
    apply lintegral_union_le
  calc ∫⁻ s in Set.Icc 0 r, φ s ≤ ∫⁻ s in Set.Iic u ∪ Set.Ioc u r, φ s := lintegral_mono_set hsub
    _ ≤ (∫⁻ s in Set.Iic u, φ s) + ∫⁻ s in Set.Ioc u r, φ s := hU
    _ ≤ 0 + ∫⁻ s in Set.Ioc u r, ψ s := add_le_add hA hB'
    _ = _ := zero_add _

end Tools

section Est

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0}

theorem ito_inc2 (hB : IsStdBrownian P B) {j : Fin d} {H J : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H J)
    {u r : ℝ≥0} (hur : u ≤ r) (hr : r ≤ T) :
    ∫⁻ ω, ‖J r ω - J u ω‖ₑ ^ 2 ∂P ≤
      ∫⁻ ω, ∫⁻ s in Set.Ioc (u : ℝ) r, ‖H s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P := by
  obtain ⟨J', hJ', hJJ'⟩ := inc_ito hB hJ hur hr
  have hmem := ito_memLp hB hJ' hr
  have iso := ito_isometry hB hJ' hJ' hr
  simp only [if_true] at iso
  have e1 : ∫⁻ ω, ‖J r ω - J u ω‖ₑ ^ 2 ∂P = ENNReal.ofReal (∫ ω, J' r ω * J' r ω ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal (f := fun ω => J' r ω * J' r ω)
      (hmem.integrable_mul hmem) (ae_of_all _ fun ω => mul_self_nonneg _)]
    refine lintegral_congr_ae ?_
    filter_upwards [hJJ'] with ω hω
    rw [hω, enorm_pow_eq_ofReal, pow_two, abs_mul_abs_self]
  rw [e1, iso]
  refine (ofReal_integral_le _ (fun ω => setIntegral_nonneg measurableSet_Icc
    (fun _ _ => mul_self_nonneg _))).trans ?_
  refine lintegral_mono (fun ω => ?_)
  refine (ofReal_integral_le _ (fun _ => mul_self_nonneg _)).trans ?_
  refine cut_lint _ _ (fun s hs => ?_) (fun s hs => ?_)
  · simp [cut_eq_zero hs]
  · rw [cut_eq_self hs, enorm_pow_eq_ofReal, pow_two, abs_mul_abs_self]

theorem ito_inc4 (hB : IsStdBrownian P B) {j : Fin d} {H J : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H J)
    (hH : LmF (brownianFiltration hB) P T 4 H) {u r : ℝ≥0} (hur : u ≤ r) (hr : r ≤ T) :
    ∫⁻ ω, ‖J r ω - J u ω‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (momC 2) ^ 2 * ENNReal.ofReal (r - u) *
      ∫⁻ ω, ∫⁻ s in Set.Ioc (u : ℝ) r, ‖H s.toNNReal ω‖ₑ ^ 4 ∂volume ∂P := by
  obtain ⟨J', hJ', hJJ'⟩ := inc_ito hB hJ hur hr
  have hG : LmF (brownianFiltration hB) P T (2 * 2) (cut u H) := cut_lmf hH u
  have hm := ito_moment hB hJ' 2 (by norm_num) hG hr
  have hmem := ito_moment_memLp hB hJ' 2 (by norm_num) hG hr
  simp only [show (2 * 2 : ℕ) = 4 from rfl, Nat.cast_ofNat] at hm hmem
  have e1 : ∫⁻ ω, ‖J r ω - J u ω‖ₑ ^ 4 ∂P = ∫⁻ ω, ‖J' r ω‖ₑ ^ 4 ∂P :=
    lintegral_congr_ae (by filter_upwards [hJJ'] with ω hω; rw [hω])
  rw [e1]
  set G := ∫ s in Set.Icc (0:ℝ) r, (∫ ω, |cut u H s.toNNReal ω| ^ 4 ∂P) ^ (1 / 2 : ℝ) with hGdef
  set A := ∫ ω, |J' r ω| ^ 4 ∂P with hAdef
  have hA0 : 0 ≤ A := integral_nonneg (fun _ => by positivity)
  have hAle : A ≤ (momC 2 * G) ^ 2 := by
    have : A = (A ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA0]; norm_num
    rw [this]; exact pow_le_pow_left₀ (by positivity) hm 2
  have e2 : ∫⁻ ω, ‖J' r ω‖ₑ ^ 4 ∂P = ENNReal.ofReal A := by
    rw [hAdef, ofReal_integral_eq_lintegral_ofReal]
    · exact lintegral_congr (fun ω => enorm_pow_eq_ofReal _ _)
    · simpa [Real.norm_eq_abs] using hmem.integrable_norm_pow (by norm_num)
    · exact ae_of_all _ (fun _ => by positivity)
  have hF : Measurable (fun q : ℝ × Ω => ‖H q.1.toNNReal q.2‖ₑ ^ 4) :=
    (prog_sm hH.1).enorm.pow_const _
  have hψ : Measurable (fun s : ℝ => (∫⁻ ω, ‖H s.toNNReal ω‖ₑ ^ 4 ∂P) ^ (1 / 2 : ℝ)) :=
    hF.lintegral_prod_right'.pow_const _
  have hstep : ENNReal.ofReal G ≤
      ∫⁻ s in Set.Ioc (u:ℝ) r, (∫⁻ ω, ‖H s.toNNReal ω‖ₑ ^ 4 ∂P) ^ (1 / 2 : ℝ) := by
    refine (ofReal_integral_le _ (fun s => by positivity)).trans ?_
    refine cut_lint _ _ (fun s hs => ?_) (fun s hs => ?_)
    · simp [cut_eq_zero hs]
    · simp only [cut_eq_self hs]
      rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg (fun _ => by positivity))
        (by norm_num)]
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      refine (ofReal_integral_le _ (fun _ => by positivity)).trans (le_of_eq ?_)
      exact lintegral_congr (fun ω => (enorm_pow_eq_ofReal _ _).symm)
  have hCS := lintegral_sq_le (μ := volume.restrict (Set.Ioc (u:ℝ) r)) _ hψ.aemeasurable
  rw [Measure.restrict_apply_univ, Real.volume_Ioc] at hCS
  simp only [rpow_half_sq] at hCS
  rw [lintegral_lintegral_swap (by exact hF.aemeasurable)] at hCS
  rw [e2]
  calc ENNReal.ofReal A ≤ ENNReal.ofReal ((momC 2 * G) ^ 2) := ENNReal.ofReal_le_ofReal hAle
    _ = ENNReal.ofReal (momC 2) ^ 2 * ENNReal.ofReal G ^ 2 := by
        rw [ENNReal.ofReal_pow (by unfold momC; positivity), ENNReal.ofReal_mul
          (by unfold momC; positivity), mul_pow]
    _ ≤ ENNReal.ofReal (momC 2) ^ 2 * (∫⁻ s in Set.Ioc (u:ℝ) r,
          (∫⁻ ω, ‖H s.toNNReal ω‖ₑ ^ 4 ∂P) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ ≤ _ := by rw [mul_assoc]; gcongr

end Est

section Est2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0}

theorem md_sum_sq' {m : ℕ → MeasurableSpace Ω} (hm : ∀ i, m i ≤ mΩ) (hmono : Monotone m)
    (D : ℕ → Ω → ℝ) (N : ℕ) (hD2 : ∀ i < N, MemLp (D i) 2 P)
    (hDm : ∀ i < N, StronglyMeasurable[m (i + 1)] (D i))
    (hD0 : ∀ i < N, P[D i | m i] =ᵐ[P] 0) :
    ∫ ω, (∑ i ∈ Finset.range N, D i ω) ^ 2 ∂P = ∑ i ∈ Finset.range N, ∫ ω, D i ω ^ 2 ∂P := by
  induction N with
  | zero => simp
  | succ N ih =>
    have ih' := ih (fun i hi => hD2 i (by omega)) (fun i hi => hDm i (by omega))
      (fun i hi => hD0 i (by omega))
    have hDN := hD2 N (by omega)
    have hS2 : MemLp (fun ω => ∑ i ∈ Finset.range N, D i ω) 2 P :=
      memLp_finsetSum _ (fun i hi => hD2 i (by have := Finset.mem_range.1 hi; omega))
    have hSm : StronglyMeasurable[m N] (fun ω => ∑ i ∈ Finset.range N, D i ω) := by
      refine Finset.stronglyMeasurable_fun_sum _ (fun i hi => ?_)
      exact (hDm i (by have := Finset.mem_range.1 hi; omega)).mono
        (hmono (Finset.mem_range.1 hi))
    have hcross : ∫ ω, (∑ i ∈ Finset.range N, D i ω) * D N ω ∂P = 0 := by
      have := ce_mul_eq (hm N) hSm (hS2.integrable_mul hDN)
        (hDN.integrable one_le_two) (W := fun _ => 0) (by simp) (integrable_const _)
        (by filter_upwards [hD0 N (by omega)] with ω hω; simp [hω, condExp_const (hm N)])
      simpa using this
    simp_rw [Finset.sum_range_succ]
    have e : (fun ω => (∑ i ∈ Finset.range N, D i ω + D N ω) ^ 2) =
        fun ω => ((∑ i ∈ Finset.range N, D i ω) ^ 2
          + 2 * ((∑ i ∈ Finset.range N, D i ω) * D N ω)) + D N ω ^ 2 := by
      funext ω; ring
    rw [e, integral_add, integral_add, integral_const_mul, hcross, ih']
    · ring
    · exact hS2.integrable_sq
    · exact (hS2.integrable_mul hDN).const_mul _
    · exact hS2.integrable_sq.add ((hS2.integrable_mul hDN).const_mul _)
    · exact hDN.integrable_sq

theorem sq_lint_eq {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P = ENNReal.ofReal (∫ ω, f ω ^ 2 ∂P) := by
  rw [ofReal_integral_eq_lintegral_ofReal (f := fun ω => f ω ^ 2) hf.integrable_sq
    (ae_of_all _ fun _ => sq_nonneg _)]
  exact lintegral_congr (fun ω => by rw [enorm_pow_eq_ofReal, sq_abs])

theorem md_err {m : ℕ → MeasurableSpace Ω} (hm : ∀ i, m i ≤ mΩ) (hmono : Monotone m)
    (D : ℕ → Ω → ℝ) (N : ℕ) (hD2 : ∀ i < N, MemLp (D i) 2 P)
    (hDm : ∀ i < N, StronglyMeasurable[m (i + 1)] (D i))
    (hD0 : ∀ i < N, P[D i | m i] =ᵐ[P] 0) :
    (∫⁻ ω, ‖∑ i ∈ Finset.range N, D i ω‖ₑ ∂P) ^ 2 ≤
      ∑ i ∈ Finset.range N, ∫⁻ ω, ‖D i ω‖ₑ ^ 2 ∂P := by
  have hS2 : MemLp (fun ω => ∑ i ∈ Finset.range N, D i ω) 2 P :=
    memLp_finsetSum _ (fun i hi => hD2 i (Finset.mem_range.1 hi))
  have h1 := lintegral_sq_le (μ := P) (fun ω => ‖∑ i ∈ Finset.range N, D i ω‖ₑ)
    hS2.aestronglyMeasurable.enorm
  rw [measure_univ, one_mul] at h1
  refine h1.trans (le_of_eq ?_)
  rw [sq_lint_eq hS2, md_sum_sq' hm hmono D N hD2 hDm hD0,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg fun _ => sq_nonneg _)]
  exact Finset.sum_congr rfl (fun i hi => (sq_lint_eq (hD2 i (Finset.mem_range.1 hi))).symm)

theorem sm_inc4 (hB : IsStdBrownian P B) {X : ℝ≥0 → Ω → ℝ} {X0 : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ}
    {γ : Fin d → ℝ≥0 → Ω → ℝ} {J : Fin d → ℝ≥0 → Ω → ℝ}
    (ha : L2F (brownianFiltration hB) P T a) (ha4 : LmF (brownianFiltration hB) P T 4 a)
    (hγ4 : ∀ j, LmF (brownianFiltration hB) P T 4 (γ j))
    (hJ : ∀ j, IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) (γ j) (J j))
    (heq : ∀ t ≤ T, ∀ᵐ ω ∂P,
      X t ω = X0 ω + (∫ s in Set.Icc (0 : ℝ) t, a s.toNNReal ω) + ∑ j, J j t ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u r : ℝ≥0, u ≤ r → r ≤ T →
      ∫⁻ ω, ‖X r ω - X u ω‖ₑ ^ 4 ∂P ≤ C * ENNReal.ofReal (r - u) := by
  set Qa := ∫⁻ ω, ∫⁻ s in Set.Icc (0:ℝ) T, ‖a s.toNNReal ω‖ₑ ^ 4 ∂volume ∂P with hQa
  set Qγ := fun j => ∫⁻ ω, ∫⁻ s in Set.Icc (0:ℝ) T, ‖γ j s.toNNReal ω‖ₑ ^ 4 ∂volume ∂P
    with hQγ
  refine ⟨2 ^ 4 * (ENNReal.ofReal T ^ 2 * Qa + 2 ^ (4 * d) *
    ∑ j, ENNReal.ofReal (momC 2) ^ 2 * Qγ j), ?_, ?_⟩
  · have h1 : Qa ≠ ⊤ := ha4.2.ne
    have h2 : ∀ j, Qγ j ≠ ⊤ := fun j => (hγ4 j).2.ne
    refine ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top (by simp) h1, ENNReal.mul_ne_top (by simp) ?_⟩)
    exact ENNReal.sum_ne_top.2 (fun j _ => ENNReal.mul_ne_top (by simp) (h2 j))
  intro u r hur hr
  set V := ENNReal.ofReal ((r:ℝ) - u) with hV
  have hVT : V ≤ ENNReal.ofReal T := ENNReal.ofReal_le_ofReal (by
    have h1 : (r:ℝ) ≤ T := hr
    have h2 : (0:ℝ) ≤ u := u.2
    linarith)
  have hsub : Set.Ioc (u:ℝ) r ⊆ Set.Icc 0 T := fun s hs =>
    ⟨le_trans u.2 hs.1.le, hs.2.trans (by exact_mod_cast hr)⟩
  have hJm : ∀ j, Measurable (fun ω => ‖J j r ω - J j u ω‖ₑ ^ 4) := fun j =>
    ((((hJ j).2.1 r).mono ((brownianFiltration hB).le r)).sub
      (((hJ j).2.1 u).mono ((brownianFiltration hB).le u))).enorm.pow_const _
  have hJsum : Measurable (fun ω => 2 ^ (4 * d) * ∑ j, ‖J j r ω - J j u ω‖ₑ ^ 4) :=
    (Finset.measurable_sum _ (fun j _ => hJm j)).const_mul _
  calc ∫⁻ ω, ‖X r ω - X u ω‖ₑ ^ 4 ∂P
      ≤ ∫⁻ ω, 2 ^ 4 * (‖∫ s in Set.Ioc (u:ℝ) r, a s.toNNReal ω‖ₑ ^ 4 +
          2 ^ (4 * d) * ∑ j, ‖J j r ω - J j u ω‖ₑ ^ 4) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [sm_incr ha heq hur hr] with ω hω
        rw [hω]; exact enorm_add_sum_pow4 _ _
    _ = 2 ^ 4 * ((∫⁻ ω, ‖∫ s in Set.Ioc (u:ℝ) r, a s.toNNReal ω‖ₑ ^ 4 ∂P) +
          2 ^ (4 * d) * ∑ j, ∫⁻ ω, ‖J j r ω - J j u ω‖ₑ ^ 4 ∂P) := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_add_right _ hJsum,
          lintegral_const_mul' _ _ (by simp),
          lintegral_finsetSum' _ (fun j _ => (hJm j).aemeasurable)]
    _ ≤ 2 ^ 4 * (V ^ 3 * Qa + 2 ^ (4 * d) * ∑ j, ENNReal.ofReal (momC 2) ^ 2 * V * Qγ j) := by
        gcongr with j
        · calc ∫⁻ ω, ‖∫ s in Set.Ioc (u:ℝ) r, a s.toNNReal ω‖ₑ ^ 4 ∂P
              ≤ ∫⁻ ω, V ^ 3 * ∫⁻ s in Set.Ioc (u:ℝ) r, ‖a s.toNNReal ω‖ₑ ^ 4 ∂volume ∂P := by
                refine lintegral_mono (fun ω => ?_)
                have := pow4_integral_le (μ := volume) (S := Set.Ioc (u:ℝ) r)
                  (fun s => a s.toNNReal ω) (prog_section ha.1 ω).aestronglyMeasurable
                rwa [Real.volume_Ioc] at this
            _ ≤ V ^ 3 * Qa := by
                rw [lintegral_const_mul' _ _ (by simp [V])]
                gcongr
                exact lintegral_mono (fun ω => lintegral_mono_set hsub)
        · refine (ito_inc4 hB (hJ j) (hγ4 j) hur hr).trans ?_
          gcongr
          exact lintegral_mono (fun ω => lintegral_mono_set hsub)
    _ ≤ _ := by
        have hV3 : V ^ 3 ≤ ENNReal.ofReal T ^ 2 * V := by
          rw [pow_succ]; gcongr
        have hs : ∑ j, ENNReal.ofReal (momC 2) ^ 2 * V * Qγ j =
            (∑ j, ENNReal.ofReal (momC 2) ^ 2 * Qγ j) * V := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun j _ => by ring)
        calc 2 ^ 4 * (V ^ 3 * Qa + 2 ^ (4 * d) * ∑ j, ENNReal.ofReal (momC 2) ^ 2 * V * Qγ j)
            ≤ 2 ^ 4 * (ENNReal.ofReal T ^ 2 * V * Qa + 2 ^ (4 * d) *
                ∑ j, ENNReal.ofReal (momC 2) ^ 2 * V * Qγ j) := by gcongr
          _ = _ := by rw [hs]; ring

end Est2

section Grid

noncomputable def tp (t : ℝ≥0) (n i : ℕ) : ℝ≥0 := t * i / n

theorem tp_coe (t : ℝ≥0) (n i : ℕ) : ((tp t n i : ℝ≥0) : ℝ) = t * i / n := by
  simp [tp]

theorem tp_zero (t : ℝ≥0) (n : ℕ) : tp t n 0 = 0 := by simp [tp]

theorem tp_self (t : ℝ≥0) {n : ℕ} (hn : n ≠ 0) : tp t n n = t := by
  unfold tp; rw [mul_div_assoc, div_self (by exact_mod_cast hn), mul_one]

theorem tp_mono (t : ℝ≥0) (n : ℕ) : Monotone (tp t n) := by
  intro i k hik; unfold tp; gcongr

theorem tp_le (t : ℝ≥0) {n i : ℕ} (hn : n ≠ 0) (hi : i ≤ n) : tp t n i ≤ t := by
  calc tp t n i ≤ tp t n n := tp_mono t n hi
    _ = t := tp_self t hn

theorem tp_sub (t : ℝ≥0) {n : ℕ} (hn : n ≠ 0) (i : ℕ) :
    ((tp t n (i+1) : ℝ) - tp t n i) = t / n := by
  rw [tp_coe, tp_coe, ← sub_div]; congr 1; push_cast; ring

theorem Ioc_disj {a b c : ℝ} : Disjoint (Set.Ioc a b) (Set.Ioc b c) :=
  Set.disjoint_left.2 fun _ hx hx' => absurd hx.2 (not_le.2 hx'.1)

theorem lsum_Ioc (f : ℝ → ℝ≥0∞) (s : ℕ → ℝ) (hs : Monotone s) (k : ℕ) :
    ∑ i ∈ Finset.range k, ∫⁻ r in Set.Ioc (s i) (s (i+1)), f r =
      ∫⁻ r in Set.Ioc (s 0) (s k), f r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, ← lintegral_union measurableSet_Ioc Ioc_disj,
      Set.Ioc_union_Ioc_eq_Ioc (hs (Nat.zero_le k)) (hs (Nat.le_succ k))]

theorem grid_vol (t : ℝ≥0) {n : ℕ} (hn : n ≠ 0) :
    ∑ i ∈ Finset.range n, volume (Set.Ioc (tp t n i : ℝ) (tp t n (i+1))) =
      ENNReal.ofReal t := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp_rw [Real.volume_Ioc, tp_sub t hn]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ≥0}

theorem grid_Q (F : ℝ → Ω → ℝ≥0∞) (hF : Measurable (fun q : ℝ × Ω => F q.1 q.2))
    {t : ℝ≥0} (ht : t ≤ T) {n : ℕ} (hn : n ≠ 0) :
    ∑ i ∈ Finset.range n, ∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)), F s ω ∂volume ∂P
      ≤ ∫⁻ ω, ∫⁻ s in Set.Icc (0:ℝ) T, F s ω ∂volume ∂P := by
  have hm : ∀ i ∈ Finset.range n, AEMeasurable
      (fun ω => ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)), F s ω) P :=
    fun i _ => (hF.lintegral_prod_left').aemeasurable
  rw [← lintegral_finsetSum' _ hm]
  refine lintegral_mono (fun ω => ?_)
  have := lsum_Ioc (fun r => F r ω) (fun i => (tp t n i : ℝ))
    (fun i k h => by exact_mod_cast tp_mono t n h) n
  rw [this]
  refine lintegral_mono_set ?_
  simp only [tp_zero, tp_self t hn, NNReal.coe_zero]
  intro s hs; exact ⟨hs.1.le, hs.2.trans (by exact_mod_cast ht)⟩

theorem meas_diff {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} (hX : IsStronglyProgressive 𝓕 X)
    (u : ℝ≥0) : Measurable (fun q : ℝ × Ω => ‖X u q.2 - X q.1.toNNReal q.2‖ₑ) :=
  ((((hX.stronglyAdapted u).mono (𝓕.le u)).comp_measurable measurable_snd).sub
    (prog_sm hX)).enorm

theorem lint2_split3 {I : Set ℝ} (f g : ℝ → Ω → ℝ≥0∞)
    (hf : Measurable (fun q : ℝ × Ω => f q.1 q.2))
    (hg : Measurable (fun q : ℝ × Ω => g q.1 q.2)) (α β γ : ℝ≥0∞) (hα : α ≠ ⊤) (hγ : γ ≠ ⊤) :
    ∫⁻ ω, ∫⁻ s in I, (α * f s ω + β + γ * g s ω) ∂volume ∂P =
      α * (∫⁻ ω, ∫⁻ s in I, f s ω ∂volume ∂P) + β * volume I +
        γ * ∫⁻ ω, ∫⁻ s in I, g s ω ∂volume ∂P := by
  have inner : ∀ ω, ∫⁻ s in I, (α * f s ω + β + γ * g s ω) =
      α * (∫⁻ s in I, f s ω) + β * volume I + γ * ∫⁻ s in I, g s ω := by
    intro ω
    have hg1 : Measurable (fun s => γ * g s ω) :=
      (hg.comp measurable_prodMk_right).const_mul γ
    rw [lintegral_add_right _ hg1, lintegral_add_right _ measurable_const,
      lintegral_const_mul' _ _ hα, lintegral_const_mul' _ _ hγ, lintegral_const,
      Measure.restrict_apply_univ]
  simp_rw [inner]
  have hG : Measurable (fun ω => γ * ∫⁻ s in I, g s ω) :=
    (hg.lintegral_prod_left').const_mul γ
  rw [lintegral_add_right _ hG, lintegral_add_right _ measurable_const,
    lintegral_const_mul' _ _ hα, lintegral_const_mul' _ _ hγ, lintegral_const, measure_univ,
    mul_one]

theorem grid_X4 {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} (hX : IsStronglyProgressive 𝓕 X)
    {C : ℝ≥0∞} (hinc : ∀ u r : ℝ≥0, u ≤ r → r ≤ T →
      ∫⁻ ω, ‖X r ω - X u ω‖ₑ ^ 4 ∂P ≤ C * ENNReal.ofReal (r - u))
    {t : ℝ≥0} (ht : t ≤ T) {n : ℕ} (hn : n ≠ 0) :
    ∑ i ∈ Finset.range n, ∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
      ‖X (tp t n i) ω - X s.toNNReal ω‖ₑ ^ 4 ∂volume ∂P ≤
        C * ENNReal.ofReal (t / n) * ENNReal.ofReal t := by
  calc _ ≤ ∑ i ∈ Finset.range n, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
        C * ENNReal.ofReal (t / n) := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        rw [lintegral_lintegral_swap (by
          exact (((meas_diff hX (tp t n i)).pow_const 4).comp measurable_swap).aemeasurable)]
        refine setLIntegral_mono' measurableSet_Ioc (fun s hs => ?_)
        have hi' : i + 1 ≤ n := Finset.mem_range.1 hi
        have hs0 : 0 ≤ s := le_trans (tp t n i).2 hs.1.le
        have hsT : s.toNNReal ≤ T := by
          rw [Real.toNNReal_le_iff_le_coe]
          exact hs.2.trans (by exact_mod_cast (tp_le t hn hi').trans ht)
        have hus : tp t n i ≤ s.toNNReal := by
          rw [Real.le_toNNReal_iff_coe_le hs0]; exact hs.1.le
        calc ∫⁻ ω, ‖X (tp t n i) ω - X s.toNNReal ω‖ₑ ^ 4 ∂P
            = ∫⁻ ω, ‖X s.toNNReal ω - X (tp t n i) ω‖ₑ ^ 4 ∂P := by simp_rw [enorm_sub_rev]
          _ ≤ C * ENNReal.ofReal (s.toNNReal - tp t n i) := hinc _ _ hus hsT
          _ ≤ C * ENNReal.ofReal (t / n) := by
              gcongr
              rw [Real.coe_toNNReal _ hs0, ← tp_sub t hn i]
              linarith [hs.2]
    _ = C * ENNReal.ofReal (t / n) * ENNReal.ofReal t := by
        simp_rw [setLIntegral_const]
        rw [← Finset.mul_sum, grid_vol t hn]

theorem tend_e4 (t : ℝ≥0) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (Real.sqrt (Real.sqrt ((t:ℝ) / n)))) atTop (𝓝 0) := by
  have h := ((Real.continuous_sqrt.comp Real.continuous_sqrt).tendsto 0).comp
    (tendsto_const_div_atTop_nhds_zero_nat (t:ℝ))
  have h2 := ENNReal.tendsto_ofReal h
  simpa [Function.comp_def] using h2

theorem e4_props (t : ℝ≥0) (ht0 : 0 < t) {n : ℕ} (hn : n ≠ 0) :
    ENNReal.ofReal (Real.sqrt (Real.sqrt ((t:ℝ) / n))) ≠ 0 ∧
    ENNReal.ofReal (Real.sqrt (Real.sqrt ((t:ℝ) / n))) ≠ ⊤ ∧
    ENNReal.ofReal (Real.sqrt (Real.sqrt ((t:ℝ) / n))) ^ 4 = ENNReal.ofReal (t / n) := by
  have hpos : 0 < (t:ℝ) / n :=
    div_pos (by exact_mod_cast ht0) (by exact_mod_cast Nat.pos_of_ne_zero hn)
  refine ⟨?_, ENNReal.ofReal_ne_top, ?_⟩
  · rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact Real.sqrt_pos.2 (Real.sqrt_pos.2 hpos)
  · rw [← ENNReal.ofReal_pow (by positivity)]
    congr 1
    rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity),
      Real.sq_sqrt hpos.le]

theorem mul_le_split3 (x y e : ℝ≥0∞) (he0 : e ≠ 0) (het : e ≠ ⊤) :
    x * y ≤ (e ^ 3)⁻¹ * x ^ 4 + e + e * y ^ 2 := by
  have h1 := mul_le_split x y e he0 het
  have h2 := mul_le_split (x ^ 2) 1 (e ^ 2) (pow_ne_zero 2 he0) (ENNReal.pow_ne_top het)
  simp only [mul_one, one_pow] at h2
  have h3 : e⁻¹ * (e ^ 2)⁻¹ = (e ^ 3)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl he0) (Or.inl het)]; ring_nf
  have h4 : e⁻¹ * e ^ 2 = e := by
    rw [pow_two, ← mul_assoc, ENNReal.inv_mul_cancel he0 het, one_mul]
  have h5 : (x ^ 2) ^ 2 = x ^ 4 := by ring
  calc x * y ≤ e⁻¹ * x ^ 2 + e * y ^ 2 := h1
    _ ≤ e⁻¹ * ((e ^ 2)⁻¹ * (x ^ 2) ^ 2 + e ^ 2) + e * y ^ 2 := by gcongr
    _ = (e ^ 3)⁻¹ * x ^ 4 + e + e * y ^ 2 := by
        rw [mul_add, ← mul_assoc, h3, h4, h5]

theorem riemann_drift {𝓕 : Filtration ℝ≥0 mΩ} {X b : ℝ≥0 → Ω → ℝ}
    (hX : IsStronglyProgressive 𝓕 X) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hinc : ∀ u r : ℝ≥0, u ≤ r → r ≤ T →
      ∫⁻ ω, ‖X r ω - X u ω‖ₑ ^ 4 ∂P ≤ C * ENNReal.ofReal (r - u))
    (hb : L2F 𝓕 P T b) {t : ℝ≥0} (ht : t ≤ T) (ht0 : 0 < t) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n,
      ∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
        ‖X (tp t n i) ω - X s.toNNReal ω‖ₑ * ‖b s.toNNReal ω‖ₑ ∂volume ∂P) atTop (𝓝 0) := by
  set Kb := ∫⁻ ω, ∫⁻ s in Set.Icc (0:ℝ) T, ‖b s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P with hKb
  have hKb' : Kb ≠ ⊤ := hb.2.ne
  have hbm : Measurable (fun q : ℝ × Ω => ‖b q.1.toNNReal q.2‖ₑ ^ 2) :=
    (prog_sm hb.1).enorm.pow_const _
  set e : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (Real.sqrt (Real.sqrt ((t:ℝ) / n))) with he_def
  have he : Tendsto e atTop (𝓝 0) := tend_e4 t
  have hM : C * ENNReal.ofReal t + ENNReal.ofReal t + Kb ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top,
      ENNReal.ofReal_ne_top⟩, hKb'⟩
  have hlim : Tendsto (fun n => e n * (C * ENNReal.ofReal t + ENNReal.ofReal t + Kb)) atTop
      (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const he (Or.inr hM)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := by omega
  obtain ⟨he0, het, he4⟩ := e4_props t ht0 hn0
  have hinv : (e n ^ 3)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (pow_ne_zero 3 he0)
  calc _ ≤ ∑ i ∈ Finset.range n, ∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
        ((e n ^ 3)⁻¹ * ‖X (tp t n i) ω - X s.toNNReal ω‖ₑ ^ 4 + e n +
          e n * ‖b s.toNNReal ω‖ₑ ^ 2) ∂volume ∂P := by
        refine Finset.sum_le_sum (fun i _ => lintegral_mono (fun ω => lintegral_mono
          (fun s => ?_)))
        exact mul_le_split3 _ _ _ he0 het
    _ = ∑ i ∈ Finset.range n, ((e n ^ 3)⁻¹ * (∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ)
          (tp t n (i+1)), ‖X (tp t n i) ω - X s.toNNReal ω‖ₑ ^ 4 ∂volume ∂P)
          + e n * volume (Set.Ioc (tp t n i : ℝ) (tp t n (i+1)))
          + e n * ∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
              ‖b s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact lint2_split3 (fun s ω => ‖X (tp t n i) ω - X s.toNNReal ω‖ₑ ^ 4)
          (fun s ω => ‖b s.toNNReal ω‖ₑ ^ 2) ((meas_diff hX _).pow_const 4) hbm _ _ _ hinv het
    _ = (e n ^ 3)⁻¹ * (∑ i ∈ Finset.range n, ∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ)
          (tp t n (i+1)), ‖X (tp t n i) ω - X s.toNNReal ω‖ₑ ^ 4 ∂volume ∂P)
          + e n * (∑ i ∈ Finset.range n, volume (Set.Ioc (tp t n i : ℝ) (tp t n (i+1))))
          + e n * ∑ i ∈ Finset.range n, ∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
              ‖b s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum]
    _ ≤ (e n ^ 3)⁻¹ * (C * ENNReal.ofReal (t / n) * ENNReal.ofReal t) +
          e n * ENNReal.ofReal t + e n * Kb := by
        rw [grid_vol t hn0]
        gcongr
        · exact grid_X4 hX hinc ht hn0
        · exact grid_Q _ hbm ht hn0
    _ = e n * (C * ENNReal.ofReal t + ENNReal.ofReal t + Kb) := by
        rw [← he4]
        have : (e n ^ 3)⁻¹ * (C * e n ^ 4 * ENNReal.ofReal t) = e n * (C * ENNReal.ofReal t) := by
          calc (e n ^ 3)⁻¹ * (C * e n ^ 4 * ENNReal.ofReal t)
              = ((e n ^ 3)⁻¹ * e n ^ 3) * (e n * (C * ENNReal.ofReal t)) := by ring
            _ = _ := by
                rw [ENNReal.inv_mul_cancel (pow_ne_zero 3 he0) (ENNReal.pow_ne_top het), one_mul]
        rw [this]; ring

end Grid

section Est3

theorem sq_lint_eq' {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ x, f x ^ 2 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal (f := fun x => f x ^ 2) hf.integrable_sq
    (ae_of_all _ fun _ => sq_nonneg _)]
  exact lintegral_congr (fun x => by rw [enorm_pow_eq_ofReal, sq_abs])

theorem integral_sq_sub {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, (f x - g x) ^ 2 ∂μ =
      ∫ x, f x * f x ∂μ - 2 * ∫ x, f x * g x ∂μ + ∫ x, g x * g x ∂μ := by
  have e : (fun x => (f x - g x) ^ 2) = fun x => (f x * f x - 2 * (f x * g x)) + g x * g x := by
    funext x; ring
  rw [e, integral_add, integral_sub, integral_const_mul]
  · exact hf.integrable_mul hf
  · exact (hf.integrable_mul hg).const_mul _
  · exact (hf.integrable_mul hf).sub ((hf.integrable_mul hg).const_mul _)
  · exact hg.integrable_mul hg

theorem memLp2_of_lint {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ < ⊤) : MemLp f 2 μ := by
  refine ⟨hf, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
  simpa using h

theorem tendsto_of_sq {f : ℕ → ℝ≥0∞} (h : Tendsto (fun n => f n ^ 2) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  have h2 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp h
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
  refine h2.congr (fun n => ?_)
  simp only [Function.comp_apply]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

theorem int_sq_bound (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g) (u r : ℝ) :
    ‖∫ s in Set.Ioc u r, f s * g s‖ₑ ^ 2 ≤ ENNReal.ofReal (r - u) *
      ((∫⁻ s in Set.Ioc u r, ‖f s‖ₑ ^ 4) + ∫⁻ s in Set.Ioc u r, ‖g s‖ₑ ^ 4) := by
  have h1 := enorm_integral_le_lintegral_enorm (μ := volume.restrict (Set.Ioc u r))
    (fun s => f s * g s)
  have h2 := lintegral_sq_le (μ := volume.restrict (Set.Ioc u r)) (fun s => ‖f s * g s‖ₑ)
    (hf.mul hg).enorm.aemeasurable
  rw [Measure.restrict_apply_univ, Real.volume_Ioc] at h2
  have h3 : ∀ s, ‖f s * g s‖ₑ ^ 2 ≤ ‖f s‖ₑ ^ 4 + ‖g s‖ₑ ^ 4 := by
    intro s
    have := mul_le_split (‖f s‖ₑ ^ 2) (‖g s‖ₑ ^ 2) 1 one_ne_zero ENNReal.one_ne_top
    rw [enorm_mul, mul_pow]
    simpa [← pow_mul] using this
  calc ‖∫ s in Set.Ioc u r, f s * g s‖ₑ ^ 2
      ≤ (∫⁻ s in Set.Ioc u r, ‖f s * g s‖ₑ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    _ ≤ ENNReal.ofReal (r - u) * ∫⁻ s in Set.Ioc u r, ‖f s * g s‖ₑ ^ 2 := h2
    _ ≤ ENNReal.ofReal (r - u) * ∫⁻ s in Set.Ioc u r, (‖f s‖ₑ ^ 4 + ‖g s‖ₑ ^ 4) := by
        gcongr ENNReal.ofReal (r - u) * ?_
        exact lintegral_mono h3
    _ = _ := by rw [lintegral_add_left (hf.enorm.pow_const 4)]

theorem drift_sq_bound (f : ℝ → ℝ) (hf : Measurable f) (u r : ℝ) :
    ‖∫ s in Set.Ioc u r, f s‖ₑ ^ 2 ≤ ENNReal.ofReal (r - u) * ∫⁻ s in Set.Ioc u r, ‖f s‖ₑ ^ 2 := by
  have h1 := enorm_integral_le_lintegral_enorm (μ := volume.restrict (Set.Ioc u r)) f
  have h2 := lintegral_sq_le (μ := volume.restrict (Set.Ioc u r)) (fun s => ‖f s‖ₑ)
    hf.enorm.aemeasurable
  rw [Measure.restrict_apply_univ, Real.volume_Ioc] at h2
  exact (pow_le_pow_left₀ (by positivity) h1 2).trans h2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0}

noncomputable abbrev μI (P : Measure Ω) (u r : ℝ) : Measure (ℝ × Ω) :=
  (volume.restrict (Set.Ioc u r)).prod P

theorem prod_restrict_le {S S' : Set ℝ} (h : S ⊆ S') :
    (volume.restrict S).prod P ≤ (volume.restrict S').prod P := by
  have e : ∀ S : Set ℝ, (volume.restrict S).prod P =
      (volume.prod P).restrict (S ×ˢ Set.univ) := by
    intro S; rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [e, e]; exact Measure.restrict_mono (Set.prod_mono h subset_rfl) le_rfl

theorem memLp_snd {S : Set ℝ} (hS : volume S ≠ ⊤) {f : Ω → ℝ} {p : ℝ≥0∞} (hf : MemLp f p P) :
    MemLp (fun q : ℝ × Ω => f q.2) p ((volume.restrict S).prod P) := by
  have hmap : ((volume.restrict S).prod P).map Prod.snd = (volume.restrict S) Set.univ • P :=
    Measure.map_snd_prod
  have h1 : MemLp f p (((volume.restrict S).prod P).map Prod.snd) := by
    rw [hmap]; exact hf.smul_measure (by rwa [Measure.restrict_apply_univ])
  exact (memLp_map_measure_iff h1.1 measurable_snd.aemeasurable).1 h1

theorem lmf_memLp_I {𝓕 : Filtration ℝ≥0 mΩ} {φ : ℝ≥0 → Ω → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (h : LmF 𝓕 P T m φ) {u r : ℝ} (hu : 0 ≤ u) (hr : r ≤ T) :
    MemLp (fun q : ℝ × Ω => φ q.1.toNNReal q.2) m (μI P u r) := by
  have hsub : Set.Ioc u r ⊆ Set.Icc 0 (T:ℝ) := fun s hs => ⟨hu.trans hs.1.le, hs.2.trans hr⟩
  exact (lmf_memLp hm h).mono_measure (prod_restrict_le hsub)

theorem cov_ab (hB : IsStdBrownian P B) {j : Fin d} {H1 H2 J1 J2 : ℝ≥0 → Ω → ℝ}
    {ξ1 ξ2 : Ω → ℝ}
    (hJ1 : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H1 J1)
    (hJ2 : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H2 J2)
    {u r : ℝ≥0} (hur : u ≤ r) (hr : r ≤ T)
    (hξ1 : StronglyMeasurable[brownianFiltration hB u] ξ1)
    (hξ2 : StronglyMeasurable[brownianFiltration hB u] ξ2)
    (hξJ1 : MemLp (fun ω => ξ1 ω * (J1 r ω - J1 u ω)) 2 P)
    (hξJ2 : MemLp (fun ω => ξ2 ω * (J2 r ω - J2 u ω)) 2 P)
    (hξH1 : MemLp (fun q : ℝ × Ω => ξ1 q.2 * H1 q.1.toNNReal q.2) 2 (μI P u r))
    (hξH2 : MemLp (fun q : ℝ × Ω => ξ2 q.2 * H2 q.1.toNNReal q.2) 2 (μI P u r))
    (hH1 : MemLp (fun q : ℝ × Ω => H1 q.1.toNNReal q.2) 2 (μI P u r))
    (hH2 : MemLp (fun q : ℝ × Ω => H2 q.1.toNNReal q.2) 2 (μI P u r)) :
    ∫ ω, (ξ1 ω * (J1 r ω - J1 u ω)) * (ξ2 ω * (J2 r ω - J2 u ω)) ∂P =
      ∫ q, (ξ1 q.2 * H1 q.1.toNNReal q.2) * (ξ2 q.2 * H2 q.1.toNNReal q.2) ∂(μI P u r) := by
  have hm := (brownianFiltration hB).le u
  have hcov := ito_condExp_cov hB hJ1 hJ2 hur hr
  simp only [if_true] at hcov
  have hJ1m : MemLp (fun ω => J1 r ω - J1 u ω) 2 P :=
    (ito_memLp hB hJ1 hr).sub (ito_memLp hB hJ1 (hur.trans hr))
  have hJ2m : MemLp (fun ω => J2 r ω - J2 u ω) 2 P :=
    (ito_memLp hB hJ2 hr).sub (ito_memLp hB hJ2 (hur.trans hr))
  have hFint : Integrable (fun q : ℝ × Ω =>
      (ξ1 q.2 * H1 q.1.toNNReal q.2) * (ξ2 q.2 * H2 q.1.toNNReal q.2)) (μI P u r) :=
    hξH1.integrable_mul hξH2
  have hHint : Integrable (fun q : ℝ × Ω => H1 q.1.toNNReal q.2 * H2 q.1.toNNReal q.2)
      (μI P u r) := hH1.integrable_mul hH2
  have hW : Integrable (fun ω => ∫ s in Set.Ioc (u:ℝ) r, H1 s.toNNReal ω * H2 s.toNNReal ω) P :=
    hHint.integral_prod_right
  have hXW0 : Integrable (fun ω => ∫ s in Set.Ioc (u:ℝ) r,
      (ξ1 ω * H1 s.toNNReal ω) * (ξ2 ω * H2 s.toNNReal ω)) P := hFint.integral_prod_right
  have eXW : (fun ω => ∫ s in Set.Ioc (u:ℝ) r,
      (ξ1 ω * H1 s.toNNReal ω) * (ξ2 ω * H2 s.toNNReal ω)) = fun ω =>
      (ξ1 ω * ξ2 ω) * ∫ s in Set.Ioc (u:ℝ) r, H1 s.toNNReal ω * H2 s.toNNReal ω := by
    funext ω; rw [← integral_const_mul]; congr 1; funext s; ring
  have hXW : Integrable (fun ω =>
      (ξ1 ω * ξ2 ω) * ∫ s in Set.Ioc (u:ℝ) r, H1 s.toNNReal ω * H2 s.toNNReal ω) P := by
    rw [← eXW]; exact hXW0
  have hXZ : Integrable (fun ω => (ξ1 ω * ξ2 ω) * ((J1 r ω - J1 u ω) * (J2 r ω - J2 u ω))) P := by
    refine (hξJ1.integrable_mul hξJ2).congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.mul_apply]; ring
  have hξm : StronglyMeasurable[brownianFiltration hB u] (fun ω => ξ1 ω * ξ2 ω) := hξ1.mul hξ2
  calc ∫ ω, (ξ1 ω * (J1 r ω - J1 u ω)) * (ξ2 ω * (J2 r ω - J2 u ω)) ∂P
      = ∫ ω, (ξ1 ω * ξ2 ω) * ((J1 r ω - J1 u ω) * (J2 r ω - J2 u ω)) ∂P := by
        congr 1; funext ω; ring
    _ = ∫ ω, (ξ1 ω * ξ2 ω) *
          ∫ s in Set.Ioc (u:ℝ) r, H1 s.toNNReal ω * H2 s.toNNReal ω ∂volume ∂P :=
        ce_mul_eq hm hξm hXZ (hJ1m.integrable_mul hJ2m) hXW hW hcov
    _ = ∫ ω, ∫ s in Set.Ioc (u:ℝ) r,
          (ξ1 ω * H1 s.toNNReal ω) * (ξ2 ω * H2 s.toNNReal ω) ∂volume ∂P := by rw [eXW]
    _ = _ := (integral_prod_symm _ hFint).symm

theorem riem_sq (hB : IsStdBrownian P B) {j : Fin d} {X δ E K : ℝ≥0 → Ω → ℝ}
    (hX : IsStronglyProgressive (brownianFiltration hB) X) (hX4 : MomBdd P T 4 X)
    (hE : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) δ E)
    (hδ4 : LmF (brownianFiltration hB) P T 4 δ)
    (hK : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j)
      (fun s ω => X s ω * δ s ω) K)
    {u r : ℝ≥0} (hur : u ≤ r) (hr : r ≤ T) :
    (MemLp (fun ω => X u ω * (E r ω - E u ω)) 2 P ∧ MemLp (fun ω => E r ω - E u ω) 4 P ∧
      MemLp (fun ω => K r ω - K u ω) 2 P) ∧
    ∫⁻ ω, ‖X u ω * (E r ω - E u ω) - (K r ω - K u ω)‖ₑ ^ 2 ∂P ≤
      ∫⁻ ω, ∫⁻ s in Set.Ioc (u:ℝ) r, ‖X u ω - X s.toNNReal ω‖ₑ ^ 2 * ‖δ s.toNNReal ω‖ₑ ^ 2
        ∂volume ∂P := by
  have hu : u ≤ T := hur.trans hr
  have hXum : StronglyMeasurable[brownianFiltration hB u] (X u) := hX.stronglyAdapted u
  have hXu4 : MemLp (X u) 4 P := by
    have := momBdd_memLp (m := 4) (by norm_num) hX4 hu
      ((hXum.mono ((brownianFiltration hB).le u)).aestronglyMeasurable)
    simpa using this
  have hE4 : ∀ v ≤ T, MemLp (E v) 4 P := fun v hv => by
    have := ito_moment_memLp hB hE 2 (by norm_num) hδ4 hv
    simpa using this
  have hΔE : MemLp (fun ω => E r ω - E u ω) 4 P := (hE4 r hr).sub (hE4 u hu)
  have hA : MemLp (fun ω => X u ω * (E r ω - E u ω)) 2 P := hΔE.mul' hXu4
  have hΔK : MemLp (fun ω => K r ω - K u ω) 2 P :=
    (ito_memLp hB hK hr).sub (ito_memLp hB hK hu)
  refine ⟨⟨hA, hΔE, hΔK⟩, ?_⟩
  have hD : MemLp (fun ω => X u ω * (E r ω - E u ω) - (K r ω - K u ω)) 2 P := hA.sub hΔK
  have hsub0 : (0:ℝ) ≤ u := u.2
  have hrT : (r:ℝ) ≤ T := hr
  have hδI : MemLp (fun q : ℝ × Ω => δ q.1.toNNReal q.2) 4 (μI P u r) := by
    have := lmf_memLp_I (m := 4) (by norm_num) hδ4 hsub0 hrT; simpa using this
  have hδI2 : MemLp (fun q : ℝ × Ω => δ q.1.toNNReal q.2) 2 (μI P u r) :=
    lmf_memLp_I (m := 2) (by norm_num) hE.1 hsub0 hrT
  have hXδI2 : MemLp (fun q : ℝ × Ω => X q.1.toNNReal q.2 * δ q.1.toNNReal q.2) 2
      (μI P u r) := lmf_memLp_I (m := 2) (by norm_num) hK.1 hsub0 hrT
  have hXuI : MemLp (fun q : ℝ × Ω => X u q.2) 4 (μI P u r) :=
    memLp_snd (by simp [Real.volume_Ioc]) hXu4
  have hF1 : MemLp (fun q : ℝ × Ω => X u q.2 * δ q.1.toNNReal q.2) 2 (μI P u r) :=
    hδI.mul' hXuI
  have h1m : StronglyMeasurable[brownianFiltration hB u] (fun _ : Ω => (1:ℝ)) :=
    stronglyMeasurable_const
  have c11 := cov_ab hB hE hE hur hr hXum hXum hA hA hF1 hF1 hδI2 hδI2
  have c12 := cov_ab hB hE hK hur hr hXum h1m hA (by simpa using hΔK) hF1
    (by simpa using hXδI2) hδI2 hXδI2
  have c22 := cov_ab hB hK hK hur hr h1m h1m (by simpa using hΔK) (by simpa using hΔK)
    (by simpa using hXδI2) (by simpa using hXδI2) hXδI2 hXδI2
  simp only [one_mul] at c12 c22
  have key : ∫ ω, (X u ω * (E r ω - E u ω) - (K r ω - K u ω)) ^ 2 ∂P =
      ∫ q, (X u q.2 * δ q.1.toNNReal q.2 - X q.1.toNNReal q.2 * δ q.1.toNNReal q.2) ^ 2
        ∂(μI P u r) := by
    rw [integral_sq_sub hA hΔK, integral_sq_sub hF1 hXδI2, c11, c12, c22]
  have hF12 : MemLp (fun q : ℝ × Ω =>
      X u q.2 * δ q.1.toNNReal q.2 - X q.1.toNNReal q.2 * δ q.1.toNNReal q.2) 2 (μI P u r) :=
    hF1.sub hXδI2
  rw [sq_lint_eq hD, key, ← sq_lint_eq' hF12,
    lintegral_prod_symm _ (hF12.aestronglyMeasurable.enorm.pow_const 2)]
  refine le_of_eq (lintegral_congr (fun ω => lintegral_congr (fun s => ?_)))
  simp only
  rw [← sub_mul, enorm_mul, mul_pow]

theorem riemann_ito (hB : IsStdBrownian P B) {j : Fin d} {X δ E K : ℝ≥0 → Ω → ℝ}
    (hX : IsStronglyProgressive (brownianFiltration hB) X) (hX4 : MomBdd P T 4 X)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hinc : ∀ u r : ℝ≥0, u ≤ r → r ≤ T →
      ∫⁻ ω, ‖X r ω - X u ω‖ₑ ^ 4 ∂P ≤ C * ENNReal.ofReal (r - u))
    (hE : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) δ E)
    (hδ4 : LmF (brownianFiltration hB) P T 4 δ)
    (hK : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j)
      (fun s ω => X s ω * δ s ω) K)
    {t : ℝ≥0} (ht : t ≤ T) (ht0 : 0 < t) :
    Tendsto (fun n : ℕ => ∫⁻ ω, ‖∑ i ∈ Finset.range n,
      (X (tp t n i) ω * (E (tp t n (i+1)) ω - E (tp t n i) ω) -
        (K (tp t n (i+1)) ω - K (tp t n i) ω))‖ₑ ∂P) atTop (𝓝 0) := by
  set K4 := ∫⁻ ω, ∫⁻ s in Set.Icc (0:ℝ) T, ‖δ s.toNNReal ω‖ₑ ^ 4 ∂volume ∂P with hK4
  have hK4' : K4 ≠ ⊤ := hδ4.2.ne
  have hδm : Measurable (fun q : ℝ × Ω => ‖δ q.1.toNNReal q.2‖ₑ ^ 4) :=
    (prog_sm hδ4.1).enorm.pow_const _
  set e : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (Real.sqrt (Real.sqrt ((t:ℝ) / n))) with he_def
  have he2 : Tendsto (fun n => e n ^ 2) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.pow (n := 2) (tend_e4 t)
    rw [zero_pow two_ne_zero] at h
    exact h
  have hM : C * ENNReal.ofReal t + K4 ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top, hK4'⟩
  have hlim : Tendsto (fun n => e n ^ 2 * (C * ENNReal.ofReal t + K4)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const he2 (Or.inr hM)
  apply tendsto_of_sq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := by omega
  obtain ⟨he0, het, he4⟩ := e4_props t ht0 hn0
  have he20 : e n ^ 2 ≠ 0 := pow_ne_zero 2 he0
  have he2t : e n ^ 2 ≠ ⊤ := ENNReal.pow_ne_top het
  have hinv : (e n ^ 2)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 he20
  have hle : ∀ i, i ≤ n → tp t n i ≤ T := fun i hi => (tp_le t hn0 hi).trans ht
  have hmono : Monotone (fun i => brownianFiltration hB (tp t n i)) :=
    fun i k h => (brownianFiltration hB).mono (tp_mono t n h)
  have hRS := fun i (hi : i < n) =>
    riem_sq hB hX hX4 hE hδ4 hK (tp_mono t n (Nat.le_succ i)) (hle (i+1) hi)
  calc (∫⁻ ω, ‖∑ i ∈ Finset.range n,
        (X (tp t n i) ω * (E (tp t n (i+1)) ω - E (tp t n i) ω) -
          (K (tp t n (i+1)) ω - K (tp t n i) ω))‖ₑ ∂P) ^ 2
      ≤ ∑ i ∈ Finset.range n, ∫⁻ ω, ‖X (tp t n i) ω * (E (tp t n (i+1)) ω - E (tp t n i) ω) -
          (K (tp t n (i+1)) ω - K (tp t n i) ω)‖ₑ ^ 2 ∂P := by
        refine md_err (fun i => (brownianFiltration hB).le _) hmono _ n
          (fun i hi => (hRS i hi).1.1.sub (hRS i hi).1.2.2) (fun i hi => ?_) (fun i hi => ?_)
        · have h1 : tp t n i ≤ tp t n (i+1) := tp_mono t n (Nat.le_succ i)
          exact (((hX.stronglyAdapted _).mono ((brownianFiltration hB).mono h1)).mul
            ((hE.2.1 _).sub ((hE.2.1 _).mono ((brownianFiltration hB).mono h1)))).sub
            ((hK.2.1 _).sub ((hK.2.1 _).mono ((brownianFiltration hB).mono h1)))
        · have h1 : tp t n i ≤ tp t n (i+1) := tp_mono t n (Nat.le_succ i)
          have hr' := hle (i+1) hi
          obtain ⟨⟨hA, hΔE, hΔK⟩, -⟩ := hRS i hi
          have hce1 : P[fun ω => X (tp t n i) ω * (E (tp t n (i+1)) ω - E (tp t n i) ω) |
              brownianFiltration hB (tp t n i)] =ᵐ[P] fun ω => X (tp t n i) ω *
              P[fun ω => E (tp t n (i+1)) ω - E (tp t n i) ω | brownianFiltration hB (tp t n i)] ω :=
            condExp_mul_of_stronglyMeasurable_left (hX.stronglyAdapted _)
              (hA.integrable one_le_two) (hΔE.integrable (by norm_num))
          have hce2 := ito_condExp_increment hB hE h1 hr'
          have hce3 := ito_condExp_increment hB hK h1 hr'
          have hsub : P[fun ω => X (tp t n i) ω * (E (tp t n (i+1)) ω - E (tp t n i) ω) -
              (K (tp t n (i+1)) ω - K (tp t n i) ω) | brownianFiltration hB (tp t n i)] =ᵐ[P]
              P[fun ω => X (tp t n i) ω * (E (tp t n (i+1)) ω - E (tp t n i) ω) |
                brownianFiltration hB (tp t n i)] -
              P[fun ω => K (tp t n (i+1)) ω - K (tp t n i) ω | brownianFiltration hB (tp t n i)] :=
            condExp_sub (hA.integrable one_le_two) (hΔK.integrable one_le_two) _
          filter_upwards [hsub, hce1, hce2, hce3] with ω h1 h2 h3 h4
          rw [h1, Pi.sub_apply, h2, h3, h4]; simp
    _ ≤ ∑ i ∈ Finset.range n, ∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
          ((e n ^ 2)⁻¹ * ‖X (tp t n i) ω - X s.toNNReal ω‖ₑ ^ 4 + 0 +
            e n ^ 2 * ‖δ s.toNNReal ω‖ₑ ^ 4) ∂volume ∂P := by
        refine Finset.sum_le_sum (fun i hi => (hRS i (Finset.mem_range.1 hi)).2.trans ?_)
        refine lintegral_mono (fun ω => lintegral_mono (fun s => ?_))
        have := mul_le_split (‖X (tp t n i) ω - X s.toNNReal ω‖ₑ ^ 2) (‖δ s.toNNReal ω‖ₑ ^ 2)
          (e n ^ 2) he20 he2t
        simpa [← pow_mul] using this
    _ = ∑ i ∈ Finset.range n, ((e n ^ 2)⁻¹ * (∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ)
          (tp t n (i+1)), ‖X (tp t n i) ω - X s.toNNReal ω‖ₑ ^ 4 ∂volume ∂P)
          + 0 * volume (Set.Ioc (tp t n i : ℝ) (tp t n (i+1)))
          + e n ^ 2 * ∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
              ‖δ s.toNNReal ω‖ₑ ^ 4 ∂volume ∂P) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact lint2_split3 (fun s ω => ‖X (tp t n i) ω - X s.toNNReal ω‖ₑ ^ 4)
          (fun s ω => ‖δ s.toNNReal ω‖ₑ ^ 4) ((meas_diff hX _).pow_const 4) hδm _ _ _ hinv he2t
    _ = (e n ^ 2)⁻¹ * (∑ i ∈ Finset.range n, ∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ)
          (tp t n (i+1)), ‖X (tp t n i) ω - X s.toNNReal ω‖ₑ ^ 4 ∂volume ∂P)
          + e n ^ 2 * ∑ i ∈ Finset.range n, ∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
              ‖δ s.toNNReal ω‖ₑ ^ 4 ∂volume ∂P := by
        simp only [zero_mul, add_zero]
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ (e n ^ 2)⁻¹ * (C * ENNReal.ofReal (t / n) * ENNReal.ofReal t) + e n ^ 2 * K4 := by
        gcongr
        · exact grid_X4 hX hinc ht hn0
        · exact grid_Q _ hδm ht hn0
    _ = e n ^ 2 * (C * ENNReal.ofReal t + K4) := by
        rw [← he4]
        have : (e n ^ 2)⁻¹ * (C * e n ^ 4 * ENNReal.ofReal t) =
            e n ^ 2 * (C * ENNReal.ofReal t) := by
          calc (e n ^ 2)⁻¹ * (C * e n ^ 4 * ENNReal.ofReal t)
              = ((e n ^ 2)⁻¹ * e n ^ 2) * (e n ^ 2 * (C * ENNReal.ofReal t)) := by ring
            _ = _ := by rw [ENNReal.inv_mul_cancel he20 he2t, one_mul]
        rw [this]; ring

end Est3

section Est4

theorem int_sm_aux {Ω' : Type*} [MeasurableSpace Ω'] {g : ℝ × Ω' → ℝ} (hg : StronglyMeasurable g)
    (S : Set ℝ) : StronglyMeasurable (fun ω => ∫ s in S, g (s, ω)) :=
  hg.integral_prod_left'

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0}

theorem prog_sm_at {𝓕 : Filtration ℝ≥0 mΩ} {φ : ℝ≥0 → Ω → ℝ} (hφ : IsStronglyProgressive 𝓕 φ)
    (r : ℝ≥0) : @StronglyMeasurable (ℝ × Ω) ℝ _ (@Prod.instMeasurableSpace ℝ Ω _ (𝓕 r))
      (fun q => φ (min q.1.toNNReal r) q.2) := by
  have h1 : @Measurable (ℝ × Ω) (Set.Iic r) (@Prod.instMeasurableSpace ℝ Ω _ (𝓕 r)) _
      (fun q => (⟨min q.1.toNNReal r, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic r)) :=
    ((@measurable_fst ℝ Ω _ (𝓕 r)).real_toNNReal.min measurable_const).subtype_mk
  have h2 : @Measurable (ℝ × Ω) Ω (@Prod.instMeasurableSpace ℝ Ω _ (𝓕 r)) (𝓕 r)
      (fun q => q.2) := @measurable_snd ℝ Ω _ (𝓕 r)
  have hcm : @Measurable (ℝ × Ω) (Set.Iic r × Ω) (@Prod.instMeasurableSpace ℝ Ω _ (𝓕 r))
      (@Prod.instMeasurableSpace (Set.Iic r) Ω _ (𝓕 r))
      (fun q => ((⟨min q.1.toNNReal r, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic r), q.2)) :=
    h1.prodMk h2
  exact (hφ r).comp_measurable hcm

theorem int_adapted {𝓕 : Filtration ℝ≥0 mΩ} {φ : ℝ≥0 → Ω → ℝ} (hφ : IsStronglyProgressive 𝓕 φ)
    (u r : ℝ≥0) :
    StronglyMeasurable[𝓕 r] (fun ω => ∫ s in Set.Ioc (u:ℝ) r, φ s.toNNReal ω) := by
  have h3 := @int_sm_aux Ω (𝓕 r) _ (prog_sm_at hφ r) (Set.Ioc (u:ℝ) r)
  have e : (fun ω => ∫ s in Set.Ioc (u:ℝ) r, φ (min s.toNNReal r) ω) =
      fun ω => ∫ s in Set.Ioc (u:ℝ) r, φ s.toNNReal ω := by
    funext ω
    refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
    have : s.toNNReal ≤ r := by rw [Real.toNNReal_le_iff_le_coe]; exact hs.2
    simp only [min_eq_left this]
  rw [← e]; exact h3

theorem memLp_int2 {𝓕 : Filtration ℝ≥0 mΩ} {γ δ : ℝ≥0 → Ω → ℝ} (hγ4 : LmF 𝓕 P T 4 γ)
    (hδ4 : LmF 𝓕 P T 4 δ) {u r : ℝ≥0} (hr : r ≤ T) :
    MemLp (fun ω => ∫ s in Set.Ioc (u:ℝ) r, γ s.toNNReal ω * δ s.toNNReal ω) 2 P := by
  have hsub0 : (0:ℝ) ≤ u := u.2
  have hrT : (r:ℝ) ≤ T := hr
  have hsub : Set.Ioc (u:ℝ) r ⊆ Set.Icc 0 (T:ℝ) := fun s hs =>
    ⟨hsub0.trans hs.1.le, hs.2.trans hrT⟩
  have hγI : MemLp (fun q : ℝ × Ω => γ q.1.toNNReal q.2) 4 (μI P u r) := by
    have := lmf_memLp_I (m := 4) (by norm_num) hγ4 hsub0 hrT; simpa using this
  have hδI : MemLp (fun q : ℝ × Ω => δ q.1.toNNReal q.2) 4 (μI P u r) := by
    have := lmf_memLp_I (m := 4) (by norm_num) hδ4 hsub0 hrT; simpa using this
  have hprod : Integrable (fun q : ℝ × Ω => γ q.1.toNNReal q.2 * δ q.1.toNNReal q.2)
      (μI P u r) := (hδI.mul' hγI).integrable one_le_two
  refine memLp2_of_lint hprod.integral_prod_right.aestronglyMeasurable ?_
  have hγm : Measurable (fun q : ℝ × Ω => ‖γ q.1.toNNReal q.2‖ₑ ^ 4) :=
    (prog_sm hγ4.1).enorm.pow_const _
  have hF : Measurable (fun ω => ∫⁻ s in Set.Ioc (u:ℝ) r, ‖γ s.toNNReal ω‖ₑ ^ 4) :=
    hγm.lintegral_prod_left'
  calc ∫⁻ ω, ‖∫ s in Set.Ioc (u:ℝ) r, γ s.toNNReal ω * δ s.toNNReal ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (r - u) * ((∫⁻ s in Set.Ioc (u:ℝ) r, ‖γ s.toNNReal ω‖ₑ ^ 4) +
          ∫⁻ s in Set.Ioc (u:ℝ) r, ‖δ s.toNNReal ω‖ₑ ^ 4) ∂P :=
        lintegral_mono (fun ω => int_sq_bound _ _ (prog_section hγ4.1 ω).measurable
          (prog_section hδ4.1 ω).measurable _ _)
    _ < ⊤ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hF]
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
        · exact lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono_set hsub) hγ4.2
        · exact lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono_set hsub) hδ4.2

theorem tend_V (t : ℝ≥0) :
    Tendsto (fun n : ℕ => ENNReal.ofReal ((t:ℝ) / n)) atTop (𝓝 0) := by
  simpa using ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat (t:ℝ))

theorem riemann_bracket (hB : IsStdBrownian P B) {j j' : Fin d} {γ δ D E : ℝ≥0 → Ω → ℝ}
    (hD : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) γ D)
    (hγ4 : LmF (brownianFiltration hB) P T 4 γ)
    (hE : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j') δ E)
    (hδ4 : LmF (brownianFiltration hB) P T 4 δ) {t : ℝ≥0} (ht : t ≤ T) :
    Tendsto (fun n : ℕ => ∫⁻ ω, ‖∑ i ∈ Finset.range n,
      ((D (tp t n (i+1)) ω - D (tp t n i) ω) * (E (tp t n (i+1)) ω - E (tp t n i) ω) -
        (if j = j' then ∫ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
          γ s.toNNReal ω * δ s.toNNReal ω else 0))‖ₑ ∂P) atTop (𝓝 0) := by
  set Qγ := ∫⁻ ω, ∫⁻ s in Set.Icc (0:ℝ) T, ‖γ s.toNNReal ω‖ₑ ^ 4 ∂volume ∂P with hQγ
  set Qδ := ∫⁻ ω, ∫⁻ s in Set.Icc (0:ℝ) T, ‖δ s.toNNReal ω‖ₑ ^ 4 ∂volume ∂P with hQδ
  set c4 := 4 * (ENNReal.ofReal (momC 2) ^ 2 + 1) with hc4
  have hMt : c4 * (Qγ + Qδ) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨by simp, by simp⟩))
      (ENNReal.add_ne_top.2 ⟨hγ4.2.ne, hδ4.2.ne⟩)
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((t:ℝ) / n) * (c4 * (Qγ + Qδ))) atTop
      (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (tend_V t) (Or.inr hMt)
  have hγm : Measurable (fun q : ℝ × Ω => ‖γ q.1.toNNReal q.2‖ₑ ^ 4) :=
    (prog_sm hγ4.1).enorm.pow_const _
  have hδm : Measurable (fun q : ℝ × Ω => ‖δ q.1.toNNReal q.2‖ₑ ^ 4) :=
    (prog_sm hδ4.1).enorm.pow_const _
  apply tendsto_of_sq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := by omega
  have hle : ∀ i, i ≤ n → tp t n i ≤ T := fun i hi => (tp_le t hn0 hi).trans ht
  have hmono : Monotone (fun i => brownianFiltration hB (tp t n i)) :=
    fun i k h => (brownianFiltration hB).mono (tp_mono t n h)
  have hD4 : ∀ v ≤ T, MemLp (D v) 4 P := fun v hv => by
    have := ito_moment_memLp hB hD 2 (by norm_num) hγ4 hv; simpa using this
  have hE4 : ∀ v ≤ T, MemLp (E v) 4 P := fun v hv => by
    have := ito_moment_memLp hB hE 2 (by norm_num) hδ4 hv; simpa using this
  set V := ENNReal.ofReal ((t:ℝ) / n) with hVdef
  have hW : ∀ i < n, MemLp (fun ω => if j = j' then ∫ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
        γ s.toNNReal ω * δ s.toNNReal ω else 0) 2 P ∧
      StronglyMeasurable[brownianFiltration hB (tp t n (i+1))] (fun ω => if j = j' then
        ∫ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)), γ s.toNNReal ω * δ s.toNNReal ω else 0) ∧
      ∀ ω, ‖if j = j' then ∫ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
        γ s.toNNReal ω * δ s.toNNReal ω else 0‖ₑ ≤ ‖∫ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
        γ s.toNNReal ω * δ s.toNNReal ω‖ₑ := by
    intro i hi
    have h1 := memLp_int2 (u := tp t n i) hγ4 hδ4 (hle (i+1) hi)
    have h2 := int_adapted (hγ4.1.mul hδ4.1) (tp t n i) (tp t n (i+1))
    by_cases hj : j = j'
    · simp only [hj, if_true]
      exact ⟨h1, h2, fun ω => le_rfl⟩
    · simp only [hj, if_false]
      exact ⟨memLp_const 0, stronglyMeasurable_const, fun ω => by simp⟩
  have term_bound : ∀ i < n, ∫⁻ ω, ‖(D (tp t n (i+1)) ω - D (tp t n i) ω) *
      (E (tp t n (i+1)) ω - E (tp t n i) ω) -
      (if j = j' then ∫ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
          γ s.toNNReal ω * δ s.toNNReal ω else 0)‖ₑ ^ 2 ∂P ≤
      c4 * V * ((∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
          ‖γ s.toNNReal ω‖ₑ ^ 4 ∂volume ∂P) +
        ∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
          ‖δ s.toNNReal ω‖ₑ ^ 4 ∂volume ∂P) := by
    intro i hi
    obtain ⟨-, -, hWb⟩ := hW i hi
    have hur : tp t n i ≤ tp t n (i+1) := tp_mono t n (Nat.le_succ i)
    have hr : tp t n (i+1) ≤ T := hle (i+1) hi
    have hru : ENNReal.ofReal ((tp t n (i+1) : ℝ) - tp t n i) = V := by rw [tp_sub t hn0 i]
    have hDm : Measurable (fun ω => ‖D (tp t n (i+1)) ω - D (tp t n i) ω‖ₑ ^ 4) :=
      (((show Measurable (D (tp t n (i+1))) from ((hD.2.1 _).mono ((brownianFiltration hB).le _)).measurable).sub
        (show Measurable (D (tp t n i)) from ((hD.2.1 _).mono ((brownianFiltration hB).le _)).measurable))).enorm.pow_const _
    have hEm : Measurable (fun ω => ‖E (tp t n (i+1)) ω - E (tp t n i) ω‖ₑ ^ 4) :=
      (((show Measurable (E (tp t n (i+1))) from ((hE.2.1 _).mono ((brownianFiltration hB).le _)).measurable).sub
        (show Measurable (E (tp t n i)) from ((hE.2.1 _).mono ((brownianFiltration hB).le _)).measurable))).enorm.pow_const _
    have hDE : Measurable (fun ω => ‖D (tp t n (i+1)) ω - D (tp t n i) ω‖ₑ ^ 4 +
        ‖E (tp t n (i+1)) ω - E (tp t n i) ω‖ₑ ^ 4) := hDm.add hEm
    have hFγ : Measurable (fun ω => ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
        ‖γ s.toNNReal ω‖ₑ ^ 4) := hγm.lintegral_prod_left'
    have hpt : ∀ ω, ‖(D (tp t n (i+1)) ω - D (tp t n i) ω) *
        (E (tp t n (i+1)) ω - E (tp t n i) ω) -
        (if j = j' then ∫ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
          γ s.toNNReal ω * δ s.toNNReal ω else 0)‖ₑ ^ 2 ≤
        4 * ((‖D (tp t n (i+1)) ω - D (tp t n i) ω‖ₑ ^ 4 +
          ‖E (tp t n (i+1)) ω - E (tp t n i) ω‖ₑ ^ 4) +
          V * ((∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)), ‖γ s.toNNReal ω‖ₑ ^ 4) +
            ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)), ‖δ s.toNNReal ω‖ₑ ^ 4)) := by
      intro ω
      have hIb := int_sq_bound (fun s => γ s.toNNReal ω) (fun s => δ s.toNNReal ω)
        (prog_section hγ4.1 ω).measurable (prog_section hδ4.1 ω).measurable
        (tp t n i) (tp t n (i+1))
      rw [hru] at hIb
      have hm := mul_le_split (‖D (tp t n (i+1)) ω - D (tp t n i) ω‖ₑ ^ 2)
        (‖E (tp t n (i+1)) ω - E (tp t n i) ω‖ₑ ^ 2) 1 one_ne_zero ENNReal.one_ne_top
      simp only [inv_one, one_mul, ← pow_mul, Nat.reduceMul] at hm
      calc _ ≤ (‖(D (tp t n (i+1)) ω - D (tp t n i) ω) *
              (E (tp t n (i+1)) ω - E (tp t n i) ω)‖ₑ +
            ‖if j = j' then ∫ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
              γ s.toNNReal ω * δ s.toNNReal ω else 0‖ₑ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (enorm_sub_le) 2
        _ ≤ 2 ^ 2 * (‖(D (tp t n (i+1)) ω - D (tp t n i) ω) *
              (E (tp t n (i+1)) ω - E (tp t n i) ω)‖ₑ ^ 2 +
            ‖if j = j' then ∫ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
              γ s.toNNReal ω * δ s.toNNReal ω else 0‖ₑ ^ 2) := add_pow_le' _ _ 2
        _ ≤ _ := by
            rw [enorm_mul, mul_pow, show (2:ℝ≥0∞) ^ 2 = 4 by norm_num]
            exact mul_le_mul_of_nonneg_left (add_le_add hm
              ((pow_le_pow_left₀ (by positivity) (hWb ω) 2).trans hIb)) (by positivity)
    calc _ ≤ ∫⁻ ω, 4 * ((‖D (tp t n (i+1)) ω - D (tp t n i) ω‖ₑ ^ 4 +
          ‖E (tp t n (i+1)) ω - E (tp t n i) ω‖ₑ ^ 4) +
          V * ((∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)), ‖γ s.toNNReal ω‖ₑ ^ 4) +
            ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)), ‖δ s.toNNReal ω‖ₑ ^ 4)) ∂P :=
          lintegral_mono hpt
      _ = 4 * (((∫⁻ ω, ‖D (tp t n (i+1)) ω - D (tp t n i) ω‖ₑ ^ 4 ∂P) +
          ∫⁻ ω, ‖E (tp t n (i+1)) ω - E (tp t n i) ω‖ₑ ^ 4 ∂P) +
          V * ((∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
              ‖γ s.toNNReal ω‖ₑ ^ 4 ∂volume ∂P) +
            ∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
              ‖δ s.toNNReal ω‖ₑ ^ 4 ∂volume ∂P)) := by
          rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left hDE,
            lintegral_add_left hDm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left hFγ]
      _ ≤ 4 * ((ENNReal.ofReal (momC 2) ^ 2 * V * (∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ)
              (tp t n (i+1)), ‖γ s.toNNReal ω‖ₑ ^ 4 ∂volume ∂P) +
            ENNReal.ofReal (momC 2) ^ 2 * V * (∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ)
              (tp t n (i+1)), ‖δ s.toNNReal ω‖ₑ ^ 4 ∂volume ∂P)) +
          V * ((∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
              ‖γ s.toNNReal ω‖ₑ ^ 4 ∂volume ∂P) +
            ∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
              ‖δ s.toNNReal ω‖ₑ ^ 4 ∂volume ∂P)) := by
          gcongr
          · have := ito_inc4 hB hD hγ4 hur hr; rwa [hru] at this
          · have := ito_inc4 hB hE hδ4 hur hr; rwa [hru] at this
      _ = _ := by rw [hc4]; ring
  calc (∫⁻ ω, ‖∑ i ∈ Finset.range n,
        ((D (tp t n (i+1)) ω - D (tp t n i) ω) * (E (tp t n (i+1)) ω - E (tp t n i) ω) -
          (if j = j' then ∫ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
            γ s.toNNReal ω * δ s.toNNReal ω else 0))‖ₑ ∂P) ^ 2
      ≤ ∑ i ∈ Finset.range n, ∫⁻ ω, ‖(D (tp t n (i+1)) ω - D (tp t n i) ω) *
          (E (tp t n (i+1)) ω - E (tp t n i) ω) -
          (if j = j' then ∫ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
            γ s.toNNReal ω * δ s.toNNReal ω else 0)‖ₑ ^ 2 ∂P := by
        refine md_err (fun i => (brownianFiltration hB).le _) hmono _ n (fun i hi => ?_)
          (fun i hi => ?_) (fun i hi => ?_)
        · have hΔD : MemLp (fun ω => D (tp t n (i+1)) ω - D (tp t n i) ω) 4 P :=
            (hD4 _ (hle (i+1) hi)).sub (hD4 _ (hle i hi.le))
          have hΔE : MemLp (fun ω => E (tp t n (i+1)) ω - E (tp t n i) ω) 4 P :=
            (hE4 _ (hle (i+1) hi)).sub (hE4 _ (hle i hi.le))
          exact (hΔE.mul' hΔD).sub (hW i hi).1
        · have h1 : tp t n i ≤ tp t n (i+1) := tp_mono t n (Nat.le_succ i)
          exact (((hD.2.1 _).sub ((hD.2.1 _).mono ((brownianFiltration hB).mono h1))).mul
            ((hE.2.1 _).sub ((hE.2.1 _).mono ((brownianFiltration hB).mono h1)))).sub
            (hW i hi).2.1
        · have h1 : tp t n i ≤ tp t n (i+1) := tp_mono t n (Nat.le_succ i)
          have hcov := ito_condExp_cov hB hD hE h1 (hle (i+1) hi)
          have hΔD : MemLp (fun ω => D (tp t n (i+1)) ω - D (tp t n i) ω) 4 P :=
            (hD4 _ (hle (i+1) hi)).sub (hD4 _ (hle i hi.le))
          have hΔE : MemLp (fun ω => E (tp t n (i+1)) ω - E (tp t n i) ω) 4 P :=
            (hE4 _ (hle (i+1) hi)).sub (hE4 _ (hle i hi.le))
          have hint1 : Integrable (fun ω => (D (tp t n (i+1)) ω - D (tp t n i) ω) *
              (E (tp t n (i+1)) ω - E (tp t n i) ω)) P := (hΔE.mul' hΔD).integrable one_le_two
          have hsub := condExp_sub hint1 ((hW i hi).1.integrable one_le_two)
            (brownianFiltration hB (tp t n i))
          filter_upwards [hsub, hcov] with ω h1 h2
          rw [show (fun ω => (D (tp t n (i+1)) ω - D (tp t n i) ω) *
              (E (tp t n (i+1)) ω - E (tp t n i) ω) -
              (if j = j' then ∫ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
                γ s.toNNReal ω * δ s.toNNReal ω else 0)) =
              (fun ω => (D (tp t n (i+1)) ω - D (tp t n i) ω) *
              (E (tp t n (i+1)) ω - E (tp t n i) ω)) -
              (fun ω => if j = j' then ∫ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
                γ s.toNNReal ω * δ s.toNNReal ω else 0) from rfl, h1, Pi.sub_apply, h2]
          simp
    _ ≤ ∑ i ∈ Finset.range n, c4 * V * ((∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
          ‖γ s.toNNReal ω‖ₑ ^ 4 ∂volume ∂P) +
        ∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
          ‖δ s.toNNReal ω‖ₑ ^ 4 ∂volume ∂P) :=
        Finset.sum_le_sum (fun i hi => term_bound i (Finset.mem_range.1 hi))
    _ ≤ c4 * V * (Qγ + Qδ) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        gcongr
        · exact grid_Q _ hγm ht hn0
        · exact grid_Q _ hδm ht hn0
    _ = V * (c4 * (Qγ + Qδ)) := by ring

theorem riem_small_AB {𝓕 : Filtration ℝ≥0 mΩ} {a b : ℝ≥0 → Ω → ℝ} (ha : L2F 𝓕 P T a)
    (hb : L2F 𝓕 P T b) {t : ℝ≥0} (ht : t ≤ T) :
    Tendsto (fun n : ℕ => ∫⁻ ω, ‖∑ i ∈ Finset.range n,
      (∫ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)), a s.toNNReal ω) *
      (∫ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)), b s.toNNReal ω)‖ₑ ∂P) atTop (𝓝 0) := by
  set Ka := ∫⁻ ω, ∫⁻ s in Set.Icc (0:ℝ) T, ‖a s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P with hKa
  set Kb := ∫⁻ ω, ∫⁻ s in Set.Icc (0:ℝ) T, ‖b s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P with hKb
  have ham : Measurable (fun q : ℝ × Ω => ‖a q.1.toNNReal q.2‖ₑ ^ 2) :=
    (prog_sm ha.1).enorm.pow_const _
  have hbm : Measurable (fun q : ℝ × Ω => ‖b q.1.toNNReal q.2‖ₑ ^ 2) :=
    (prog_sm hb.1).enorm.pow_const _
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((t:ℝ) / n) * (Ka + Kb)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (tend_V t)
      (Or.inr (ENNReal.add_ne_top.2 ⟨ha.2.ne, hb.2.ne⟩))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := by omega
  set V := ENNReal.ofReal ((t:ℝ) / n) with hVdef
  have hpt : ∀ ω, ‖∑ i ∈ Finset.range n,
      (∫ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)), a s.toNNReal ω) *
      (∫ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)), b s.toNNReal ω)‖ₑ ≤
      ∑ i ∈ Finset.range n, V * ((∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
        ‖a s.toNNReal ω‖ₑ ^ 2) + ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
        ‖b s.toNNReal ω‖ₑ ^ 2) := by
    intro ω
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    have h1 := drift_sq_bound (fun s => a s.toNNReal ω) (prog_section ha.1 ω).measurable
      (tp t n i) (tp t n (i+1))
    have h2 := drift_sq_bound (fun s => b s.toNNReal ω) (prog_section hb.1 ω).measurable
      (tp t n i) (tp t n (i+1))
    rw [tp_sub t hn0 i] at h1 h2
    have hm := mul_le_split (‖∫ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)), a s.toNNReal ω‖ₑ)
      (‖∫ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)), b s.toNNReal ω‖ₑ) 1 one_ne_zero
      ENNReal.one_ne_top
    simp only [inv_one, one_mul] at hm
    rw [enorm_mul, mul_add]
    exact hm.trans (add_le_add h1 h2)
  have hFa : ∀ i, Measurable (fun ω => ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
      ‖a s.toNNReal ω‖ₑ ^ 2) := fun i => ham.lintegral_prod_left'
  have hFb : ∀ i, Measurable (fun ω => ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
      ‖b s.toNNReal ω‖ₑ ^ 2) := fun i => hbm.lintegral_prod_left'
  calc _ ≤ ∫⁻ ω, ∑ i ∈ Finset.range n, V * ((∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
        ‖a s.toNNReal ω‖ₑ ^ 2) + ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
        ‖b s.toNNReal ω‖ₑ ^ 2) ∂P := lintegral_mono hpt
    _ = ∑ i ∈ Finset.range n, V * ((∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
        ‖a s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P) + ∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ)
        (tp t n (i+1)), ‖b s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P) := by
        have hm : ∀ i ∈ Finset.range n, AEMeasurable (fun ω => V *
            ((∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)), ‖a s.toNNReal ω‖ₑ ^ 2) +
              ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)), ‖b s.toNNReal ω‖ₑ ^ 2)) P :=
          fun i _ => (((hFa i).add (hFb i)).const_mul V).aemeasurable
        rw [lintegral_finsetSum' _ hm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (hFa i)]
    _ ≤ V * (Ka + Kb) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        gcongr
        · exact grid_Q _ ham ht hn0
        · exact grid_Q _ hbm ht hn0

theorem riem_small_AE (hB : IsStdBrownian P B) {j : Fin d} {a δ E : ℝ≥0 → Ω → ℝ}
    (ha : L2F (brownianFiltration hB) P T a)
    (hE : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) δ E) {t : ℝ≥0}
    (ht : t ≤ T) (ht0 : 0 < t) :
    Tendsto (fun n : ℕ => ∫⁻ ω, ‖∑ i ∈ Finset.range n,
      (∫ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)), a s.toNNReal ω) *
      (E (tp t n (i+1)) ω - E (tp t n i) ω)‖ₑ ∂P) atTop (𝓝 0) := by
  set Ka := ∫⁻ ω, ∫⁻ s in Set.Icc (0:ℝ) T, ‖a s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P with hKa
  set Kδ := ∫⁻ ω, ∫⁻ s in Set.Icc (0:ℝ) T, ‖δ s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P with hKδ
  have ham : Measurable (fun q : ℝ × Ω => ‖a q.1.toNNReal q.2‖ₑ ^ 2) :=
    (prog_sm ha.1).enorm.pow_const _
  have hδm : Measurable (fun q : ℝ × Ω => ‖δ q.1.toNNReal q.2‖ₑ ^ 2) :=
    (prog_sm hE.1.1).enorm.pow_const _
  set e : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (Real.sqrt (Real.sqrt ((t:ℝ) / n))) with he_def
  have he2 : Tendsto (fun n => e n ^ 2) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.pow (n := 2) (tend_e4 t)
    rw [zero_pow two_ne_zero] at h
    exact h
  have hlim : Tendsto (fun n => e n ^ 2 * (Ka + Kδ)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const he2
      (Or.inr (ENNReal.add_ne_top.2 ⟨ha.2.ne, hE.1.2.ne⟩))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := by omega
  obtain ⟨he0, het, he4⟩ := e4_props t ht0 hn0
  have he20 : e n ^ 2 ≠ 0 := pow_ne_zero 2 he0
  have he2t : e n ^ 2 ≠ ⊤ := ENNReal.pow_ne_top het
  have hinv : (e n ^ 2)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 he20
  have hle : ∀ i, i ≤ n → tp t n i ≤ T := fun i hi => (tp_le t hn0 hi).trans ht
  set V := ENNReal.ofReal ((t:ℝ) / n) with hVdef
  have hpt : ∀ ω, ‖∑ i ∈ Finset.range n,
      (∫ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)), a s.toNNReal ω) *
      (E (tp t n (i+1)) ω - E (tp t n i) ω)‖ₑ ≤
      ∑ i ∈ Finset.range n, ((e n ^ 2)⁻¹ * V * (∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
        ‖a s.toNNReal ω‖ₑ ^ 2) + e n ^ 2 * ‖E (tp t n (i+1)) ω - E (tp t n i) ω‖ₑ ^ 2) := by
    intro ω
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    have h1 := drift_sq_bound (fun s => a s.toNNReal ω) (prog_section ha.1 ω).measurable
      (tp t n i) (tp t n (i+1))
    rw [tp_sub t hn0 i] at h1
    have hm := mul_le_split (‖∫ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)), a s.toNNReal ω‖ₑ)
      (‖E (tp t n (i+1)) ω - E (tp t n i) ω‖ₑ) (e n ^ 2) he20 he2t
    rw [enorm_mul]
    refine hm.trans (add_le_add ?_ le_rfl)
    rw [mul_assoc]; gcongr
  have hFa : ∀ i, Measurable (fun ω => ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
      ‖a s.toNNReal ω‖ₑ ^ 2) := fun i => ham.lintegral_prod_left'
  have hEm : ∀ i, Measurable (fun ω => e n ^ 2 * ‖E (tp t n (i+1)) ω - E (tp t n i) ω‖ₑ ^ 2) :=
    fun i => ((((show Measurable (E (tp t n (i+1))) from ((hE.2.1 _).mono ((brownianFiltration hB).le _)).measurable).sub
      (show Measurable (E (tp t n i)) from ((hE.2.1 _).mono ((brownianFiltration hB).le _)).measurable))).enorm.pow_const _).const_mul _
  have hinc2 : ∀ i ∈ Finset.range n, ∫⁻ ω, ‖E (tp t n (i+1)) ω - E (tp t n i) ω‖ₑ ^ 2 ∂P ≤
      ∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)), ‖δ s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P :=
    fun i hi => ito_inc2 hB hE (tp_mono t n (Nat.le_succ i)) (hle (i+1) (Finset.mem_range.1 hi))
  calc _ ≤ ∫⁻ ω, ∑ i ∈ Finset.range n, ((e n ^ 2)⁻¹ * V *
        (∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)), ‖a s.toNNReal ω‖ₑ ^ 2) +
        e n ^ 2 * ‖E (tp t n (i+1)) ω - E (tp t n i) ω‖ₑ ^ 2) ∂P := lintegral_mono hpt
    _ = ∑ i ∈ Finset.range n, ((e n ^ 2)⁻¹ * V *
        (∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)), ‖a s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P) +
        e n ^ 2 * ∫⁻ ω, ‖E (tp t n (i+1)) ω - E (tp t n i) ω‖ₑ ^ 2 ∂P) := by
        have hm : ∀ i ∈ Finset.range n, AEMeasurable (fun ω => (e n ^ 2)⁻¹ * V *
            (∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)), ‖a s.toNNReal ω‖ₑ ^ 2) +
            e n ^ 2 * ‖E (tp t n (i+1)) ω - E (tp t n i) ω‖ₑ ^ 2) P :=
          fun i _ => (((hFa i).const_mul _).add (hEm i)).aemeasurable
        rw [lintegral_finsetSum' _ hm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [lintegral_add_left ((hFa i).const_mul _), lintegral_const_mul' _ _
          (ENNReal.mul_ne_top hinv ENNReal.ofReal_ne_top), lintegral_const_mul' _ _ he2t]
    _ ≤ (e n ^ 2)⁻¹ * V * Ka + e n ^ 2 * Kδ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        gcongr
        · exact grid_Q _ ham ht hn0
        · exact (Finset.sum_le_sum hinc2).trans (grid_Q _ hδm ht hn0)
    _ = e n ^ 2 * (Ka + Kδ) := by
        rw [← he4]
        have : (e n ^ 2)⁻¹ * e n ^ 4 = e n ^ 2 := by
          rw [show e n ^ 4 = e n ^ 2 * e n ^ 2 by ring, ← mul_assoc,
            ENNReal.inv_mul_cancel he20 he2t, one_mul]
        rw [this]; ring

end Est4

section Alg

theorem alg_id {d : ℕ} (x y A B P1 P2 : ℝ) (dx dy dk1 dk2 : Fin d → ℝ) (P3 : Fin d → Fin d → ℝ) :
    (x + (A + ∑ j, dx j)) * (y + (B + ∑ j, dy j)) - x * y - (P1 + P2 + ∑ j, P3 j j) -
      ∑ j, (dk1 j + dk2 j) =
    (x * B - P1) + (y * A - P2) + ∑ j, (x * dy j - dk1 j) + ∑ j, (y * dx j - dk2 j) + A * B +
      ∑ j, A * dy j + ∑ j, B * dx j +
      ∑ j, ∑ j', (dx j * dy j' - if j = j' then P3 j j' else 0) := by
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem path_id {d n : ℕ} (X Y A B P1 P2 : ℕ → ℝ) (dx dy dk1 dk2 : ℕ → Fin d → ℝ)
    (P3 : ℕ → Fin d → Fin d → ℝ) {C K : ℝ}
    (hX : ∀ i ∈ Finset.range n, X (i+1) - X i = A i + ∑ j, dx i j)
    (hY : ∀ i ∈ Finset.range n, Y (i+1) - Y i = B i + ∑ j, dy i j)
    (hC : C = ∑ i ∈ Finset.range n, (P1 i + P2 i + ∑ j, P3 i j j))
    (hK : K = ∑ i ∈ Finset.range n, ∑ j, (dk1 i j + dk2 i j)) :
    X n * Y n - X 0 * Y 0 - C - K =
    ∑ i ∈ Finset.range n, ((X i * B i - P1 i) + (Y i * A i - P2 i) +
      ∑ j, (X i * dy i j - dk1 i j) + ∑ j, (Y i * dx i j - dk2 i j) + A i * B i +
      ∑ j, A i * dy i j + ∑ j, B i * dx i j +
      ∑ j, ∑ j', (dx i j * dy i j' - if j = j' then P3 i j j' else 0)) := by
  subst hC hK
  have tele : X n * Y n - X 0 * Y 0 = ∑ i ∈ Finset.range n, (X (i+1) * Y (i+1) - X i * Y i) :=
    (Finset.sum_range_sub (fun i => X i * Y i) n).symm
  rw [tele, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have e1 : X (i+1) = X i + (A i + ∑ j, dx i j) := by linarith [hX i hi]
  have e2 : Y (i+1) = Y i + (B i + ∑ j, dy i j) := by linarith [hY i hi]
  rw [e1, e2]
  exact alg_id _ _ _ _ _ _ _ _ _ _ _

theorem enorm_add8 (a1 a2 a3 a4 a5 a6 a7 a8 : ℝ) :
    ‖a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8‖ₑ ≤
      ‖a1‖ₑ + ‖a2‖ₑ + ‖a3‖ₑ + ‖a4‖ₑ + ‖a5‖ₑ + ‖a6‖ₑ + ‖a7‖ₑ + ‖a8‖ₑ := by
  refine (enorm_add_le _ _).trans ?_; gcongr
  refine (enorm_add_le _ _).trans ?_; gcongr
  refine (enorm_add_le _ _).trans ?_; gcongr
  refine (enorm_add_le _ _).trans ?_; gcongr
  refine (enorm_add_le _ _).trans ?_; gcongr
  refine (enorm_add_le _ _).trans ?_; gcongr
  exact enorm_add_le _ _

theorem isum_Ioc (f : ℝ → ℝ) (s : ℕ → ℝ) (hs : Monotone s) (k : ℕ)
    (hf : IntegrableOn f (Set.Ioc (s 0) (s k))) :
    ∑ i ∈ Finset.range k, ∫ r in Set.Ioc (s i) (s (i+1)), f r =
      ∫ r in Set.Ioc (s 0) (s k), f r := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : Set.Ioc (s 0) (s k) ⊆ Set.Ioc (s 0) (s (k+1)) :=
      Set.Ioc_subset_Ioc le_rfl (hs (Nat.le_succ k))
    have h2 : Set.Ioc (s k) (s (k+1)) ⊆ Set.Ioc (s 0) (s (k+1)) :=
      Set.Ioc_subset_Ioc (hs (Nat.zero_le k)) le_rfl
    rw [Finset.sum_range_succ, ih (hf.mono_set h1), ← setIntegral_union Ioc_disj measurableSet_Ioc
      (hf.mono_set h1) (hf.mono_set h2),
      Set.Ioc_union_Ioc_eq_Ioc (hs (Nat.zero_le k)) (hs (Nat.le_succ k))]

theorem drift_err (x : ℝ) (f g k : ℝ → ℝ) (I : Set ℝ) (hk : ∀ s, k s = f s * g s)
    (hg : IntegrableOn g I) (hkI : IntegrableOn k I) :
    ‖x * (∫ s in I, g s) - ∫ s in I, k s‖ₑ ≤ ∫⁻ s in I, ‖x - f s‖ₑ * ‖g s‖ₑ := by
  rw [← integral_const_mul, ← integral_sub (hg.const_mul x) hkI]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun s => ?_))
  rw [hk s, ← enorm_mul, sub_mul]

end Alg

section Assembly

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0}

noncomputable def iA (a : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n i : ℕ) (ω : Ω) : ℝ :=
  ∫ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)), a s.toNNReal ω

noncomputable def icc (a : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in Set.Icc (0 : ℝ) t, a s.toNNReal ω

noncomputable def g1 (X b : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range n, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
    ‖X (tp t n i) ω - X s.toNNReal ω‖ₑ * ‖b s.toNNReal ω‖ₑ

noncomputable def r1 (X E K : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, (X (tp t n i) ω * (E (tp t n (i+1)) ω - E (tp t n i) ω) -
    (K (tp t n (i+1)) ω - K (tp t n i) ω))

noncomputable def sAB (a b : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, iA a t n i ω * iA b t n i ω

noncomputable def sAE (a E : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, iA a t n i ω * (E (tp t n (i+1)) ω - E (tp t n i) ω)

noncomputable def r3 (j j' : Fin d) (D E γ δ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, ((D (tp t n (i+1)) ω - D (tp t n i) ω) *
    (E (tp t n (i+1)) ω - E (tp t n i) ω) -
    (if j = j' then ∫ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
      γ s.toNNReal ω * δ s.toNNReal ω else 0))

noncomputable def errF (X Y a b : ℝ≥0 → Ω → ℝ) (γ δ JX JY K1 K2 : Fin d → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  g1 X b t n ω + g1 Y a t n ω + ∑ j, ‖r1 X (JY j) (K1 j) t n ω‖ₑ +
    ∑ j, ‖r1 Y (JX j) (K2 j) t n ω‖ₑ + ‖sAB a b t n ω‖ₑ + ∑ j, ‖sAE a (JY j) t n ω‖ₑ +
    ∑ j, ‖sAE b (JX j) t n ω‖ₑ + ∑ j, ∑ j', ‖r3 j j' (JX j) (JY j') (γ j) (δ j') t n ω‖ₑ

noncomputable def Uf (X Y : ℝ≥0 → Ω → ℝ) (X0 Y0 : Ω → ℝ) (a b : ℝ≥0 → Ω → ℝ)
    (γ δ K1 K2 : Fin d → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  X t ω * Y t ω - X0 ω * Y0 ω -
    icc (fun s ω => X s ω * b s ω + a s ω * Y s ω + ∑ j, γ j s ω * δ j s ω) t ω -
    ∑ j, (K1 j t ω + K2 j t ω)

theorem ioc_sub' {s t T : ℝ≥0} (ht : t ≤ T) : Set.Ioc (s : ℝ) t ⊆ Set.Icc 0 T :=
  fun _ hx => ⟨s.2.trans hx.1.le, hx.2.trans (by exact_mod_cast ht)⟩

theorem int_split (φ1 φ2 : ℝ≥0 → Ω → ℝ) (φ3 : Fin d → ℝ≥0 → Ω → ℝ) {t T : ℝ≥0} (ht : t ≤ T)
    {n : ℕ} (hn : n ≠ 0) (ω : Ω)
    (h1 : IntegrableOn (fun s : ℝ => φ1 s.toNNReal ω) (Set.Icc 0 T))
    (h2 : IntegrableOn (fun s : ℝ => φ2 s.toNNReal ω) (Set.Icc 0 T))
    (h3 : ∀ j, IntegrableOn (fun s : ℝ => φ3 j s.toNNReal ω) (Set.Icc 0 T)) :
    icc (fun s ω => φ1 s ω + φ2 s ω + ∑ j, φ3 j s ω) t ω =
      ∑ i ∈ Finset.range n, (iA φ1 t n i ω + iA φ2 t n i ω + ∑ j, iA (φ3 j) t n i ω) := by
  unfold icc iA
  have hI : IntegrableOn (fun s : ℝ => φ1 s.toNNReal ω + φ2 s.toNNReal ω +
      ∑ j, φ3 j s.toNNReal ω) (Set.Icc 0 T) :=
    (h1.add h2).add (integrable_finsetSum _ fun j _ => h3 j)
  have hsub0 : Set.Ioc (0:ℝ) t ⊆ Set.Icc 0 T :=
    fun s hs => ⟨hs.1.le, hs.2.trans (by exact_mod_cast ht)⟩
  have hs := isum_Ioc (fun s : ℝ => φ1 s.toNNReal ω + φ2 s.toNNReal ω + ∑ j, φ3 j s.toNNReal ω)
    (fun i => (tp t n i : ℝ)) (fun i k h => by exact_mod_cast tp_mono t n h) n
    (by simp only [tp_zero, tp_self t hn, NNReal.coe_zero]; exact hI.mono_set hsub0)
  simp only [tp_zero, tp_self t hn, NNReal.coe_zero] at hs
  rw [integral_Icc_eq_integral_Ioc, ← hs]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hIi : Set.Ioc (tp t n i : ℝ) (tp t n (i+1)) ⊆ Set.Icc 0 T :=
    ioc_sub' ((tp_le t hn (Nat.succ_le_of_lt (Finset.mem_range.1 hi))).trans ht)
  have i12 : IntegrableOn (fun s : ℝ => φ1 s.toNNReal ω + φ2 s.toNNReal ω)
      (Set.Ioc (tp t n i : ℝ) (tp t n (i+1))) := (h1.mono_set hIi).add (h2.mono_set hIi)
  have i3 : IntegrableOn (fun s : ℝ => ∑ j, φ3 j s.toNNReal ω)
      (Set.Ioc (tp t n i : ℝ) (tp t n (i+1))) :=
    integrable_finsetSum _ fun j _ => (h3 j).mono_set hIi
  rw [integral_add i12 i3, integral_add (h1.mono_set hIi) (h2.mono_set hIi),
    integral_finset_sum _ fun j _ => (h3 j).mono_set hIi]

theorem pw_bound {X Y a b : ℝ≥0 → Ω → ℝ} {X0 Y0 : Ω → ℝ}
    {γ δ JX JY K1 K2 : Fin d → ℝ≥0 → Ω → ℝ} {t T : ℝ≥0} (ht : t ≤ T) {n : ℕ} (hn : n ≠ 0)
    (ω : Ω)
    (hinX : ∀ i ∈ Finset.range n, X (tp t n (i+1)) ω - X (tp t n i) ω =
      iA a t n i ω + ∑ j, (JX j (tp t n (i+1)) ω - JX j (tp t n i) ω))
    (hinY : ∀ i ∈ Finset.range n, Y (tp t n (i+1)) ω - Y (tp t n i) ω =
      iA b t n i ω + ∑ j, (JY j (tp t n (i+1)) ω - JY j (tp t n i) ω))
    (hx0 : X 0 ω = X0 ω) (hy0 : Y 0 ω = Y0 ω) (hk1 : ∀ j, K1 j 0 ω = 0)
    (hk2 : ∀ j, K2 j 0 ω = 0)
    (haI : IntegrableOn (fun s : ℝ => a s.toNNReal ω) (Set.Icc 0 T))
    (hbI : IntegrableOn (fun s : ℝ => b s.toNNReal ω) (Set.Icc 0 T))
    (hXbI : IntegrableOn (fun s : ℝ => X s.toNNReal ω * b s.toNNReal ω) (Set.Icc 0 T))
    (haYI : IntegrableOn (fun s : ℝ => a s.toNNReal ω * Y s.toNNReal ω) (Set.Icc 0 T))
    (hγδI : ∀ j, IntegrableOn (fun s : ℝ => γ j s.toNNReal ω * δ j s.toNNReal ω)
      (Set.Icc 0 T)) :
    ‖Uf X Y X0 Y0 a b γ δ K1 K2 t ω‖ₑ ≤ errF X Y a b γ δ JX JY K1 K2 t n ω := by
  have hle : ∀ i ∈ Finset.range n, tp t n (i+1) ≤ T := fun i hi =>
    (tp_le t hn (Nat.succ_le_of_lt (Finset.mem_range.1 hi))).trans ht
  have hsub : ∀ i ∈ Finset.range n, Set.Ioc (tp t n i : ℝ) (tp t n (i+1)) ⊆ Set.Icc 0 T :=
    fun i hi => ioc_sub' (hle i hi)
  have hc : icc (fun s ω => X s ω * b s ω + a s ω * Y s ω + ∑ j, γ j s ω * δ j s ω) t ω =
      ∑ i ∈ Finset.range n, (iA (fun s ω => X s ω * b s ω) t n i ω +
        iA (fun s ω => a s ω * Y s ω) t n i ω +
        ∑ j, iA (fun s ω => γ j s ω * δ j s ω) t n i ω) :=
    int_split (fun s ω => X s ω * b s ω) (fun s ω => a s ω * Y s ω)
      (fun j s ω => γ j s ω * δ j s ω) ht hn ω hXbI haYI hγδI
  have hK : ∑ j, (K1 j t ω + K2 j t ω) = ∑ i ∈ Finset.range n, ∑ j,
      ((K1 j (tp t n (i+1)) ω - K1 j (tp t n i) ω) +
        (K2 j (tp t n (i+1)) ω - K2 j (tp t n i) ω)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : ∑ i ∈ Finset.range n, (K1 j (tp t n (i+1)) ω - K1 j (tp t n i) ω) =
        K1 j (tp t n n) ω - K1 j (tp t n 0) ω := Finset.sum_range_sub (fun i => K1 j (tp t n i) ω) n
    have e2 : ∑ i ∈ Finset.range n, (K2 j (tp t n (i+1)) ω - K2 j (tp t n i) ω) =
        K2 j (tp t n n) ω - K2 j (tp t n 0) ω := Finset.sum_range_sub (fun i => K2 j (tp t n i) ω) n
    rw [Finset.sum_add_distrib, e1, e2, tp_self t hn, tp_zero, hk1 j, hk2 j]; ring
  have hXn : X t ω = X (tp t n n) ω := by rw [tp_self t hn]
  have hYn : Y t ω = Y (tp t n n) ω := by rw [tp_self t hn]
  have hX0' : X0 ω = X (tp t n 0) ω := by rw [tp_zero, hx0]
  have hY0' : Y0 ω = Y (tp t n 0) ω := by rw [tp_zero, hy0]
  have hp := path_id (n := n) (fun i => X (tp t n i) ω) (fun i => Y (tp t n i) ω)
    (fun i => iA a t n i ω) (fun i => iA b t n i ω)
    (fun i => iA (fun s ω => X s ω * b s ω) t n i ω)
    (fun i => iA (fun s ω => a s ω * Y s ω) t n i ω)
    (fun i j => JX j (tp t n (i+1)) ω - JX j (tp t n i) ω)
    (fun i j => JY j (tp t n (i+1)) ω - JY j (tp t n i) ω)
    (fun i j => K1 j (tp t n (i+1)) ω - K1 j (tp t n i) ω)
    (fun i j => K2 j (tp t n (i+1)) ω - K2 j (tp t n i) ω)
    (fun i j j' => iA (fun s ω => γ j s ω * δ j' s ω) t n i ω) hinX hinY hc hK
  unfold Uf
  rw [hXn, hYn, hX0', hY0', hp]
  simp only [Finset.sum_add_distrib]
  unfold errF
  refine (enorm_add8 _ _ _ _ _ _ _ _).trans ?_
  gcongr ?_ + ?_ + ?_ + ?_ + ?_ + ?_ + ?_ + ?_
  · unfold g1
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    exact drift_err _ (fun s => X s.toNNReal ω) (fun s => b s.toNNReal ω)
      (fun s => X s.toNNReal ω * b s.toNNReal ω) _ (fun s => rfl) (hbI.mono_set (hsub i hi))
      (hXbI.mono_set (hsub i hi))
  · unfold g1
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    exact drift_err _ (fun s => Y s.toNNReal ω) (fun s => a s.toNNReal ω)
      (fun s => a s.toNNReal ω * Y s.toNNReal ω) _ (fun s => mul_comm _ _)
      (haI.mono_set (hsub i hi)) (haYI.mono_set (hsub i hi))
  · rw [Finset.sum_comm]; exact enorm_sum_le _ _
  · rw [Finset.sum_comm]; exact enorm_sum_le _ _
  · exact le_rfl
  · rw [Finset.sum_comm]; exact enorm_sum_le _ _
  · rw [Finset.sum_comm]; exact enorm_sum_le _ _
  · rw [Finset.sum_comm]
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Finset.sum_comm]; exact enorm_sum_le _ _

end Assembly

section Assembly2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0}

omit [IsProbabilityMeasure P] in
theorem sa_meas {𝓕 : Filtration ℝ≥0 mΩ} {E : ℝ≥0 → Ω → ℝ} (h : StronglyAdapted 𝓕 E)
    (r : ℝ≥0) : Measurable (E r) :=
  ((h r).mono (𝓕.le r)).measurable

theorem m_iA {𝓕 : Filtration ℝ≥0 mΩ} {φ : ℝ≥0 → Ω → ℝ} (hφ : IsStronglyProgressive 𝓕 φ)
    (t : ℝ≥0) (n i : ℕ) : Measurable (iA φ t n i) := by
  unfold iA; exact ((prog_sm hφ).integral_prod_left').measurable

theorem m_icc {𝓕 : Filtration ℝ≥0 mΩ} {φ : ℝ≥0 → Ω → ℝ} (hφ : IsStronglyProgressive 𝓕 φ)
    (t : ℝ≥0) : Measurable (icc φ t) := by
  unfold icc; exact ((prog_sm hφ).integral_prod_left').measurable

theorem m_g1 {𝓕 : Filtration ℝ≥0 mΩ} {X b : ℝ≥0 → Ω → ℝ} (hX : IsStronglyProgressive 𝓕 X)
    (hb : IsStronglyProgressive 𝓕 b) (t : ℝ≥0) (n : ℕ) : Measurable (g1 X b t n) := by
  unfold g1
  exact Finset.measurable_sum _ fun i _ =>
    ((meas_diff hX _).mul (prog_sm hb).measurable.enorm).lintegral_prod_left'

theorem m_r1 {𝓕 : Filtration ℝ≥0 mΩ} {X E K : ℝ≥0 → Ω → ℝ} (hX : IsStronglyProgressive 𝓕 X)
    (hE : StronglyAdapted 𝓕 E) (hK : StronglyAdapted 𝓕 K) (t : ℝ≥0) (n : ℕ) :
    Measurable (r1 X E K t n) := by
  unfold r1
  exact Finset.measurable_sum _ fun i _ =>
    ((sa_meas hX.stronglyAdapted _).mul ((sa_meas hE _).sub (sa_meas hE _))).sub
      ((sa_meas hK _).sub (sa_meas hK _))

theorem m_sAB {𝓕 : Filtration ℝ≥0 mΩ} {a b : ℝ≥0 → Ω → ℝ} (ha : IsStronglyProgressive 𝓕 a)
    (hb : IsStronglyProgressive 𝓕 b) (t : ℝ≥0) (n : ℕ) : Measurable (sAB a b t n) := by
  unfold sAB
  exact Finset.measurable_sum _ fun i _ => (m_iA ha t n i).mul (m_iA hb t n i)

theorem m_sAE {𝓕 : Filtration ℝ≥0 mΩ} {a E : ℝ≥0 → Ω → ℝ} (ha : IsStronglyProgressive 𝓕 a)
    (hE : StronglyAdapted 𝓕 E) (t : ℝ≥0) (n : ℕ) : Measurable (sAE a E t n) := by
  unfold sAE
  exact Finset.measurable_sum _ fun i _ =>
    (m_iA ha t n i).mul ((sa_meas hE _).sub (sa_meas hE _))

theorem m_r3 {𝓕 : Filtration ℝ≥0 mΩ} {D E γ δ : ℝ≥0 → Ω → ℝ} (hD : StronglyAdapted 𝓕 D)
    (hE : StronglyAdapted 𝓕 E) (hγ : IsStronglyProgressive 𝓕 γ)
    (hδ : IsStronglyProgressive 𝓕 δ) (j j' : Fin d) (t : ℝ≥0) (n : ℕ) :
    Measurable (r3 j j' D E γ δ t n) := by
  unfold r3
  refine Finset.measurable_sum _ fun i _ => ?_
  refine (((sa_meas hD _).sub (sa_meas hD _)).mul ((sa_meas hE _).sub (sa_meas hE _))).sub ?_
  by_cases h : j = j'
  · simp only [if_pos h]; exact m_iA (hγ.mul hδ) t n i
  · simp only [if_neg h]; exact measurable_const

theorem sum_lim {ι : Type*} (s : Finset ι) (F : ι → ℕ → Ω → ℝ≥0∞)
    (hm : ∀ j n, Measurable (F j n))
    (h : ∀ j, Tendsto (fun n => ∫⁻ ω, F j n ω ∂P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ ω, ∑ j ∈ s, F j n ω ∂P) atTop (𝓝 0) := by
  have e : ∀ n, ∫⁻ ω, ∑ j ∈ s, F j n ω ∂P = ∑ j ∈ s, ∫⁻ ω, F j n ω ∂P := fun n =>
    lintegral_finsetSum' _ fun j _ => (hm j n).aemeasurable
  rw [tendsto_congr e]
  have := tendsto_finset_sum s fun j _ => h j
  rwa [Finset.sum_const_zero] at this

theorem g1_lim {𝓕 : Filtration ℝ≥0 mΩ} {X b : ℝ≥0 → Ω → ℝ}
    (hX : IsStronglyProgressive 𝓕 X) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hinc : ∀ u r : ℝ≥0, u ≤ r → r ≤ T →
      ∫⁻ ω, ‖X r ω - X u ω‖ₑ ^ 4 ∂P ≤ C * ENNReal.ofReal (r - u))
    (hb : L2F 𝓕 P T b) {t : ℝ≥0} (ht : t ≤ T) (ht0 : 0 < t) :
    Tendsto (fun n => ∫⁻ ω, g1 X b t n ω ∂P) atTop (𝓝 0) := by
  have e : ∀ n, ∫⁻ ω, g1 X b t n ω ∂P = ∑ i ∈ Finset.range n, ∫⁻ ω,
      ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
        ‖X (tp t n i) ω - X s.toNNReal ω‖ₑ * ‖b s.toNNReal ω‖ₑ ∂volume ∂P := fun n => by
    unfold g1
    exact lintegral_finsetSum' _ fun i _ =>
      (((meas_diff hX _).mul (prog_sm hb.1).measurable.enorm).lintegral_prod_left').aemeasurable
  rw [tendsto_congr e]; exact riemann_drift hX hC hinc hb ht ht0

theorem err_lim (hB : IsStdBrownian P B) {X Y a b : ℝ≥0 → Ω → ℝ}
    {γ δ JX JY K1 K2 : Fin d → ℝ≥0 → Ω → ℝ}
    (hXp : IsStronglyProgressive (brownianFiltration hB) X)
    (hYp : IsStronglyProgressive (brownianFiltration hB) Y)
    (hX4 : MomBdd P T 4 X) (hY4 : MomBdd P T 4 Y)
    {CX : ℝ≥0∞} (hCX : CX ≠ ⊤) (hincX : ∀ u r : ℝ≥0, u ≤ r → r ≤ T →
      ∫⁻ ω, ‖X r ω - X u ω‖ₑ ^ 4 ∂P ≤ CX * ENNReal.ofReal (r - u))
    {CY : ℝ≥0∞} (hCY : CY ≠ ⊤) (hincY : ∀ u r : ℝ≥0, u ≤ r → r ≤ T →
      ∫⁻ ω, ‖Y r ω - Y u ω‖ₑ ^ 4 ∂P ≤ CY * ENNReal.ofReal (r - u))
    (ha2 : L2F (brownianFiltration hB) P T a) (hb2 : L2F (brownianFiltration hB) P T b)
    (hγ : ∀ j, LmF (brownianFiltration hB) P T 4 (γ j))
    (hδ : ∀ j, LmF (brownianFiltration hB) P T 4 (δ j))
    (hJX : ∀ j, IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) (γ j) (JX j))
    (hJY : ∀ j, IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) (δ j) (JY j))
    (hK1 : ∀ j, IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j)
      (fun s ω => X s ω * δ j s ω) (K1 j))
    (hK2 : ∀ j, IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j)
      (fun s ω => Y s ω * γ j s ω) (K2 j))
    {t : ℝ≥0} (ht : t ≤ T) (ht0 : 0 < t) :
    Tendsto (fun n => ∫⁻ ω, errF X Y a b γ δ JX JY K1 K2 t n ω ∂P) atTop (𝓝 0) := by
  have M2 : ∀ n, AEMeasurable (fun ω => g1 Y a t n ω) P := fun n =>
    (m_g1 hYp ha2.1 t n).aemeasurable
  have M3 : ∀ n, AEMeasurable (fun ω => ∑ j, ‖r1 X (JY j) (K1 j) t n ω‖ₑ) P := fun n =>
    (Finset.measurable_sum _ fun j _ => (m_r1 hXp (hJY j).2.1 (hK1 j).2.1 t n).enorm).aemeasurable
  have M4 : ∀ n, AEMeasurable (fun ω => ∑ j, ‖r1 Y (JX j) (K2 j) t n ω‖ₑ) P := fun n =>
    (Finset.measurable_sum _ fun j _ => (m_r1 hYp (hJX j).2.1 (hK2 j).2.1 t n).enorm).aemeasurable
  have M5 : ∀ n, AEMeasurable (fun ω => ‖sAB a b t n ω‖ₑ) P := fun n =>
    (m_sAB ha2.1 hb2.1 t n).enorm.aemeasurable
  have M6 : ∀ n, AEMeasurable (fun ω => ∑ j, ‖sAE a (JY j) t n ω‖ₑ) P := fun n =>
    (Finset.measurable_sum _ fun j _ => (m_sAE ha2.1 (hJY j).2.1 t n).enorm).aemeasurable
  have M7 : ∀ n, AEMeasurable (fun ω => ∑ j, ‖sAE b (JX j) t n ω‖ₑ) P := fun n =>
    (Finset.measurable_sum _ fun j _ => (m_sAE hb2.1 (hJX j).2.1 t n).enorm).aemeasurable
  have m8 : ∀ j j' n, Measurable (fun ω => ‖r3 j j' (JX j) (JY j') (γ j) (δ j') t n ω‖ₑ) :=
    fun j j' n => (m_r3 (hJX j).2.1 (hJY j').2.1 (hγ j).1 (hδ j').1 j j' t n).enorm
  have M8 : ∀ n, AEMeasurable (fun ω => ∑ j, ∑ j',
      ‖r3 j j' (JX j) (JY j') (γ j) (δ j') t n ω‖ₑ) P := fun n =>
    (Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun j' _ => m8 j j' n).aemeasurable
  have hsplit : ∀ n, ∫⁻ ω, errF X Y a b γ δ JX JY K1 K2 t n ω ∂P =
      (∫⁻ ω, g1 X b t n ω ∂P) + (∫⁻ ω, g1 Y a t n ω ∂P) +
      (∫⁻ ω, ∑ j, ‖r1 X (JY j) (K1 j) t n ω‖ₑ ∂P) +
      (∫⁻ ω, ∑ j, ‖r1 Y (JX j) (K2 j) t n ω‖ₑ ∂P) + (∫⁻ ω, ‖sAB a b t n ω‖ₑ ∂P) +
      (∫⁻ ω, ∑ j, ‖sAE a (JY j) t n ω‖ₑ ∂P) + (∫⁻ ω, ∑ j, ‖sAE b (JX j) t n ω‖ₑ ∂P) +
      (∫⁻ ω, ∑ j, ∑ j', ‖r3 j j' (JX j) (JY j') (γ j) (δ j') t n ω‖ₑ ∂P) := by
    intro n
    unfold errF
    rw [lintegral_add_right' _ (M8 n), lintegral_add_right' _ (M7 n),
      lintegral_add_right' _ (M6 n), lintegral_add_right' _ (M5 n),
      lintegral_add_right' _ (M4 n), lintegral_add_right' _ (M3 n),
      lintegral_add_right' _ (M2 n)]
  rw [tendsto_congr hsplit]
  have T1 := g1_lim hXp hCX hincX hb2 ht ht0
  have T2 := g1_lim hYp hCY hincY ha2 ht ht0
  have T3 : Tendsto (fun n => ∫⁻ ω, ∑ j, ‖r1 X (JY j) (K1 j) t n ω‖ₑ ∂P) atTop (𝓝 0) :=
    sum_lim _ (fun j n ω => ‖r1 X (JY j) (K1 j) t n ω‖ₑ)
      (fun j n => (m_r1 hXp (hJY j).2.1 (hK1 j).2.1 t n).enorm)
      (fun j => riemann_ito hB hXp hX4 hCX hincX (hJY j) (hδ j) (hK1 j) ht ht0)
  have T4 : Tendsto (fun n => ∫⁻ ω, ∑ j, ‖r1 Y (JX j) (K2 j) t n ω‖ₑ ∂P) atTop (𝓝 0) :=
    sum_lim _ (fun j n ω => ‖r1 Y (JX j) (K2 j) t n ω‖ₑ)
      (fun j n => (m_r1 hYp (hJX j).2.1 (hK2 j).2.1 t n).enorm)
      (fun j => riemann_ito hB hYp hY4 hCY hincY (hJX j) (hγ j) (hK2 j) ht ht0)
  have T5 : Tendsto (fun n => ∫⁻ ω, ‖sAB a b t n ω‖ₑ ∂P) atTop (𝓝 0) :=
    riem_small_AB ha2 hb2 ht
  have T6 : Tendsto (fun n => ∫⁻ ω, ∑ j, ‖sAE a (JY j) t n ω‖ₑ ∂P) atTop (𝓝 0) :=
    sum_lim _ (fun j n ω => ‖sAE a (JY j) t n ω‖ₑ)
      (fun j n => (m_sAE ha2.1 (hJY j).2.1 t n).enorm)
      (fun j => riem_small_AE hB ha2 (hJY j) ht ht0)
  have T7 : Tendsto (fun n => ∫⁻ ω, ∑ j, ‖sAE b (JX j) t n ω‖ₑ ∂P) atTop (𝓝 0) :=
    sum_lim _ (fun j n ω => ‖sAE b (JX j) t n ω‖ₑ)
      (fun j n => (m_sAE hb2.1 (hJX j).2.1 t n).enorm)
      (fun j => riem_small_AE hB hb2 (hJX j) ht ht0)
  have T8 : Tendsto (fun n => ∫⁻ ω, ∑ j, ∑ j',
      ‖r3 j j' (JX j) (JY j') (γ j) (δ j') t n ω‖ₑ ∂P) atTop (𝓝 0) :=
    sum_lim _ (fun j n ω => ∑ j', ‖r3 j j' (JX j) (JY j') (γ j) (δ j') t n ω‖ₑ)
      (fun j n => Finset.measurable_sum _ fun j' _ => m8 j j' n)
      (fun j => sum_lim _ (fun j' n ω => ‖r3 j j' (JX j) (JY j') (γ j) (δ j') t n ω‖ₑ)
        (fun j' n => m8 j j' n)
        (fun j' => riemann_bracket hB (hJX j) (hγ j) (hJY j') (hδ j') ht))
  have := ((((((T1.add T2).add T3).add T4).add T5).add T6).add T7).add T8
  simpa only [add_zero] using this

theorem prod_ae (hB : IsStdBrownian P B) {X Y : ℝ≥0 → Ω → ℝ} {X0 Y0 : Ω → ℝ}
    {a b : ℝ≥0 → Ω → ℝ} {γ δ JX JY K1 K2 : Fin d → ℝ≥0 → Ω → ℝ}
    (hXp : IsStronglyProgressive (brownianFiltration hB) X)
    (hYp : IsStronglyProgressive (brownianFiltration hB) Y)
    (hX4 : MomBdd P T 4 X) (hY4 : MomBdd P T 4 Y)
    {CX : ℝ≥0∞} (hCX : CX ≠ ⊤) (hincX : ∀ u r : ℝ≥0, u ≤ r → r ≤ T →
      ∫⁻ ω, ‖X r ω - X u ω‖ₑ ^ 4 ∂P ≤ CX * ENNReal.ofReal (r - u))
    {CY : ℝ≥0∞} (hCY : CY ≠ ⊤) (hincY : ∀ u r : ℝ≥0, u ≤ r → r ≤ T →
      ∫⁻ ω, ‖Y r ω - Y u ω‖ₑ ^ 4 ∂P ≤ CY * ENNReal.ofReal (r - u))
    (ha2 : L2F (brownianFiltration hB) P T a) (hb2 : L2F (brownianFiltration hB) P T b)
    (hγ : ∀ j, LmF (brownianFiltration hB) P T 4 (γ j))
    (hδ : ∀ j, LmF (brownianFiltration hB) P T 4 (δ j))
    (hJX : ∀ j, IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) (γ j) (JX j))
    (hJY : ∀ j, IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) (δ j) (JY j))
    (heqX : ∀ t ≤ T, ∀ᵐ ω ∂P,
      X t ω = X0 ω + (∫ s in Set.Icc (0 : ℝ) t, a s.toNNReal ω) + ∑ j, JX j t ω)
    (heqY : ∀ t ≤ T, ∀ᵐ ω ∂P,
      Y t ω = Y0 ω + (∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal ω) + ∑ j, JY j t ω)
    (hK1 : ∀ j, IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j)
      (fun s ω => X s ω * δ j s ω) (K1 j))
    (hK2 : ∀ j, IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j)
      (fun s ω => Y s ω * γ j s ω) (K2 j))
    (hXb : L2F (brownianFiltration hB) P T (fun s ω => X s ω * b s ω))
    (haY : L2F (brownianFiltration hB) P T (fun s ω => a s ω * Y s ω))
    (hγδ : ∀ j, L2F (brownianFiltration hB) P T (fun s ω => γ j s ω * δ j s ω))
    (hc : L2F (brownianFiltration hB) P T
      (fun s ω => X s ω * b s ω + a s ω * Y s ω + ∑ j, γ j s ω * δ j s ω))
    (hX0m : AEStronglyMeasurable X0 P) (hY0m : AEStronglyMeasurable Y0 P)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂P, X t ω * Y t ω = X0 ω * Y0 ω +
      icc (fun s ω => X s ω * b s ω + a s ω * Y s ω + ∑ j, γ j s ω * δ j s ω) t ω +
      ∑ j, (K1 j t ω + K2 j t ω) := by
  have hI0 : ∀ g : ℝ → ℝ, ∫ s in Set.Icc (0:ℝ) ((0:ℝ≥0):ℝ), g s = 0 :=
    fun g => setIntegral_measure_zero _ (by simp)
  have hX00 : ∀ᵐ ω ∂P, X 0 ω = X0 ω := by
    filter_upwards [heqX 0 zero_le, ae_all_iff.2 fun j => ito_zero_at_zero (hJX j)] with ω hω hJ
    rw [hω, hI0]; simp only [hJ, Pi.zero_apply, Finset.sum_const_zero, add_zero]
  have hY00 : ∀ᵐ ω ∂P, Y 0 ω = Y0 ω := by
    filter_upwards [heqY 0 zero_le, ae_all_iff.2 fun j => ito_zero_at_zero (hJY j)] with ω hω hJ
    rw [hω, hI0]; simp only [hJ, Pi.zero_apply, Finset.sum_const_zero, add_zero]
  have hk1 : ∀ᵐ ω ∂P, ∀ j, K1 j 0 ω = 0 := by
    filter_upwards [ae_all_iff.2 fun j => ito_zero_at_zero (hK1 j)] with ω h j
    simpa using h j
  have hk2 : ∀ᵐ ω ∂P, ∀ j, K2 j 0 ω = 0 := by
    filter_upwards [ae_all_iff.2 fun j => ito_zero_at_zero (hK2 j)] with ω h j
    simpa using h j
  rcases (zero_le : (0:ℝ≥0) ≤ t).eq_or_lt with h0 | ht0
  · subst h0
    filter_upwards [hX00, hY00, hk1, hk2] with ω hx hy h1 h2
    unfold icc; rw [hI0, hx, hy]; simp [h1, h2]
  suffices hU : ∀ᵐ ω ∂P, Uf X Y X0 Y0 a b γ δ K1 K2 t ω = 0 by
    filter_upwards [hU] with ω h
    unfold Uf at h; linarith
  have hUm : AEMeasurable (Uf X Y X0 Y0 a b γ δ K1 K2 t) P := by
    unfold Uf
    exact (((((sa_meas hXp.stronglyAdapted t).mul (sa_meas hYp.stronglyAdapted t)).aemeasurable.sub
      (hX0m.aemeasurable.mul hY0m.aemeasurable)).sub (m_icc hc.1 t).aemeasurable).sub
      (Finset.measurable_sum _ fun j _ =>
        (sa_meas (hK1 j).2.1 t).add (sa_meas (hK2 j).2.1 t)).aemeasurable)
  have hbound : ∀ n, n ≠ 0 → ∫⁻ ω, ‖Uf X Y X0 Y0 a b γ δ K1 K2 t ω‖ₑ ∂P ≤
      ∫⁻ ω, errF X Y a b γ δ JX JY K1 K2 t n ω ∂P := by
    intro n hn
    refine lintegral_mono_ae ?_
    have hle : ∀ i ∈ Finset.range n, tp t n (i+1) ≤ T := fun i hi =>
      (tp_le t hn (Nat.succ_le_of_lt (Finset.mem_range.1 hi))).trans ht
    filter_upwards [(eventually_all_finset _).2 fun i hi =>
        sm_incr ha2 heqX (tp_mono t n (Nat.le_succ i)) (hle i hi),
      (eventually_all_finset _).2 fun i hi =>
        sm_incr hb2 heqY (tp_mono t n (Nat.le_succ i)) (hle i hi),
      hX00, hY00, hk1, hk2, l2f_ae_intOn ha2, l2f_ae_intOn hb2, l2f_ae_intOn hXb,
      l2f_ae_intOn haY, ae_all_iff.2 fun j => l2f_ae_intOn (hγδ j)]
      with ω hiX hiY hx hy h1 h2 haI hbI hXbI haYI hγδI
    exact pw_bound ht hn ω hiX hiY hx hy h1 h2 haI hbI hXbI haYI hγδI
  have hlim := err_lim hB hXp hYp hX4 hY4 hCX hincX hCY hincY ha2 hb2 hγ hδ hJX hJY hK1 hK2 ht ht0
  have hle0 : ∫⁻ ω, ‖Uf X Y X0 Y0 a b γ δ K1 K2 t ω‖ₑ ∂P ≤ 0 :=
    ge_of_tendsto hlim (eventually_atTop.2 ⟨1, fun n hn => hbound n (by omega)⟩)
  have hz := (lintegral_eq_zero_iff' hUm.enorm).1 (le_antisymm hle0 zero_le)
  filter_upwards [hz] with ω hω
  simpa using hω

theorem l2f_mul {𝓕 : Filtration ℝ≥0 mΩ} {φ ψ : ℝ≥0 → Ω → ℝ} (hφ : LmF 𝓕 P T 4 φ)
    (hψ : LmF 𝓕 P T 4 ψ) : L2F 𝓕 P T (fun s ω => φ s ω * ψ s ω) := by
  have h1 : MemLp (fun q : ℝ × Ω => φ q.1.toNNReal q.2) 4 (ρ P T) := by
    have := lmf_memLp (m := 4) (by norm_num) hφ; simpa using this
  have h2 : MemLp (fun q : ℝ × Ω => ψ q.1.toNNReal q.2) 4 (ρ P T) := by
    have := lmf_memLp (m := 4) (by norm_num) hψ; simpa using this
  have h3 : MemLp (fun q : ℝ × Ω => φ q.1.toNNReal q.2 * ψ q.1.toNNReal q.2) 2 (ρ P T) :=
    h2.mul' h1
  have := lmf_of_memLp (m := 2) (by norm_num) (hφ.1.mul hψ.1) (by simpa using h3)
  exact this

theorem l2f_add {𝓕 : Filtration ℝ≥0 mΩ} {φ ψ : ℝ≥0 → Ω → ℝ} (hφ : L2F 𝓕 P T φ)
    (hψ : L2F 𝓕 P T ψ) : L2F 𝓕 P T (fun s ω => φ s ω + ψ s ω) :=
  lmf_of_memLp (m := 2) (by norm_num) (hφ.1.add hψ.1)
    ((lmf_memLp (m := 2) (by norm_num) hφ).add (lmf_memLp (m := 2) (by norm_num) hψ))

theorem l2f_sum {𝓕 : Filtration ℝ≥0 mΩ} {ι : Type*} (s : Finset ι) {φ : ι → ℝ≥0 → Ω → ℝ}
    (hφ : ∀ i, L2F 𝓕 P T (φ i)) : L2F 𝓕 P T (fun t ω => ∑ i ∈ s, φ i t ω) :=
  lmf_of_memLp (m := 2) (by norm_num) (IsStronglyProgressive.finsetSum fun i _ => (hφ i).1)
    (memLp_finsetSum s fun i _ => lmf_memLp (m := 2) (by norm_num) (hφ i))

end Assembly2

section Det

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0}

theorem det_prog {𝓕 : Filtration ℝ≥0 mΩ} (f : ℝ → ℝ) (hf : Measurable f) :
    IsStronglyProgressive 𝓕 (fun (s : ℝ≥0) (_ : Ω) => f s) := fun _ =>
  (hf.comp ((measurable_subtype_coe.comp measurable_fst).coe_nnreal_real)).stronglyMeasurable

theorem lip_of_deriv {φ φ' : ℝ → ℝ} (hφ : ∀ s, HasDerivAt φ (φ' s) s) (hφ' : Continuous φ')
    (T : ℝ≥0) : ∃ L : ℝ, 0 ≤ L ∧
      ∀ x ∈ Set.Icc (0:ℝ) T, ∀ y ∈ Set.Icc (0:ℝ) T, |φ y - φ x| ≤ L * |y - x| := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    hφ'.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x hx y hy => ?_⟩
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ) (f' := φ') (C := max M 0)
    (fun z _ => (hφ z).hasDerivWithinAt) (fun z hz => (hM z hz).trans (le_max_left M 0))
    (convex_Icc 0 (T:ℝ)) hx hy
  simpa [Real.norm_eq_abs] using this

theorem grid_lip {φ : ℝ → ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ Set.Icc (0:ℝ) T, ∀ y ∈ Set.Icc (0:ℝ) T, |φ y - φ x| ≤ L * |y - x|)
    {t : ℝ≥0} (ht : t ≤ T) {n i : ℕ} (hn : n ≠ 0) (hi : i < n) {s : ℝ}
    (hs : s ∈ Set.Ioc (tp t n i : ℝ) (tp t n (i+1))) :
    ‖φ (tp t n (i+1)) - φ (s.toNNReal : ℝ)‖ₑ ≤ ENNReal.ofReal (L * (t / n)) := by
  have hs0 : 0 ≤ s := le_trans (tp t n i).2 hs.1.le
  have hr : ((tp t n (i+1) : ℝ≥0) : ℝ) ≤ T := by
    exact_mod_cast (tp_le t hn (Nat.succ_le_of_lt hi)).trans ht
  rw [Real.coe_toNNReal _ hs0, Real.enorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ((hL s ⟨hs0, hs.2.trans hr⟩ (tp t n (i+1) : ℝ) ⟨NNReal.coe_nonneg _, hr⟩).trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ hL0
  have h1 : (tp t n i : ℝ) < s := hs.1
  have h2 : s ≤ (tp t n (i+1) : ℝ) := hs.2
  rw [abs_of_nonneg (by linarith), ← tp_sub t hn i]
  linarith

theorem l2f_dmul {𝓕 : Filtration ℝ≥0 mΩ} (f : ℝ → ℝ) (hf : Continuous f) {ψ : ℝ≥0 → Ω → ℝ}
    (hψ : L2F 𝓕 P T ψ) : L2F 𝓕 P T (fun s ω => f s * ψ s ω) := by
  refine ⟨(det_prog f hf.measurable).mul hψ.1, ?_⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    hf.continuousOn
  calc ∫⁻ ω, ∫⁻ s in Set.Icc (0:ℝ) T, ‖f (s.toNNReal : ℝ) * ψ s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P
      ≤ ∫⁻ ω, ∫⁻ s in Set.Icc (0:ℝ) T, ENNReal.ofReal M ^ 2 * ‖ψ s.toNNReal ω‖ₑ ^ 2
          ∂volume ∂P := by
        refine lintegral_mono fun ω => setLIntegral_mono' measurableSet_Icc fun s hs => ?_
        rw [enorm_mul, mul_pow]
        gcongr
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal (hM _ ?_)
        rw [Real.coe_toNNReal _ hs.1]; exact hs
    _ = ENNReal.ofReal M ^ 2 * ∫⁻ ω, ∫⁻ s in Set.Icc (0:ℝ) T, ‖ψ s.toNNReal ω‖ₑ ^ 2
          ∂volume ∂P := by
        have hin : ∀ ω, ∫⁻ s in Set.Icc (0:ℝ) T, ENNReal.ofReal M ^ 2 * ‖ψ s.toNNReal ω‖ₑ ^ 2 =
            ENNReal.ofReal M ^ 2 * ∫⁻ s in Set.Icc (0:ℝ) T, ‖ψ s.toNNReal ω‖ₑ ^ 2 :=
          fun ω => lintegral_const_mul' _ _ (by simp)
        simp_rw [hin]; exact lintegral_const_mul' _ _ (by simp)
    _ < ⊤ := ENNReal.mul_lt_top (by simp) hψ.2

noncomputable def e1f (φ : ℝ → ℝ) (a : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range n, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
    ‖φ (tp t n (i+1)) - φ (s.toNNReal : ℝ)‖ₑ * ‖a s.toNNReal ω‖ₑ

noncomputable def dφ (φ : ℝ → ℝ) (J K : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n i : ℕ) (ω : Ω) : ℝ :=
  φ (tp t n (i+1)) * (J (tp t n (i+1)) ω - J (tp t n i) ω) - (K (tp t n (i+1)) ω - K (tp t n i) ω)

noncomputable def errG (φ φ' : ℝ → ℝ) (X a : ℝ≥0 → Ω → ℝ) (J K : Fin d → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  e1f φ a t n ω + g1 X (fun s _ => φ' s) t n ω +
    ∑ j, ∑ i ∈ Finset.range n, ‖dφ φ (J j) (K j) t n i ω‖ₑ

noncomputable def Ug (φ φ' : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (X0 : Ω → ℝ) (a : ℝ≥0 → Ω → ℝ)
    (K : Fin d → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  φ t * X t ω - φ 0 * X0 ω - icc (fun s ω => φ' s * X s ω + φ s * a s ω) t ω - ∑ j, K j t ω

noncomputable def Wd (a : ℝ≥0 → Ω → ℝ) (γ : Fin d → ℝ≥0 → Ω → ℝ) (P : Measure Ω) (T u r : ℝ≥0) :
    ℝ≥0∞ :=
  2 ^ 2 * (ENNReal.ofReal T * ∫⁻ ω, ∫⁻ s in Set.Ioc (u:ℝ) r, ‖a s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P +
    2 ^ (2 * d) * ∑ j, ∫⁻ ω, ∫⁻ s in Set.Ioc (u:ℝ) r, ‖γ j s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P)

theorem e1_lim {𝓕 : Filtration ℝ≥0 mΩ} {φ : ℝ → ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ Set.Icc (0:ℝ) T, ∀ y ∈ Set.Icc (0:ℝ) T, |φ y - φ x| ≤ L * |y - x|)
    {a : ℝ≥0 → Ω → ℝ} (ha : L2F 𝓕 P T a) {t : ℝ≥0} (ht : t ≤ T) :
    Tendsto (fun n => ∫⁻ ω, e1f φ a t n ω ∂P) atTop (𝓝 0) := by
  set Ka := ∫⁻ ω, ∫⁻ s in Set.Icc (0:ℝ) T, ‖a s.toNNReal ω‖ₑ ∂volume ∂P with hKadef
  have hKa : Ka ≠ ⊤ := by
    have h1 : ∀ x : ℝ≥0∞, x ≤ x ^ 2 + 1 := fun x => by
      rcases le_total x 1 with h | h
      · exact h.trans le_add_self
      · calc x = x * 1 := (mul_one x).symm
          _ ≤ x * x := by gcongr
          _ = x ^ 2 := (sq x).symm
          _ ≤ x ^ 2 + 1 := le_self_add
    refine ne_top_of_le_ne_top (b := ∫⁻ ω, ((∫⁻ s in Set.Icc (0:ℝ) T, ‖a s.toNNReal ω‖ₑ ^ 2) +
      ENNReal.ofReal T) ∂P) ?_ ?_
    · rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      exact ENNReal.add_ne_top.2 ⟨ha.2.ne, ENNReal.ofReal_ne_top⟩
    · refine lintegral_mono fun ω => ?_
      calc ∫⁻ s in Set.Icc (0:ℝ) T, ‖a s.toNNReal ω‖ₑ
          ≤ ∫⁻ s in Set.Icc (0:ℝ) T, (‖a s.toNNReal ω‖ₑ ^ 2 + 1) := lintegral_mono fun s => h1 _
        _ = _ := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Icc,
            one_mul, sub_zero]
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (L * (t / n)) * Ka) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal ((tendsto_const_div_atTop_nhds_zero_nat (t:ℝ)).const_mul L)
    rw [mul_zero, ENNReal.ofReal_zero] at h
    simpa using ENNReal.Tendsto.mul_const h (Or.inr hKa)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := by omega
  rw [hKadef, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  have hm : Measurable (fun s : ℝ => ‖a s.toNNReal ω‖ₑ) := (prog_section ha.1 ω).measurable.enorm
  have hl := lsum_Ioc (fun s : ℝ => ‖a s.toNNReal ω‖ₑ) (fun i => (tp t n i : ℝ))
    (fun i k h => by exact_mod_cast tp_mono t n h) n
  simp only [tp_zero, tp_self t hn0, NNReal.coe_zero] at hl
  unfold e1f
  calc ∑ i ∈ Finset.range n, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
        ‖φ (tp t n (i+1)) - φ (s.toNNReal : ℝ)‖ₑ * ‖a s.toNNReal ω‖ₑ
      ≤ ∑ i ∈ Finset.range n, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
        ENNReal.ofReal (L * (t / n)) * ‖a s.toNNReal ω‖ₑ :=
        Finset.sum_le_sum fun i hi => setLIntegral_mono' measurableSet_Ioc fun s hs => by
          gcongr; exact grid_lip hL0 hL ht hn0 (Finset.mem_range.1 hi) hs
    _ = ENNReal.ofReal (L * (t / n)) * ∫⁻ s in Set.Ioc (0:ℝ) t, ‖a s.toNNReal ω‖ₑ := by
        simp_rw [lintegral_const_mul _ hm]
        rw [← Finset.mul_sum, hl]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (lintegral_mono_set ?_) zero_le
        exact fun s hs => ⟨hs.1.le, hs.2.trans (by exact_mod_cast ht)⟩

theorem m_dφ {𝓕 : Filtration ℝ≥0 mΩ} (φ : ℝ → ℝ) {J K : ℝ≥0 → Ω → ℝ}
    (hJ : StronglyAdapted 𝓕 J) (hK : StronglyAdapted 𝓕 K) (t : ℝ≥0) (n i : ℕ) :
    Measurable (dφ φ J K t n i) := by
  unfold dφ
  exact (measurable_const.mul ((sa_meas hJ _).sub (sa_meas hJ _))).sub
    ((sa_meas hK _).sub (sa_meas hK _))

theorem e3_lim (hB : IsStdBrownian P B) {j : Fin d} {φ : ℝ → ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ Set.Icc (0:ℝ) T, ∀ y ∈ Set.Icc (0:ℝ) T, |φ y - φ x| ≤ L * |y - x|)
    {γ J K : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) γ J)
    (hK : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j)
      (fun s ω => φ s * γ s ω) K)
    {t : ℝ≥0} (ht : t ≤ T) (ht0 : 0 < t) :
    Tendsto (fun n => ∫⁻ ω, ∑ i ∈ Finset.range n, ‖dφ φ J K t n i ω‖ₑ ∂P) atTop (𝓝 0) := by
  set Q := ∫⁻ ω, ∫⁻ s in Set.Icc (0:ℝ) T, ‖γ s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P with hQdef
  have hQ : Q ≠ ⊤ := hJ.1.2.ne
  have hγm : Measurable (fun q : ℝ × Ω => ‖γ q.1.toNNReal q.2‖ₑ ^ 2) :=
    (prog_sm hJ.1.1).enorm.pow_const _
  set e : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (Real.sqrt (Real.sqrt ((t:ℝ) / n))) with he_def
  have he : Tendsto e atTop (𝓝 0) := tend_e4 t
  have hlim : Tendsto (fun n => e n ^ 2 * (ENNReal.ofReal L ^ 2 * Q + ENNReal.ofReal t)) atTop
      (𝓝 0) := by
    have h2 : Tendsto (fun n => e n ^ 2) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.pow (n := 2) he; rw [zero_pow two_ne_zero] at h; exact h
    have := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal L ^ 2 * Q + ENNReal.ofReal t) h2
      (Or.inr (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hQ, ENNReal.ofReal_ne_top⟩))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := by omega
  obtain ⟨he0, het, he4⟩ := e4_props t ht0 hn0
  set E := e n ^ 6 with hE
  have hE0 : E ≠ 0 := pow_ne_zero 6 he0
  have hEt : E ≠ ⊤ := ENNReal.pow_ne_top het
  have hle : ∀ i ∈ Finset.range n, tp t n (i+1) ≤ T := fun i hi =>
    (tp_le t hn0 (Nat.succ_le_of_lt (Finset.mem_range.1 hi))).trans ht
  have hDm : ∀ i, Measurable (fun ω => ‖dφ φ J K t n i ω‖ₑ) := fun i =>
    (m_dφ φ hJ.2.1 hK.2.1 t n i).enorm
  have hcb : ENNReal.ofReal (L * (t / n)) ^ 2 = ENNReal.ofReal L ^ 2 * e n ^ 8 := by
    rw [ENNReal.ofReal_mul hL0, mul_pow, show (8:ℕ) = 4 * 2 from rfl, pow_mul, he4]
  have key : ∀ i ∈ Finset.range n, ∫⁻ ω, ‖dφ φ J K t n i ω‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal L ^ 2 * e n ^ 8 *
        ∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)), ‖γ s.toNNReal ω‖ₑ ^ 2
          ∂volume ∂P := by
    intro i hi
    have h3 := prodRule_itoAdd hB (ito_smul hJ (φ (tp t n (i+1)))) (ito_smul hK (-1))
    have hinc := ito_inc2 hB h3 (tp_mono t n (Nat.le_succ i)) (hle i hi)
    calc ∫⁻ ω, ‖dφ φ J K t n i ω‖ₑ ^ 2 ∂P
        = ∫⁻ ω, ‖(φ (tp t n (i+1)) * J (tp t n (i+1)) ω + -1 * K (tp t n (i+1)) ω) -
            (φ (tp t n (i+1)) * J (tp t n i) ω + -1 * K (tp t n i) ω)‖ₑ ^ 2 ∂P := by
          refine lintegral_congr fun ω => ?_
          unfold dφ; congr 2; ring
      _ ≤ ∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
            ‖φ (tp t n (i+1)) * γ s.toNNReal ω + -1 * (φ (s.toNNReal : ℝ) * γ s.toNNReal ω)‖ₑ ^ 2
              ∂volume ∂P := hinc
      _ ≤ ∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
            ENNReal.ofReal (L * (t / n)) ^ 2 * ‖γ s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P := by
          refine lintegral_mono fun ω => setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
          have e1 : φ (tp t n (i+1)) * γ s.toNNReal ω + -1 * (φ (s.toNNReal : ℝ) * γ s.toNNReal ω)
              = (φ (tp t n (i+1)) - φ (s.toNNReal : ℝ)) * γ s.toNNReal ω := by ring
          rw [e1, enorm_mul, mul_pow]
          gcongr
          exact grid_lip hL0 hL ht hn0 (Finset.mem_range.1 hi) hs
      _ = _ := by
          have hin : ∀ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
              ENNReal.ofReal (L * (t / n)) ^ 2 * ‖γ s.toNNReal ω‖ₑ ^ 2 =
              ENNReal.ofReal (L * (t / n)) ^ 2 *
                ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)), ‖γ s.toNNReal ω‖ₑ ^ 2 :=
            fun ω => lintegral_const_mul' _ _ (by simp)
          simp_rw [hin]
          rw [lintegral_const_mul' _ _ (by simp), hcb]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn0
  calc ∫⁻ ω, ∑ i ∈ Finset.range n, ‖dφ φ J K t n i ω‖ₑ ∂P
      = ∑ i ∈ Finset.range n, ∫⁻ ω, ‖dφ φ J K t n i ω‖ₑ ∂P :=
        lintegral_finsetSum' _ fun i _ => (hDm i).aemeasurable
    _ ≤ ∑ i ∈ Finset.range n, (E⁻¹ * ∫⁻ ω, ‖dφ φ J K t n i ω‖ₑ ^ 2 ∂P + E) := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc ∫⁻ ω, ‖dφ φ J K t n i ω‖ₑ ∂P ≤ ∫⁻ ω, (E⁻¹ * ‖dφ φ J K t n i ω‖ₑ ^ 2 + E) ∂P :=
              lintegral_mono fun ω => by
                have := mul_le_split (‖dφ φ J K t n i ω‖ₑ) 1 E hE0 hEt
                simpa using this
          _ = _ := by
              rw [lintegral_add_right _ measurable_const,
                lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hE0), lintegral_const,
                measure_univ, mul_one]
    _ ≤ ∑ i ∈ Finset.range n, (E⁻¹ * (ENNReal.ofReal L ^ 2 * e n ^ 8 *
          ∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)), ‖γ s.toNNReal ω‖ₑ ^ 2
            ∂volume ∂P) + E) := by
        gcongr with i hi; exact key i hi
    _ = E⁻¹ * (ENNReal.ofReal L ^ 2 * e n ^ 8) * (∑ i ∈ Finset.range n,
          ∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)), ‖γ s.toNNReal ω‖ₑ ^ 2
            ∂volume ∂P) + n * E := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ E⁻¹ * (ENNReal.ofReal L ^ 2 * e n ^ 8) * Q + n * E := by
        gcongr; exact grid_Q (fun s ω => ‖γ s.toNNReal ω‖ₑ ^ 2) hγm ht hn0
    _ = e n ^ 2 * (ENNReal.ofReal L ^ 2 * Q + ENNReal.ofReal t) := by
        have h1 : E⁻¹ * (ENNReal.ofReal L ^ 2 * e n ^ 8) = ENNReal.ofReal L ^ 2 * e n ^ 2 := by
          rw [show e n ^ 8 = E * e n ^ 2 by rw [hE]; ring]
          calc E⁻¹ * (ENNReal.ofReal L ^ 2 * (E * e n ^ 2))
              = (E⁻¹ * E) * (ENNReal.ofReal L ^ 2 * e n ^ 2) := by ring
            _ = _ := by rw [ENNReal.inv_mul_cancel hE0 hEt, one_mul]
        have h2 : (n : ℝ≥0∞) * E = ENNReal.ofReal t * e n ^ 2 := by
          rw [show E = e n ^ 4 * e n ^ 2 by rw [hE]; ring, he4, ← mul_assoc]
          congr 1
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp
        rw [h1, h2]; ring

theorem grid_X2 {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} (hX : IsStronglyProgressive 𝓕 X)
    {W : ℝ≥0 → ℝ≥0 → ℝ≥0∞} (hinc : ∀ u r : ℝ≥0, u ≤ r → r ≤ T →
      ∫⁻ ω, ‖X r ω - X u ω‖ₑ ^ 2 ∂P ≤ W u r)
    (hWm : ∀ u r r' : ℝ≥0, r ≤ r' → W u r ≤ W u r')
    {t : ℝ≥0} (ht : t ≤ T) {n : ℕ} (hn : n ≠ 0) :
    ∑ i ∈ Finset.range n, ∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
      ‖X (tp t n i) ω - X s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P ≤
        ENNReal.ofReal (t / n) * ∑ i ∈ Finset.range n, W (tp t n i) (tp t n (i+1)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i hi => ?_)
  rw [lintegral_lintegral_swap (by
    exact (((meas_diff hX (tp t n i)).pow_const 2).comp measurable_swap).aemeasurable)]
  calc ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
        ∫⁻ ω, ‖X (tp t n i) ω - X s.toNNReal ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)), W (tp t n i) (tp t n (i+1)) := by
        refine setLIntegral_mono' measurableSet_Ioc (fun s hs => ?_)
        have hi' : i + 1 ≤ n := Finset.mem_range.1 hi
        have hs0 : 0 ≤ s := le_trans (tp t n i).2 hs.1.le
        have hsr : s.toNNReal ≤ tp t n (i+1) := by
          rw [Real.toNNReal_le_iff_le_coe]; exact hs.2
        have hsT : s.toNNReal ≤ T := hsr.trans ((tp_le t hn hi').trans ht)
        have hus : tp t n i ≤ s.toNNReal := by
          rw [Real.le_toNNReal_iff_coe_le hs0]; exact hs.1.le
        calc ∫⁻ ω, ‖X (tp t n i) ω - X s.toNNReal ω‖ₑ ^ 2 ∂P
            = ∫⁻ ω, ‖X s.toNNReal ω - X (tp t n i) ω‖ₑ ^ 2 ∂P := by simp_rw [enorm_sub_rev]
          _ ≤ W (tp t n i) s.toNNReal := hinc _ _ hus hsT
          _ ≤ _ := hWm _ _ _ hsr
    _ = ENNReal.ofReal (t / n) * W (tp t n i) (tp t n (i+1)) := by
        rw [setLIntegral_const, Real.volume_Ioc, tp_sub t hn i, mul_comm]

theorem g1_lim2 {𝓕 : Filtration ℝ≥0 mΩ} {X b : ℝ≥0 → Ω → ℝ}
    (hX : IsStronglyProgressive 𝓕 X) {W : ℝ≥0 → ℝ≥0 → ℝ≥0∞}
    (hinc : ∀ u r : ℝ≥0, u ≤ r → r ≤ T → ∫⁻ ω, ‖X r ω - X u ω‖ₑ ^ 2 ∂P ≤ W u r)
    (hWm : ∀ u r r' : ℝ≥0, r ≤ r' → W u r ≤ W u r') {t : ℝ≥0} {Wt : ℝ≥0∞} (hWt : Wt ≠ ⊤)
    (hWs : ∀ n : ℕ, n ≠ 0 → ∑ i ∈ Finset.range n, W (tp t n i) (tp t n (i+1)) ≤ Wt)
    (hb : L2F 𝓕 P T b) (ht : t ≤ T) (ht0 : 0 < t) :
    Tendsto (fun n => ∫⁻ ω, g1 X b t n ω ∂P) atTop (𝓝 0) := by
  set Kb := ∫⁻ ω, ∫⁻ s in Set.Icc (0:ℝ) T, ‖b s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P with hKb
  have hKb' : Kb ≠ ⊤ := hb.2.ne
  have hbm : Measurable (fun q : ℝ × Ω => ‖b q.1.toNNReal q.2‖ₑ ^ 2) :=
    (prog_sm hb.1).enorm.pow_const _
  set e : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (Real.sqrt (Real.sqrt ((t:ℝ) / n))) with he_def
  have he : Tendsto e atTop (𝓝 0) := tend_e4 t
  have he2 : Tendsto (fun n => e n ^ 2) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.pow (n := 2) he; rw [zero_pow two_ne_zero] at h; exact h
  have hlim : Tendsto (fun n => e n ^ 2 * (Wt + Kb)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const he2 (Or.inr (ENNReal.add_ne_top.2 ⟨hWt, hKb'⟩))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := by omega
  obtain ⟨he0, het, he4⟩ := e4_props t ht0 hn0
  set E := e n ^ 2 with hE
  have hE0 : E ≠ 0 := pow_ne_zero 2 he0
  have hEt : E ≠ ⊤ := ENNReal.pow_ne_top het
  have hinv : E⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hE0
  have hmI : ∀ i ∈ Finset.range n, AEMeasurable (fun ω =>
      ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
        ‖X (tp t n i) ω - X s.toNNReal ω‖ₑ * ‖b s.toNNReal ω‖ₑ) P := fun i _ =>
    (((meas_diff hX _).mul (prog_sm hb.1).measurable.enorm).lintegral_prod_left').aemeasurable
  unfold g1
  rw [lintegral_finsetSum' _ hmI]
  calc _ ≤ ∑ i ∈ Finset.range n, ∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
        (E⁻¹ * ‖X (tp t n i) ω - X s.toNNReal ω‖ₑ ^ 2 + 0 + E * ‖b s.toNNReal ω‖ₑ ^ 2)
          ∂volume ∂P := by
        refine Finset.sum_le_sum (fun i _ => lintegral_mono (fun ω => lintegral_mono
          (fun s => ?_)))
        rw [add_zero]; exact mul_le_split _ _ _ hE0 hEt
    _ = ∑ i ∈ Finset.range n, (E⁻¹ * (∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
          ‖X (tp t n i) ω - X s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P) +
          0 * volume (Set.Ioc (tp t n i : ℝ) (tp t n (i+1))) +
          E * ∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
            ‖b s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact lint2_split3 (fun s ω => ‖X (tp t n i) ω - X s.toNNReal ω‖ₑ ^ 2)
          (fun s ω => ‖b s.toNNReal ω‖ₑ ^ 2) ((meas_diff hX _).pow_const 2) hbm _ _ _ hinv hEt
    _ = E⁻¹ * (∑ i ∈ Finset.range n, ∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
          ‖X (tp t n i) ω - X s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P) +
          E * ∑ i ∈ Finset.range n, ∫⁻ ω, ∫⁻ s in Set.Ioc (tp t n i : ℝ) (tp t n (i+1)),
            ‖b s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P := by
        simp only [zero_mul, add_zero]
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ E⁻¹ * (ENNReal.ofReal (t / n) * Wt) + E * Kb := by
        gcongr
        · exact (grid_X2 hX hinc hWm ht hn0).trans (by gcongr; exact hWs n hn0)
        · exact grid_Q _ hbm ht hn0
    _ = E * (Wt + Kb) := by
        rw [← he4, show e n ^ 4 = E * E by rw [hE]; ring]
        calc E⁻¹ * (E * E * Wt) + E * Kb = (E⁻¹ * E) * (E * Wt) + E * Kb := by ring
          _ = _ := by rw [ENNReal.inv_mul_cancel hE0 hEt, one_mul, mul_add]

theorem enorm_add_sum_pow2 {d : ℕ} (x : ℝ) (y : Fin d → ℝ) :
    ‖x + ∑ j, y j‖ₑ ^ 2 ≤ 2 ^ 2 * (‖x‖ₑ ^ 2 + 2 ^ (2 * d) * ∑ j, ‖y j‖ₑ ^ 2) := by
  calc ‖x + ∑ j, y j‖ₑ ^ 2 ≤ (‖x‖ₑ + ∑ j, ‖y j‖ₑ) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          ((enorm_add_le _ _).trans (by gcongr; exact enorm_sum_le _ _)) 2
    _ ≤ 2 ^ 2 * (‖x‖ₑ ^ 2 + (∑ j, ‖y j‖ₑ) ^ 2) := add_pow_le' _ _ 2
    _ ≤ _ := by
        gcongr
        simpa using sum_pow_le (Finset.univ : Finset (Fin d)) (fun j => ‖y j‖ₑ) 2 (by norm_num)

theorem sm_inc2 (hB : IsStdBrownian P B) {X : ℝ≥0 → Ω → ℝ} {X0 : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ}
    {γ : Fin d → ℝ≥0 → Ω → ℝ} {J : Fin d → ℝ≥0 → Ω → ℝ}
    (ha : L2F (brownianFiltration hB) P T a)
    (hJ : ∀ j, IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) (γ j) (J j))
    (heq : ∀ t ≤ T, ∀ᵐ ω ∂P,
      X t ω = X0 ω + (∫ s in Set.Icc (0 : ℝ) t, a s.toNNReal ω) + ∑ j, J j t ω)
    {u r : ℝ≥0} (hur : u ≤ r) (hr : r ≤ T) :
    ∫⁻ ω, ‖X r ω - X u ω‖ₑ ^ 2 ∂P ≤ Wd a γ P T u r := by
  have hJm : ∀ j, Measurable (fun ω => ‖J j r ω - J j u ω‖ₑ ^ 2) := fun j =>
    ((sa_meas (hJ j).2.1 r).sub (sa_meas (hJ j).2.1 u)).enorm.pow_const _
  have hJsum : Measurable (fun ω => 2 ^ (2 * d) * ∑ j, ‖J j r ω - J j u ω‖ₑ ^ 2) :=
    (Finset.measurable_sum _ (fun j _ => hJm j)).const_mul _
  unfold Wd
  calc ∫⁻ ω, ‖X r ω - X u ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, 2 ^ 2 * (‖∫ s in Set.Ioc (u:ℝ) r, a s.toNNReal ω‖ₑ ^ 2 +
          2 ^ (2 * d) * ∑ j, ‖J j r ω - J j u ω‖ₑ ^ 2) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [sm_incr ha heq hur hr] with ω hω
        rw [hω]; exact enorm_add_sum_pow2 _ _
    _ = 2 ^ 2 * ((∫⁻ ω, ‖∫ s in Set.Ioc (u:ℝ) r, a s.toNNReal ω‖ₑ ^ 2 ∂P) +
          2 ^ (2 * d) * ∑ j, ∫⁻ ω, ‖J j r ω - J j u ω‖ₑ ^ 2 ∂P) := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_add_right _ hJsum,
          lintegral_const_mul' _ _ (by simp),
          lintegral_finsetSum' _ (fun j _ => (hJm j).aemeasurable)]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ => ito_inc2 hB (hJ j) hur hr) zero_le)) zero_le
        · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono (fun ω => ?_)
          calc ‖∫ s in Set.Ioc (u:ℝ) r, a s.toNNReal ω‖ₑ ^ 2
              ≤ (∫⁻ s in Set.Ioc (u:ℝ) r, ‖a s.toNNReal ω‖ₑ) ^ 2 :=
                pow_le_pow_left₀ (by positivity) (enorm_integral_le_lintegral_enorm _) 2
            _ ≤ volume (Set.Ioc (u:ℝ) r) * ∫⁻ s in Set.Ioc (u:ℝ) r, ‖a s.toNNReal ω‖ₑ ^ 2 := by
                have := lintegral_sq_le (μ := volume.restrict (Set.Ioc (u:ℝ) r))
                  (fun s => ‖a s.toNNReal ω‖ₑ) (prog_section ha.1 ω).aestronglyMeasurable.enorm
                rwa [Measure.restrict_apply_univ] at this
            _ ≤ ENNReal.ofReal T * ∫⁻ s in Set.Ioc (u:ℝ) r, ‖a s.toNNReal ω‖ₑ ^ 2 := by
                gcongr
                rw [Real.volume_Ioc]
                refine ENNReal.ofReal_le_ofReal ?_
                have h1 : (r:ℝ) ≤ T := hr
                have h2 : (0:ℝ) ≤ u := u.2
                linarith

theorem Wd_mono (a : ℝ≥0 → Ω → ℝ) (γ : Fin d → ℝ≥0 → Ω → ℝ) (P : Measure Ω) (T : ℝ≥0)
    (u r r' : ℝ≥0) (h : r ≤ r') : Wd a γ P T u r ≤ Wd a γ P T u r' := by
  have hs : Set.Ioc (u:ℝ) r ⊆ Set.Ioc (u:ℝ) r' := Set.Ioc_subset_Ioc le_rfl (by exact_mod_cast h)
  unfold Wd
  gcongr with j <;> first | exact hs | exact lintegral_mono fun ω => lintegral_mono_set hs |
    exact lintegral_mono_set hs

theorem Wd_sum {a : ℝ≥0 → Ω → ℝ} {γ : Fin d → ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (ha : L2F 𝓕 P T a) (hγ : ∀ j, L2F 𝓕 P T (γ j)) {t : ℝ≥0} (ht : t ≤ T) {n : ℕ}
    (hn : n ≠ 0) :
    ∑ i ∈ Finset.range n, Wd a γ P T (tp t n i) (tp t n (i+1)) ≤
      2 ^ 2 * (ENNReal.ofReal T * ∫⁻ ω, ∫⁻ s in Set.Icc (0:ℝ) T, ‖a s.toNNReal ω‖ₑ ^ 2
        ∂volume ∂P + 2 ^ (2 * d) * ∑ j, ∫⁻ ω, ∫⁻ s in Set.Icc (0:ℝ) T,
          ‖γ j s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P) := by
  unfold Wd
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_comm]
  gcongr with j
  · exact grid_Q (fun s ω => ‖a s.toNNReal ω‖ₑ ^ 2) ((prog_sm ha.1).enorm.pow_const _) ht hn
  · exact grid_Q (fun s ω => ‖γ j s.toNNReal ω‖ₑ ^ 2) ((prog_sm (hγ j).1).enorm.pow_const _) ht hn

theorem path_id2 {d n : ℕ} (X Φ A F Pa Px : ℕ → ℝ) (dx dk : ℕ → Fin d → ℝ) {C K : ℝ}
    (hX : ∀ i ∈ Finset.range n, X (i+1) - X i = A i + ∑ j, dx i j)
    (hΦ : ∀ i ∈ Finset.range n, Φ (i+1) - Φ i = F i)
    (hC : C = ∑ i ∈ Finset.range n, (Px i + Pa i))
    (hK : K = ∑ i ∈ Finset.range n, ∑ j, dk i j) :
    Φ n * X n - Φ 0 * X 0 - C - K =
    ∑ i ∈ Finset.range n, ((Φ (i+1) * A i - Pa i) + (X i * F i - Px i) +
      ∑ j, (Φ (i+1) * dx i j - dk i j)) := by
  subst hC hK
  have tele : Φ n * X n - Φ 0 * X 0 =
      ∑ i ∈ Finset.range n, (Φ (i+1) * X (i+1) - Φ i * X i) :=
    (Finset.sum_range_sub (fun i => Φ i * X i) n).symm
  rw [tele, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have e1 : X (i+1) = X i + (A i + ∑ j, dx i j) := by linarith [hX i hi]
  have e2 : Φ i = Φ (i+1) - F i := by linarith [hΦ i hi]
  rw [e1, e2]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem int_split2 (φ1 φ2 : ℝ≥0 → Ω → ℝ) {t T : ℝ≥0} (ht : t ≤ T) {n : ℕ} (hn : n ≠ 0)
    (ω : Ω) (h1 : IntegrableOn (fun s : ℝ => φ1 s.toNNReal ω) (Set.Icc 0 T))
    (h2 : IntegrableOn (fun s : ℝ => φ2 s.toNNReal ω) (Set.Icc 0 T)) :
    icc (fun s ω => φ1 s ω + φ2 s ω) t ω =
      ∑ i ∈ Finset.range n, (iA φ1 t n i ω + iA φ2 t n i ω) := by
  unfold icc iA
  have hI : IntegrableOn (fun s : ℝ => φ1 s.toNNReal ω + φ2 s.toNNReal ω) (Set.Icc 0 T) :=
    h1.add h2
  have hsub0 : Set.Ioc (0:ℝ) t ⊆ Set.Icc 0 T :=
    fun s hs => ⟨hs.1.le, hs.2.trans (by exact_mod_cast ht)⟩
  have hs := isum_Ioc (fun s : ℝ => φ1 s.toNNReal ω + φ2 s.toNNReal ω)
    (fun i => (tp t n i : ℝ)) (fun i k h => by exact_mod_cast tp_mono t n h) n
    (by simp only [tp_zero, tp_self t hn, NNReal.coe_zero]; exact hI.mono_set hsub0)
  simp only [tp_zero, tp_self t hn, NNReal.coe_zero] at hs
  rw [integral_Icc_eq_integral_Ioc, ← hs]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hIi : Set.Ioc (tp t n i : ℝ) (tp t n (i+1)) ⊆ Set.Icc 0 T :=
    ioc_sub' ((tp_le t hn (Nat.succ_le_of_lt (Finset.mem_range.1 hi))).trans ht)
  exact integral_add (h1.mono_set hIi) (h2.mono_set hIi)

theorem ftc_tp {φ φ' : ℝ → ℝ} (hφ : ∀ s, HasDerivAt φ (φ' s) s) (hφ' : Continuous φ')
    {u r : ℝ≥0} (hur : u ≤ r) :
    ∫ s in Set.Ioc (u:ℝ) r, φ' (s.toNNReal : ℝ) = φ r - φ u := by
  rw [setIntegral_congr_fun measurableSet_Ioc (g := φ') (fun s hs => by
      show φ' (s.toNNReal : ℝ) = φ' s
      rw [Real.coe_toNNReal _ (le_trans u.2 hs.1.le)]),
    ← intervalIntegral.integral_of_le (by exact_mod_cast hur),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hφ x) (hφ'.intervalIntegrable _ _)]

theorem pw_bound2 {φ φ' : ℝ → ℝ} {X a : ℝ≥0 → Ω → ℝ} {X0 : Ω → ℝ}
    {J K : Fin d → ℝ≥0 → Ω → ℝ} {t T : ℝ≥0} (ht : t ≤ T) {n : ℕ} (hn : n ≠ 0) (ω : Ω)
    (hinX : ∀ i ∈ Finset.range n, X (tp t n (i+1)) ω - X (tp t n i) ω =
      iA a t n i ω + ∑ j, (J j (tp t n (i+1)) ω - J j (tp t n i) ω))
    (hftc : ∀ i ∈ Finset.range n, φ (tp t n (i+1)) - φ (tp t n i) =
      iA (fun s _ => φ' s) t n i ω)
    (hx0 : X 0 ω = X0 ω) (hk : ∀ j, K j 0 ω = 0)
    (haI : IntegrableOn (fun s : ℝ => a s.toNNReal ω) (Set.Icc 0 T))
    (hφ'I : IntegrableOn (fun s : ℝ => φ' (s.toNNReal : ℝ)) (Set.Icc 0 T))
    (hφaI : IntegrableOn (fun s : ℝ => φ (s.toNNReal : ℝ) * a s.toNNReal ω) (Set.Icc 0 T))
    (hφ'XI : IntegrableOn (fun s : ℝ => φ' (s.toNNReal : ℝ) * X s.toNNReal ω) (Set.Icc 0 T)) :
    ‖Ug φ φ' X X0 a K t ω‖ₑ ≤ errG φ φ' X a J K t n ω := by
  have hle : ∀ i ∈ Finset.range n, tp t n (i+1) ≤ T := fun i hi =>
    (tp_le t hn (Nat.succ_le_of_lt (Finset.mem_range.1 hi))).trans ht
  have hsub : ∀ i ∈ Finset.range n, Set.Ioc (tp t n i : ℝ) (tp t n (i+1)) ⊆ Set.Icc 0 T :=
    fun i hi => ioc_sub' (hle i hi)
  have hc : icc (fun s ω => φ' s * X s ω + φ s * a s ω) t ω =
      ∑ i ∈ Finset.range n, (iA (fun s ω => φ' s * X s ω) t n i ω +
        iA (fun s ω => φ s * a s ω) t n i ω) :=
    int_split2 (fun s ω => φ' s * X s ω) (fun s ω => φ s * a s ω) ht hn ω hφ'XI hφaI
  have hK : ∑ j, K j t ω = ∑ i ∈ Finset.range n, ∑ j,
      (K j (tp t n (i+1)) ω - K j (tp t n i) ω) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : ∑ i ∈ Finset.range n, (K j (tp t n (i+1)) ω - K j (tp t n i) ω) =
        K j (tp t n n) ω - K j (tp t n 0) ω := Finset.sum_range_sub (fun i => K j (tp t n i) ω) n
    rw [e1, tp_self t hn, tp_zero, hk j, sub_zero]
  have hXn : φ t * X t ω = φ (tp t n n) * X (tp t n n) ω := by rw [tp_self t hn]
  have hX0' : φ 0 * X0 ω = φ (tp t n 0) * X (tp t n 0) ω := by
    rw [tp_zero, hx0, NNReal.coe_zero]
  have hp := path_id2 (n := n) (fun i => X (tp t n i) ω) (fun i => φ (tp t n i))
    (fun i => iA a t n i ω) (fun i => iA (fun s _ => φ' s) t n i ω)
    (fun i => iA (fun s ω => φ s * a s ω) t n i ω)
    (fun i => iA (fun s ω => φ' s * X s ω) t n i ω)
    (fun i j => J j (tp t n (i+1)) ω - J j (tp t n i) ω)
    (fun i j => K j (tp t n (i+1)) ω - K j (tp t n i) ω) hinX hftc hc hK
  unfold Ug
  rw [hXn, hX0', hp]
  simp only [Finset.sum_add_distrib]
  unfold errG
  refine (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · unfold e1f
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    exact drift_err _ (fun s => φ (s.toNNReal : ℝ)) (fun s => a s.toNNReal ω)
      (fun s => φ (s.toNNReal : ℝ) * a s.toNNReal ω) _ (fun s => rfl)
      (haI.mono_set (hsub i hi)) (hφaI.mono_set (hsub i hi))
  · unfold g1
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    exact drift_err _ (fun s => X s.toNNReal ω) (fun s => φ' (s.toNNReal : ℝ))
      (fun s => φ' (s.toNNReal : ℝ) * X s.toNNReal ω) _ (fun s => mul_comm _ _)
      (hφ'I.mono_set (hsub i hi)) (hφ'XI.mono_set (hsub i hi))
  · rw [Finset.sum_comm]
    exact (enorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => enorm_sum_le _ _)

end Det

section Det2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0}

theorem err_lim2 (hB : IsStdBrownian P B) {φ φ' : ℝ → ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ Set.Icc (0:ℝ) T, ∀ y ∈ Set.Icc (0:ℝ) T, |φ y - φ x| ≤ L * |y - x|)
    (hφ'c : Continuous φ') {X : ℝ≥0 → Ω → ℝ} {X0 : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ}
    {γ J K : Fin d → ℝ≥0 → Ω → ℝ}
    (hXp : IsStronglyProgressive (brownianFiltration hB) X)
    (ha2 : L2F (brownianFiltration hB) P T a)
    (hγ2 : ∀ j, L2F (brownianFiltration hB) P T (γ j))
    (hJ : ∀ j, IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) (γ j) (J j))
    (hK : ∀ j, IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j)
      (fun s ω => φ s * γ j s ω) (K j))
    (heqX : ∀ t ≤ T, ∀ᵐ ω ∂P,
      X t ω = X0 ω + (∫ s in Set.Icc (0 : ℝ) t, a s.toNNReal ω) + ∑ j, J j t ω)
    {t : ℝ≥0} (ht : t ≤ T) (ht0 : 0 < t) :
    Tendsto (fun n => ∫⁻ ω, errG φ φ' X a J K t n ω ∂P) atTop (𝓝 0) := by
  have hb : L2F (brownianFiltration hB) P T (fun s (_ : Ω) => φ' s) := by
    have h1 : L2F (brownianFiltration hB) P T (fun (_ : ℝ≥0) (_ : Ω) => (1:ℝ)) :=
      ⟨isStronglyProgressive_const _ 1, by simp⟩
    have := l2f_dmul φ' hφ'c h1
    simpa using this
  have hWt : (2:ℝ≥0∞) ^ 2 * (ENNReal.ofReal T * ∫⁻ ω, ∫⁻ s in Set.Icc (0:ℝ) T,
      ‖a s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P + 2 ^ (2 * d) * ∑ j, ∫⁻ ω, ∫⁻ s in Set.Icc (0:ℝ) T,
        ‖γ j s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha2.2.ne, ENNReal.mul_ne_top (by simp) ?_⟩)
    exact ENNReal.sum_ne_top.2 (fun j _ => (hγ2 j).2.ne)
  have T1 := e1_lim hL0 hL ha2 ht
  have T2 := g1_lim2 hXp (W := Wd a γ P T) (fun u r hur hr => sm_inc2 hB ha2 hJ heqX hur hr)
    (Wd_mono a γ P T) hWt (fun n hn => Wd_sum ha2 hγ2 ht hn) hb ht ht0
  have T3 : Tendsto (fun n => ∫⁻ ω, ∑ j, ∑ i ∈ Finset.range n,
      ‖dφ φ (J j) (K j) t n i ω‖ₑ ∂P) atTop (𝓝 0) :=
    sum_lim _ (fun j n ω => ∑ i ∈ Finset.range n, ‖dφ φ (J j) (K j) t n i ω‖ₑ)
      (fun j n => Finset.measurable_sum _ fun i _ => (m_dφ φ (hJ j).2.1 (hK j).2.1 t n i).enorm)
      (fun j => e3_lim hB hL0 hL (hJ j) (hK j) ht ht0)
  have M2 : ∀ n, AEMeasurable (fun ω => g1 X (fun s _ => φ' s) t n ω) P := fun n =>
    (m_g1 hXp hb.1 t n).aemeasurable
  have M3 : ∀ n, AEMeasurable (fun ω => ∑ j, ∑ i ∈ Finset.range n,
      ‖dφ φ (J j) (K j) t n i ω‖ₑ) P := fun n =>
    (Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun i _ =>
      (m_dφ φ (hJ j).2.1 (hK j).2.1 t n i).enorm).aemeasurable
  have hsplit : ∀ n, ∫⁻ ω, errG φ φ' X a J K t n ω ∂P =
      (∫⁻ ω, e1f φ a t n ω ∂P) + (∫⁻ ω, g1 X (fun s _ => φ' s) t n ω ∂P) +
      (∫⁻ ω, ∑ j, ∑ i ∈ Finset.range n, ‖dφ φ (J j) (K j) t n i ω‖ₑ ∂P) := by
    intro n
    unfold errG
    rw [lintegral_add_right' _ (M3 n), lintegral_add_right' _ (M2 n)]
  rw [tendsto_congr hsplit]
  simpa only [add_zero] using (T1.add T2).add T3

theorem det_ae (hB : IsStdBrownian P B) {φ φ' : ℝ → ℝ} (hφ : ∀ s, HasDerivAt φ (φ' s) s)
    (hφ'c : Continuous φ') {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ Set.Icc (0:ℝ) T, ∀ y ∈ Set.Icc (0:ℝ) T, |φ y - φ x| ≤ L * |y - x|)
    {X : ℝ≥0 → Ω → ℝ} {X0 : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ} {γ J K : Fin d → ℝ≥0 → Ω → ℝ}
    (hXp : IsStronglyProgressive (brownianFiltration hB) X)
    (ha2 : L2F (brownianFiltration hB) P T a)
    (hγ2 : ∀ j, L2F (brownianFiltration hB) P T (γ j))
    (hJ : ∀ j, IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) (γ j) (J j))
    (hK : ∀ j, IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j)
      (fun s ω => φ s * γ j s ω) (K j))
    (heqX : ∀ t ≤ T, ∀ᵐ ω ∂P,
      X t ω = X0 ω + (∫ s in Set.Icc (0 : ℝ) t, a s.toNNReal ω) + ∑ j, J j t ω)
    (hφ'X : L2F (brownianFiltration hB) P T (fun s ω => φ' s * X s ω))
    (hφa : L2F (brownianFiltration hB) P T (fun s ω => φ s * a s ω))
    (hc : L2F (brownianFiltration hB) P T (fun s ω => φ' s * X s ω + φ s * a s ω))
    (hX0m : AEStronglyMeasurable X0 P) {t : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂P, φ t * X t ω = φ 0 * X0 ω +
      icc (fun s ω => φ' s * X s ω + φ s * a s ω) t ω + ∑ j, K j t ω := by
  have hI0 : ∀ g : ℝ → ℝ, ∫ s in Set.Icc (0:ℝ) ((0:ℝ≥0):ℝ), g s = 0 :=
    fun g => setIntegral_measure_zero _ (by simp)
  have hX00 : ∀ᵐ ω ∂P, X 0 ω = X0 ω := by
    filter_upwards [heqX 0 zero_le, ae_all_iff.2 fun j => ito_zero_at_zero (hJ j)] with ω hω hJ0
    rw [hω, hI0]; simp only [hJ0, Pi.zero_apply, Finset.sum_const_zero, add_zero]
  have hk : ∀ᵐ ω ∂P, ∀ j, K j 0 ω = 0 := by
    filter_upwards [ae_all_iff.2 fun j => ito_zero_at_zero (hK j)] with ω h j
    simpa using h j
  rcases (zero_le : (0:ℝ≥0) ≤ t).eq_or_lt with h0 | ht0
  · subst h0
    filter_upwards [hX00, hk] with ω hx h1
    unfold icc; rw [hI0, hx]; simp [h1]
  suffices hU : ∀ᵐ ω ∂P, Ug φ φ' X X0 a K t ω = 0 by
    filter_upwards [hU] with ω h
    unfold Ug at h; linarith
  have hUm : AEMeasurable (Ug φ φ' X X0 a K t) P := by
    unfold Ug
    exact (((measurable_const.mul (sa_meas hXp.stronglyAdapted t)).aemeasurable.sub
      (aemeasurable_const.mul hX0m.aemeasurable)).sub (m_icc hc.1 t).aemeasurable).sub
      (Finset.measurable_sum _ fun j _ => sa_meas (hK j).2.1 t).aemeasurable
  have hφ'I : IntegrableOn (fun s : ℝ => φ' (s.toNNReal : ℝ)) (Set.Icc 0 T) :=
    (hφ'c.comp (NNReal.continuous_coe.comp continuous_real_toNNReal)).integrableOn_Icc
  have hbound : ∀ n, n ≠ 0 → ∫⁻ ω, ‖Ug φ φ' X X0 a K t ω‖ₑ ∂P ≤
      ∫⁻ ω, errG φ φ' X a J K t n ω ∂P := by
    intro n hn
    refine lintegral_mono_ae ?_
    have hle : ∀ i ∈ Finset.range n, tp t n (i+1) ≤ T := fun i hi =>
      (tp_le t hn (Nat.succ_le_of_lt (Finset.mem_range.1 hi))).trans ht
    filter_upwards [(eventually_all_finset _).2 fun i hi =>
        sm_incr ha2 heqX (tp_mono t n (Nat.le_succ i)) (hle i hi),
      hX00, hk, l2f_ae_intOn ha2, l2f_ae_intOn hφa, l2f_ae_intOn hφ'X]
      with ω hiX hx h1 haI hφaI hφ'XI
    refine pw_bound2 ht hn ω hiX (fun i _ => ?_) hx h1 haI hφ'I hφaI hφ'XI
    unfold iA; exact (ftc_tp hφ hφ'c (tp_mono t n (Nat.le_succ i))).symm
  have hlim := err_lim2 hB hL0 hL hφ'c hXp ha2 hγ2 hJ hK heqX ht ht0
  have hle0 : ∫⁻ ω, ‖Ug φ φ' X X0 a K t ω‖ₑ ∂P ≤ 0 :=
    ge_of_tendsto hlim (eventually_atTop.2 ⟨1, fun n hn => hbound n (by omega)⟩)
  have hz := (lintegral_eq_zero_iff' hUm.enorm).1 (le_antisymm hle0 zero_le)
  filter_upwards [hz] with ω hω
  simpa using hω

end Det2

end ProdRule

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0}
  {X Y : ℝ≥0 → Ω → ℝ} {X0 Y0 : Ω → ℝ} {a b : ℝ≥0 → Ω → ℝ} {γ δ : Fin d → ℝ≥0 → Ω → ℝ}

theorem semimart_mul (hB : IsStdBrownian P B)
    (hX : IsSemimart (brownianFiltration hB) P T B X X0 a γ)
    (hY : IsSemimart (brownianFiltration hB) P T B Y Y0 b δ)
    (hX0 : MemLp X0 4 P) (hY0 : MemLp Y0 4 P)
    (ha : LmF (brownianFiltration hB) P T 4 a) (hb : LmF (brownianFiltration hB) P T 4 b)
    (hγ : ∀ j, LmF (brownianFiltration hB) P T 4 (γ j))
    (hδ : ∀ j, LmF (brownianFiltration hB) P T 4 (δ j)) :
    IsSemimart (brownianFiltration hB) P T B (fun t ω => X t ω * Y t ω) (fun ω => X0 ω * Y0 ω)
      (fun s ω => X s ω * b s ω + a s ω * Y s ω + ∑ j, γ j s ω * δ j s ω)
      (fun j s ω => X s ω * δ j s ω + γ j s ω * Y s ω) := by
  have h04 : ((2 * 2 : ℕ) : ℝ≥0∞) = 4 := by norm_num
  have hX4 : MomBdd P T 4 X := semimart_moment hB hX 2 (by norm_num) (h04 ▸ hX0) ha hγ
  have hY4 : MomBdd P T 4 Y := semimart_moment hB hY 2 (by norm_num) (h04 ▸ hY0) hb hδ
  obtain ⟨hXp, -, ha2, -, JX, hJX, heqX⟩ := hX
  obtain ⟨hYp, -, hb2, -, JY, hJY, heqY⟩ := hY
  have hX4l : LmF (brownianFiltration hB) P T 4 X := ProdRule.momBdd_lmf hXp hX4
  have hY4l : LmF (brownianFiltration hB) P T 4 Y := ProdRule.momBdd_lmf hYp hY4
  obtain ⟨CX, hCX, hincX⟩ := ProdRule.sm_inc4 hB ha2 ha hγ hJX heqX
  obtain ⟨CY, hCY, hincY⟩ := ProdRule.sm_inc4 hB hb2 hb hδ hJY heqY
  have hXb := ProdRule.l2f_mul hX4l hb
  have haY := ProdRule.l2f_mul ha hY4l
  have hγδ : ∀ j, L2F (brownianFiltration hB) P T (fun s ω => γ j s ω * δ j s ω) :=
    fun j => ProdRule.l2f_mul (hγ j) (hδ j)
  have hXδ : ∀ j, L2F (brownianFiltration hB) P T (fun s ω => X s ω * δ j s ω) :=
    fun j => ProdRule.l2f_mul hX4l (hδ j)
  have hYγ : ∀ j, L2F (brownianFiltration hB) P T (fun s ω => Y s ω * γ j s ω) :=
    fun j => ProdRule.l2f_mul hY4l (hγ j)
  have hγY : ∀ j, L2F (brownianFiltration hB) P T (fun s ω => γ j s ω * Y s ω) :=
    fun j => ProdRule.l2f_mul (hγ j) hY4l
  choose K1 hK1 _ using fun j => ito_exists hB j (hXδ j)
  choose K2 hK2 _ using fun j => ito_exists hB j (hYγ j)
  have hc : L2F (brownianFiltration hB) P T
      (fun s ω => X s ω * b s ω + a s ω * Y s ω + ∑ j, γ j s ω * δ j s ω) :=
    ProdRule.l2f_add (ProdRule.l2f_add hXb haY) (ProdRule.l2f_sum Finset.univ hγδ)
  have hΓ : ∀ j, L2F (brownianFiltration hB) P T
      (fun s ω => X s ω * δ j s ω + γ j s ω * Y s ω) :=
    fun j => ProdRule.l2f_add (hXδ j) (hγY j)
  refine ⟨hXp.mul hYp, hY0.mul' hX0, hc, hΓ, fun j t ω => K1 j t ω + K2 j t ω,
    fun j => ?_, fun t ht => ?_⟩
  · have h := ProdRule.prodRule_itoAdd hB (hK1 j) (hK2 j)
    exact ito_congr_integrand h (hΓ j) (Eventually.of_forall fun q => by beta_reduce; ring)
  · exact ProdRule.prod_ae hB hXp hYp hX4 hY4 hCX hincX hCY hincY ha2 hb2 hγ hδ hJX hJY
      heqX heqY hK1 hK2 hXb haY hγδ hc hX0.1 hY0.1 ht

theorem semimart_det_mul (hB : IsStdBrownian P B)
    (hX : IsSemimart (brownianFiltration hB) P T B X X0 a γ) (φ φ' : ℝ → ℝ)
    (hφ : ∀ s, HasDerivAt φ (φ' s) s) (hφ' : Continuous φ') :
    IsSemimart (brownianFiltration hB) P T B (fun t ω => φ t * X t ω) (fun ω => φ 0 * X0 ω)
      (fun s ω => φ' s * X s ω + φ s * a s ω) (fun j s ω => φ s * γ j s ω) := by
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun s => (hφ s).continuousAt
  obtain ⟨L, hL0, hL⟩ := ProdRule.lip_of_deriv hφ hφ' T
  have hX2 : MomBdd P T 2 X := semimart_momBdd2 hB hX
  obtain ⟨hXp, hX0, ha2, hγ2, J, hJ, heqX⟩ := hX
  have hXl : L2F (brownianFiltration hB) P T X := ProdRule.momBdd_lmf hXp hX2
  have hφ'X := ProdRule.l2f_dmul φ' hφ' hXl
  have hφa := ProdRule.l2f_dmul φ hφc ha2
  have hφγ : ∀ j, L2F (brownianFiltration hB) P T (fun s ω => φ s * γ j s ω) :=
    fun j => ProdRule.l2f_dmul φ hφc (hγ2 j)
  choose K hK _ using fun j => ito_exists hB j (hφγ j)
  have hc := ProdRule.l2f_add hφ'X hφa
  refine ⟨(ProdRule.det_prog φ hφc.measurable).mul hXp, hX0.const_mul (φ 0), hc, hφγ, K, hK,
    fun t ht => ?_⟩
  exact ProdRule.det_ae hB hφ hφ' hL0 hL hXp ha2 hγ2 hJ hK heqX hφ'X hφa hc hX0.1 ht

end Peng1990.SMP
end

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0} {X Y : ℝ≥0 → Ω → ℝ} {X0 Y0 : Ω → ℝ} {a b : ℝ≥0 → Ω → ℝ}
  {γ δ : Fin d → ℝ≥0 → Ω → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B)
  (hX : Peng1990.SMP.IsSemimart (Peng1990.SMP.brownianFiltration hB) P T B X X0 a γ)
  (hY : Peng1990.SMP.IsSemimart (Peng1990.SMP.brownianFiltration hB) P T B Y Y0 b δ) (hX0 : MemLp X0 4 P)
  (hY0 : MemLp Y0 4 P) (ha : Peng1990.SMP.LmF (Peng1990.SMP.brownianFiltration hB) P T 4 a)
  (hb : Peng1990.SMP.LmF (Peng1990.SMP.brownianFiltration hB) P T 4 b)
  (hγ : ∀ (j : Fin d), Peng1990.SMP.LmF (Peng1990.SMP.brownianFiltration hB) P T 4 (γ j))
  (hδ : ∀ (j : Fin d), Peng1990.SMP.LmF (Peng1990.SMP.brownianFiltration hB) P T 4 (δ j)) :
    IsSemimart (brownianFiltration hB) P T B (fun t ω => X t ω * Y t ω) (fun ω => X0 ω * Y0 ω)
      (fun s ω => X s ω * b s ω + a s ω * Y s ω + ∑ j, γ j s ω * δ j s ω)
      (fun j s ω => X s ω * δ j s ω + γ j s ω * Y s ω) := by
  apply Peng1990.SMP.semimart_mul <;> assumption

