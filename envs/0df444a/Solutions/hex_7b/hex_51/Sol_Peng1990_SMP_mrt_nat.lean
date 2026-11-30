-- Prove2me | solution 1 for Peng1990.SMP.mrt_nat
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:30:12.311402+00:00
-- url     : https://prove2.me/submissions/91225ee8-473c-4158-ae83-ef3e78e3348c

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc
import Theorems.hex_4b.hex_e0.Thm_Peng1990_SMP_bm_increment_iIndep
import Theorems.hex_f7.hex_cd.Thm_Peng1990_SMP_bm_increment_law
import Theorems.hex_3f.hex_a8.Thm_Peng1990_SMP_bm_indep_increment
import Theorems.hex_b5.hex_75.Thm_Peng1990_SMP_bm_measurable_filtration
import Theorems.hex_5b.hex_2a.Thm_Peng1990_SMP_ito_add_B
import Theorems.hex_20.hex_5b.Thm_Peng1990_SMP_ito_condExp_increment
import Theorems.hex_65.hex_75.Thm_Peng1990_SMP_ito_exists
import Theorems.hex_d9.hex_b6.Thm_Peng1990_SMP_ito_isometry
import Theorems.hex_83.hex_c2.Thm_Peng1990_SMP_ito_memLp
import Theorems.hex_33.hex_22.Thm_Peng1990_SMP_ito_smul
import Theorems.hex_78.hex_42.Thm_Peng1990_SMP_ito_zero
import Theorems.hex_17.hex_7f.Thm_Peng1990_SMP_ito_zero_at_zero
import Theorems.hex_37.hex_1d.Thm_Peng1990_SMP_simple_eval_progressive
import Theorems.hex_7e.hex_73.Thm_Peng1990_SMP_simple_integral_adapted

section
open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix

set_option linter.unusedSectionVars false

namespace Peng1990.SMP

namespace MRT

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

noncomputable abbrev rho (P : Measure Ω) (T : ℝ≥0) : Measure (ℝ × Ω) :=
  (volume.restrict (Set.Icc (0 : ℝ) T)).prod P

lemma prog_sm_clip {𝓕 : Filtration ℝ≥0 mΩ} {E : Type*} [TopologicalSpace E]
    {K : ℝ≥0 → Ω → E} (hK : IsStronglyProgressive 𝓕 K) (T : ℝ≥0) :
    StronglyMeasurable (fun q : ℝ × Ω => K (min q.1.toNNReal T) q.2) := by
  have h := hK T
  let φ : ℝ × Ω → Set.Iic T × Ω := fun q => (⟨min q.1.toNNReal T, Set.mem_Iic.mpr (min_le_right _ _)⟩, q.2)
  have hφ : @Measurable _ _ _ (Subtype.instMeasurableSpace.prod (𝓕 T)) φ := by
    refine @Measurable.prodMk _ _ _ _ Subtype.instMeasurableSpace (𝓕 T) _ _ ?_ ?_
    · exact ((measurable_real_toNNReal.comp measurable_fst).min measurable_const).subtype_mk
    · exact measurable_snd.mono le_rfl (𝓕.le T)
  exact h.comp_measurable hφ

lemma enn_sq_rpow (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

lemma enn_sq_le {a b : ℝ≥0∞} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  rw [← enn_sq_rpow a, ← enn_sq_rpow b]; exact ENNReal.rpow_le_rpow h (by norm_num)

lemma enn_sq_inj {a b : ℝ≥0∞} (h : a ^ 2 = b ^ 2) : a = b := by
  rw [← enn_sq_rpow a, ← enn_sq_rpow b, h]

section Part1

variable {P : Measure Ω} [IsFiniteMeasure P]

lemma ae_rho_mem (T : ℝ≥0) : ∀ᵐ q ∂(rho P T), q.1 ∈ Set.Icc (0 : ℝ) T := by
  rw [ae_iff]
  have : {a : ℝ × Ω | ¬ a.1 ∈ Set.Icc (0 : ℝ) T} = (Set.Icc (0 : ℝ) T)ᶜ ×ˢ Set.univ := by
    ext q; simp
  rw [this, Measure.prod_prod]
  simp [Measure.restrict_apply' measurableSet_Icc]

lemma prog_aesm {𝓕 : Filtration ℝ≥0 mΩ} {E : Type*} [TopologicalSpace E]
    {K : ℝ≥0 → Ω → E} (hK : IsStronglyProgressive 𝓕 K) (T : ℝ≥0) :
    AEStronglyMeasurable (fun q : ℝ × Ω => K q.1.toNNReal q.2) (rho P T) := by
  refine (prog_sm_clip hK T).aestronglyMeasurable.congr ?_
  filter_upwards [ae_rho_mem T] with q hq
  have : q.1.toNNReal ≤ T := by
    rw [Real.toNNReal_le_iff_le_coe]; exact hq.2
  simp [min_eq_left this]

lemma lintegral_rho (T : ℝ≥0) (F : ℝ × Ω → ℝ≥0∞) (hF : AEMeasurable F (rho P T)) :
    ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, F (s, ω) ∂volume ∂P = ∫⁻ q, F q ∂(rho P T) :=
  (lintegral_prod_symm F hF).symm

lemma eLpNorm_two_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} (g : α → ℝ) :
    eLpNorm g 2 μ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

noncomputable abbrev lift (K : ℝ≥0 → Ω → ℝ) : ℝ × Ω → ℝ := fun q => K q.1.toNNReal q.2

lemma lintegral_sub_eq {𝓕 : Filtration ℝ≥0 mΩ} {K L : ℝ≥0 → Ω → ℝ}
    (hK : IsStronglyProgressive 𝓕 K) (hL : IsStronglyProgressive 𝓕 L) (T : ℝ≥0) :
    ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ‖K s.toNNReal ω - L s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P =
      eLpNorm (lift K - lift L) 2 (rho P T) ^ 2 := by
  rw [eLpNorm_two_sq]
  exact lintegral_rho T (fun q => ‖K q.1.toNNReal q.2 - L q.1.toNNReal q.2‖ₑ ^ 2)
    (((prog_aesm hK T).sub (prog_aesm hL T)).enorm.pow_const 2)

lemma lintegral_eq {𝓕 : Filtration ℝ≥0 mΩ} {K : ℝ≥0 → Ω → ℝ}
    (hK : IsStronglyProgressive 𝓕 K) (T : ℝ≥0) :
    ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ‖K s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P =
      eLpNorm (lift K) 2 (rho P T) ^ 2 := by
  rw [eLpNorm_two_sq]
  exact lintegral_rho T (fun q => ‖K q.1.toNNReal q.2‖ₑ ^ 2) ((prog_aesm hK T).enorm.pow_const 2)

lemma L2F_eLpNorm_lt_top {𝓕 : Filtration ℝ≥0 mΩ} {K : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hK : L2F 𝓕 P T K) : eLpNorm (lift K) 2 (rho P T) < ⊤ := by
  have h := hK.2
  rw [lintegral_eq hK.1] at h
  simpa using h

lemma prog_L2_limit {𝓕 : Filtration ℝ≥0 mΩ} {T : ℝ≥0} (K : ℕ → ℝ≥0 → Ω → ℝ)
    (hK : ∀ n, L2F 𝓕 P T (K n))
    (hcau : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ n ≥ N, ∀ m ≥ N,
      eLpNorm (lift (K n) - lift (K m)) 2 (rho P T) < ε) :
    ∃ L, L2F 𝓕 P T L ∧
      Tendsto (fun n => eLpNorm (lift (K n) - lift L) 2 (rho P T)) atTop (𝓝 0) := by
  choose M hM using fun N : ℕ => hcau ((1 / 2 : ℝ≥0∞) ^ N) (by simp [ENNReal.pow_pos])
  let φ : ℕ → ℕ := fun N => N + ∑ i ∈ Finset.range (N + 1), M i
  have hφM : ∀ N, M N ≤ φ N := fun N =>
    le_add_left (Finset.single_le_sum (f := M) (fun _ _ => Nat.zero_le _)
      (Finset.self_mem_range_succ N))
  have hφmono : Monotone φ := by
    intro a b hab
    exact Nat.add_le_add hab (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega)))
  have hφge : ∀ N, N ≤ φ N := fun N => Nat.le_add_right _ _
  let f : ℕ → ℝ × Ω → ℝ := fun k => lift (K (φ k))
  have hf : ∀ k, AEStronglyMeasurable (f k) (rho P T) := fun k => prog_aesm (hK _).1 T
  have hB : ∑' i, (1 / 2 : ℝ≥0∞) ^ i ≠ ∞ := by
    rw [ENNReal.tsum_geometric]; norm_num
  have hcau' : ∀ N n m : ℕ, N ≤ n → N ≤ m →
      eLpNorm (f n - f m) 2 (rho P T) < (1 / 2 : ℝ≥0∞) ^ N := fun N n m hn hm =>
    hM N (φ n) ((hφM N).trans (hφmono hn)) (φ m) ((hφM N).trans (hφmono hm))
  have hae := Lp.ae_tendsto_of_cauchy_eLpNorm hf (by norm_num : (1 : ℝ≥0∞) ≤ 2) hB hcau'
  let L : ℝ≥0 → Ω → ℝ := fun s ω => limUnder atTop (fun k => K (φ k) s ω)
  have hLprog : IsStronglyProgressive 𝓕 L := fun i => by
    let _ : MeasurableSpace (Set.Iic i × Ω) := Subtype.instMeasurableSpace.prod (𝓕 i)
    exact StronglyMeasurable.limUnder (fun k => (hK (φ k)).1 i)
  have hlim : ∀ᵐ q ∂(rho P T), Tendsto (fun k => f k q) atTop (𝓝 (lift L q)) := by
    filter_upwards [hae] with q hq
    obtain ⟨l, hl⟩ := hq
    have : lift L q = l := hl.limUnder_eq
    rw [this]; exact hl
  have hsub := Lp.cauchy_tendsto_of_tendsto hf (lift L) hB hcau' hlim
  have hLm : AEStronglyMeasurable (lift L) (rho P T) := prog_aesm hLprog T
  refine ⟨L, ⟨hLprog, ?_⟩, ?_⟩
  · rw [lintegral_eq hLprog]
    refine ENNReal.pow_lt_top ?_
    obtain ⟨k, hk⟩ := (ENNReal.tendsto_atTop_zero.1 hsub) 1 one_pos
    have h1 := hk k le_rfl
    have h2 : lift L = (lift L - f k) + f k := by abel
    rw [h2]
    refine lt_of_le_of_lt (eLpNorm_add_le (hLm.sub (hf k)) (hf k) (by norm_num)) ?_
    refine ENNReal.add_lt_top.2 ⟨?_, L2F_eLpNorm_lt_top (hK _)⟩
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
    have hm1 : AEStronglyMeasurable (lift (K n)) (rho P T) := prog_aesm (hK n).1 T
    calc eLpNorm (lift (K n) - lift L) 2 (rho P T)
        = eLpNorm ((lift (K n) - f (k0 + N0)) + (f (k0 + N0) - lift L)) 2 (rho P T) := by
          congr 1; abel
      _ ≤ eLpNorm (lift (K n) - f (k0 + N0)) 2 (rho P T)
            + eLpNorm (f (k0 + N0) - lift L) 2 (rho P T) :=
          eLpNorm_add_le (hm1.sub (hf _)) ((hf _).sub hLm) (by norm_num)
      _ ≤ ε' / 2 + ε' / 2 := add_le_add (hN0 n hn _ hφk).le (hk0 _ hk)
      _ = ε' := ENNReal.add_halves _
      _ ≤ ε := min_le_left _ _

end Part1

section Rep

variable {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ}
  {T : ℝ≥0}

def Rep (hB : IsStdBrownian P B) (T : ℝ≥0) (η : Ω → ℝ) : Prop :=
  ∃ (c : ℝ) (K J : Fin d → ℝ≥0 → Ω → ℝ),
    (∀ j, IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) (K j) (J j)) ∧
    η =ᵐ[P] fun ω => c + ∑ j, J j T ω

private theorem mrt_itoAdd (hB : IsStdBrownian P B) {T : ℝ≥0} {j : Fin d}
    {H H' J J' : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H J)
    (hJ' : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H' J') :
    IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j)
      (fun s ω => H s ω + H' s ω) (fun t ω => J t ω + J' t ω) := ito_add_B hB hJ hJ'

variable (hB : IsStdBrownian P B)
include hB

lemma rep_congr {η η' : Ω → ℝ} (h : Rep hB T η) (he : η' =ᵐ[P] η) : Rep hB T η' := by
  obtain ⟨c, K, J, hJ, hη⟩ := h
  exact ⟨c, K, J, hJ, he.trans hη⟩

lemma rep_const (c : ℝ) : Rep hB T (fun _ => c) :=
  ⟨c, fun _ _ _ => 0, fun _ _ _ => 0, fun _ => ito_zero, by simp⟩

lemma rep_add {η η' : Ω → ℝ} (h : Rep hB T η) (h' : Rep hB T η') :
    Rep hB T (fun ω => η ω + η' ω) := by
  obtain ⟨c, K, J, hJ, hη⟩ := h
  obtain ⟨c', K', J', hJ', hη'⟩ := h'
  refine ⟨c + c', fun j s ω => K j s ω + K' j s ω, fun j t ω => J j t ω + J' j t ω,
    fun j => mrt_itoAdd hB (hJ j) (hJ' j), ?_⟩
  filter_upwards [hη, hη'] with ω h1 h2
  simp only [h1, h2, Finset.sum_add_distrib]; ring

lemma rep_smul {η : Ω → ℝ} (h : Rep hB T η) (a : ℝ) : Rep hB T (fun ω => a * η ω) := by
  obtain ⟨c, K, J, hJ, hη⟩ := h
  refine ⟨a * c, fun j s ω => a * K j s ω, fun j t ω => a * J j t ω,
    fun j => ito_smul (hJ j) a, ?_⟩
  filter_upwards [hη] with ω h1
  simp only [h1, mul_add, Finset.mul_sum]

lemma ito_integral_T_zero {j : Fin d} {H J : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H J) :
    ∫ ω, J T ω ∂P = 0 := by
  have h1 := ito_condExp_increment hB hJ (zero_le : (0:ℝ≥0) ≤ T) le_rfl
  have hT := (ito_memLp hB hJ le_rfl).integrable one_le_two
  have h0 := (ito_memLp hB hJ (zero_le : (0:ℝ≥0) ≤ T)).integrable one_le_two
  have h2 : ∫ ω, (J T ω - J 0 ω) ∂P = 0 := by
    rw [← integral_condExp ((brownianFiltration hB).le 0)]
    rw [integral_congr_ae h1]; simp
  rw [integral_sub hT h0] at h2
  have h3 : ∫ ω, J 0 ω ∂P = 0 := by
    rw [integral_congr_ae (ito_zero_at_zero hJ)]; simp
  linarith

lemma rep_memLp_aux (c : ℝ) {K J : Fin d → ℝ≥0 → Ω → ℝ}
    (hJ : ∀ j, IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) (K j) (J j)) :
    MemLp (fun ω => c + ∑ j, J j T ω) 2 P :=
  (memLp_const c).add (memLp_finsetSum _ fun j _ => ito_memLp hB (hJ j) le_rfl)

lemma rep_memLp {η : Ω → ℝ} (h : Rep hB T η) : MemLp η 2 P := by
  obtain ⟨c, K, J, hJ, hη⟩ := h
  exact (rep_memLp_aux hB c hJ).ae_eq hη.symm

lemma rep_c_eq {η : Ω → ℝ} {c : ℝ} {K J : Fin d → ℝ≥0 → Ω → ℝ}
    (hJ : ∀ j, IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) (K j) (J j))
    (hη : η =ᵐ[P] fun ω => c + ∑ j, J j T ω) : ∫ ω, η ω ∂P = c := by
  rw [integral_congr_ae hη, integral_add (integrable_const c)
    (integrable_finsetSum _ fun j _ => (ito_memLp hB (hJ j) le_rfl).integrable one_le_two),
    integral_finsetSum _ fun j _ => (ito_memLp hB (hJ j) le_rfl).integrable one_le_two]
  simp [ito_integral_T_zero hB (hJ _)]

lemma rep_aesm {η : Ω → ℝ} (h : Rep hB T η) :
    AEStronglyMeasurable[brownianFiltration hB T] η P := by
  obtain ⟨c, K, J, hJ, hη⟩ := h
  refine AEStronglyMeasurable.congr ?_ hη.symm
  refine StronglyMeasurable.aestronglyMeasurable ?_
  exact stronglyMeasurable_const.add
    (Finset.stronglyMeasurable_fun_sum _ fun j _ => (hJ j).2.1 T)

omit hB in
lemma ofReal_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg : MemLp g 2 μ) : ENNReal.ofReal (∫ x, g x ^ 2 ∂μ) = eLpNorm g 2 μ ^ 2 := by
  rw [ofReal_integral_eq_lintegral_ofReal hg.integrable_sq (Eventually.of_forall fun x => by
    positivity), eLpNorm_two_sq]
  congr 1; funext x
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

lemma ito_sub {j : Fin d} {H H' J J' : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H J)
    (hJ' : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H' J') :
    IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j)
      (fun s ω => H s ω - H' s ω) (fun t ω => J t ω - J' t ω) := by
  have := mrt_itoAdd hB hJ (ito_smul hJ' (-1))
  simpa [sub_eq_add_neg] using this

lemma ito_eLpNorm {j : Fin d} {H J : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H J) :
    eLpNorm (J T) 2 P = eLpNorm (lift H) 2 (rho P T) := by
  have hiso := ito_isometry hB hJ hJ le_rfl
  simp only [if_true] at hiso
  have hH : MemLp (lift H) 2 (rho P T) := ⟨prog_aesm hJ.1.1 T, L2F_eLpNorm_lt_top hJ.1⟩
  have hint : Integrable (fun q : ℝ × Ω => lift H q ^ 2) (rho P T) := hH.integrable_sq
  have h2 : ∫ ω, ∫ s in Set.Icc (0 : ℝ) T, H s.toNNReal ω * H s.toNNReal ω ∂volume ∂P =
      ∫ q, lift H q ^ 2 ∂(rho P T) := by
    rw [integral_prod_symm _ hint]; simp [sq]
  have h3 : ENNReal.ofReal (∫ ω, J T ω ^ 2 ∂P) = ENNReal.ofReal (∫ q, lift H q ^ 2 ∂(rho P T)) := by
    rw [← h2, ← hiso]; simp [sq]
  rw [ofReal_integral_sq (ito_memLp hB hJ le_rfl), ofReal_integral_sq hH] at h3
  exact enn_sq_inj h3

omit hB in
lemma ortho_sum (D : Fin d → Ω → ℝ) (hD : ∀ j, MemLp (D j) 2 P)
    (h : ∀ j j', j ≠ j' → ∫ ω, D j ω * D j' ω ∂P = 0) :
    ∫ ω, (∑ j, D j ω) ^ 2 ∂P = ∑ j, ∫ ω, (D j ω) ^ 2 ∂P := by
  have hm : ∀ j j', Integrable (fun ω => D j ω * D j' ω) P := fun j j' =>
    (hD j).integrable_mul (hD j')
  have : ∀ ω, (∑ j, D j ω) ^ 2 = ∑ j, ∑ j', D j ω * D j' ω := by
    intro ω; rw [sq, Finset.sum_mul_sum]
  simp_rw [this]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun j' _ => hm j j')]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (fun j' _ => hm j j')]
  rw [Finset.sum_eq_single j (fun j' _ hj' => h j j' (Ne.symm hj')) (by simp)]
  simp [sq]

omit hB in
lemma enorm_tendsto_zero {c : ℕ → ℝ} {c0 : ℝ} (h : Tendsto c atTop (𝓝 c0)) :
    Tendsto (fun n => ‖c n - c0‖ₑ) atTop (𝓝 0) := by
  have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 h)
  have h2 := ENNReal.tendsto_ofReal h1
  simp only [ENNReal.ofReal_zero] at h2
  refine h2.congr fun n => ?_
  rw [Real.enorm_eq_ofReal_abs, Real.norm_eq_abs]

lemma rep_closed {ηs : ℕ → Ω → ℝ} {η : Ω → ℝ} (hrep : ∀ n, Rep hB T (ηs n)) (hη : MemLp η 2 P)
    (hlim : Tendsto (fun n => eLpNorm (ηs n - η) 2 P) atTop (𝓝 0)) : Rep hB T η := by
  have hmem : ∀ n, MemLp (ηs n) 2 P := fun n => rep_memLp hB (hrep n)
  choose c K J hJ hηs using hrep
  have hc : ∀ n, ∫ ω, ηs n ω ∂P = c n := fun n => rep_c_eq hB (hJ n) (hηs n)
  set c0 := ∫ ω, η ω ∂P
  have hcl : Tendsto c atTop (𝓝 c0) := by
    have h1 : Tendsto (fun n => eLpNorm (ηs n - η) 1 P) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => zero_le)
        (fun n => eLpNorm_le_eLpNorm_of_exponent_le one_le_two ((hmem n).1.sub hη.1))
    have := tendsto_integral_of_L1' η hη.1
      (Eventually.of_forall fun n => (hmem n).integrable one_le_two) h1
    simpa [hc] using this
  have hce := enorm_tendsto_zero hcl
  set u : ℕ → ℝ≥0∞ := fun n => eLpNorm (ηs n - η) 2 P + ‖c n - c0‖ₑ
  have hu : Tendsto u atTop (𝓝 0) := by simpa using hlim.add hce

  have key : ∀ j n m, eLpNorm (lift (K n j) - lift (K m j)) 2 (rho P T) ≤ u n + u m := by
    intro j n m
    let D : Fin d → Ω → ℝ := fun j' ω => J n j' T ω - J m j' T ω
    have hD : ∀ j', IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j')
        (fun s ω => K n j' s ω - K m j' s ω) (fun t ω => J n j' t ω - J m j' t ω) :=
      fun j' => ito_sub hB (hJ n j') (hJ m j')
    have hDm : ∀ j', MemLp (D j') 2 P := fun j' => ito_memLp hB (hD j') le_rfl
    have e1 : eLpNorm (lift (K n j) - lift (K m j)) 2 (rho P T) = eLpNorm (D j) 2 P :=
      (ito_eLpNorm hB (hD j)).symm
    have hortho : ∀ j₁ j₂, j₁ ≠ j₂ → ∫ ω, D j₁ ω * D j₂ ω ∂P = 0 := by
      intro j₁ j₂ hne
      have := ito_isometry hB (hD j₁) (hD j₂) le_rfl
      rwa [if_neg hne] at this
    have hsumm : MemLp (fun ω => ∑ j', D j' ω) 2 P := memLp_finsetSum _ fun j' _ => hDm j'
    have e2 : eLpNorm (D j) 2 P ≤ eLpNorm (fun ω => ∑ j', D j' ω) 2 P := by
      have hr : ∫ ω, (D j ω) ^ 2 ∂P ≤ ∫ ω, (∑ j', D j' ω) ^ 2 ∂P := by
        rw [ortho_sum D hDm hortho]
        exact Finset.single_le_sum (f := fun j' => ∫ ω, (D j' ω) ^ 2 ∂P)
          (fun j' _ => integral_nonneg fun ω => sq_nonneg _) (Finset.mem_univ j)
      have := ENNReal.ofReal_le_ofReal hr
      rw [ofReal_integral_sq (hDm j), ofReal_integral_sq hsumm] at this
      exact enn_sq_le this
    have e3 : (fun ω => ∑ j', D j' ω) =ᵐ[P]
        fun ω => (ηs n ω - η ω) - (ηs m ω - η ω) - (c n - c m) := by
      filter_upwards [hηs n, hηs m] with ω h1 h2
      simp only [D, h1, h2, Finset.sum_sub_distrib]; ring
    rw [e1]
    refine e2.trans ?_
    rw [eLpNorm_congr_ae e3]
    have hA : AEStronglyMeasurable (fun ω => ηs n ω - η ω) P := (hmem n).1.sub hη.1
    have hA' : AEStronglyMeasurable (fun ω => ηs m ω - η ω) P := (hmem m).1.sub hη.1
    calc eLpNorm (fun ω => (ηs n ω - η ω) - (ηs m ω - η ω) - (c n - c m)) 2 P
        ≤ eLpNorm (fun ω => (ηs n ω - η ω) - (ηs m ω - η ω)) 2 P
            + eLpNorm (fun _ : Ω => c n - c m) 2 P :=
          eLpNorm_sub_le (hA.sub hA') aestronglyMeasurable_const (by norm_num)
      _ ≤ (eLpNorm (fun ω => ηs n ω - η ω) 2 P + eLpNorm (fun ω => ηs m ω - η ω) 2 P)
            + ‖c n - c m‖ₑ := by
          gcongr
          · exact eLpNorm_sub_le hA hA' (by norm_num)
          · rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero P)]; simp
      _ ≤ u n + u m := by
          have : ‖c n - c m‖ₑ ≤ ‖c n - c0‖ₑ + ‖c m - c0‖ₑ := by
            rw [show c n - c m = (c n - c0) - (c m - c0) by ring]
            exact (enorm_sub_le)
          simp only [u]
          calc eLpNorm (fun ω => ηs n ω - η ω) 2 P + eLpNorm (fun ω => ηs m ω - η ω) 2 P
                + ‖c n - c m‖ₑ
              ≤ eLpNorm (fun ω => ηs n ω - η ω) 2 P + eLpNorm (fun ω => ηs m ω - η ω) 2 P
                + (‖c n - c0‖ₑ + ‖c m - c0‖ₑ) := by gcongr
            _ = _ := by
              simp only [Pi.sub_def]; ring

  have hlimK : ∀ j, ∃ L, L2F (brownianFiltration hB) P T L ∧
      Tendsto (fun n => eLpNorm (lift (K n j) - lift L) 2 (rho P T)) atTop (𝓝 0) := by
    intro j
    refine prog_L2_limit (fun n => K n j) (fun n => (hJ n j).1) ?_
    intro ε hε
    set ε' := min ε 1 with hε'
    have hε'pos : 0 < ε' := lt_min hε one_pos
    have hε'top : ε' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.1 hu) (ε' / 2 / 2)
      (ENNReal.half_pos (ENNReal.half_pos hε'pos.ne').ne')
    refine ⟨N, fun n hn m hm => ?_⟩
    calc eLpNorm (lift (K n j) - lift (K m j)) 2 (rho P T) ≤ u n + u m := key j n m
      _ ≤ ε' / 2 / 2 + ε' / 2 / 2 := add_le_add (hN n hn) (hN m hm)
      _ = ε' / 2 := ENNReal.add_halves _
      _ < ε' := ENNReal.half_lt_self hε'pos.ne' hε'top
      _ ≤ ε := min_le_left _ _
  choose L hL hLt using hlimK
  choose Ji hJi _ using fun j => ito_exists hB j (hL j)
  have hJconv : ∀ j, Tendsto (fun n => eLpNorm (fun ω => J n j T ω - Ji j T ω) 2 P) atTop (𝓝 0) :=
    fun j => (hLt j).congr fun n => (ito_eLpNorm hB (ito_sub hB (hJ n j) (hJi j))).symm
  refine ⟨c0, L, Ji, hJi, ?_⟩

  have hYm : AEStronglyMeasurable (fun ω => c0 + ∑ j, Ji j T ω) P :=
    (rep_memLp_aux hB c0 hJi).1
  have hbound : ∀ n, eLpNorm (fun ω => η ω - (c0 + ∑ j, Ji j T ω)) 2 P ≤
      u n + ∑ j, eLpNorm (fun ω => J n j T ω - Ji j T ω) 2 P := by
    intro n
    have e : (fun ω => η ω - (c0 + ∑ j, Ji j T ω)) =ᵐ[P]
        fun ω => (-(ηs n ω - η ω) + (c n - c0)) + ∑ j, (J n j T ω - Ji j T ω) := by
      filter_upwards [hηs n] with ω h1
      simp only [h1, Finset.sum_sub_distrib]; ring
    rw [eLpNorm_congr_ae e]
    have hA : AEStronglyMeasurable (fun ω => ηs n ω - η ω) P := (hmem n).1.sub hη.1
    have hS : ∀ j ∈ Finset.univ, AEStronglyMeasurable (fun ω => J n j T ω - Ji j T ω) P :=
      fun j _ => (ito_memLp hB (ito_sub hB (hJ n j) (hJi j)) le_rfl).1
    calc eLpNorm (fun ω => (-(ηs n ω - η ω) + (c n - c0)) + ∑ j, (J n j T ω - Ji j T ω)) 2 P
        ≤ eLpNorm (fun ω => -(ηs n ω - η ω) + (c n - c0)) 2 P
            + eLpNorm (fun ω => ∑ j, (J n j T ω - Ji j T ω)) 2 P :=
          eLpNorm_add_le (hA.neg.add aestronglyMeasurable_const)
            (Finset.aestronglyMeasurable_fun_sum _ hS) (by norm_num)
      _ ≤ (eLpNorm (fun ω => -(ηs n ω - η ω)) 2 P + eLpNorm (fun _ : Ω => c n - c0) 2 P)
            + ∑ j, eLpNorm (fun ω => J n j T ω - Ji j T ω) 2 P := by
          gcongr
          · exact eLpNorm_add_le hA.neg aestronglyMeasurable_const (by norm_num)
          · have := eLpNorm_sum_le (f := fun j ω => J n j T ω - Ji j T ω) (s := Finset.univ)
              hS (p := 2) (μ := P) (by norm_num)
            refine le_trans (le_of_eq ?_) this
            congr 1; funext ω; rw [Finset.sum_apply]
      _ = u n + ∑ j, eLpNorm (fun ω => J n j T ω - Ji j T ω) 2 P := by
          rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero P)]
          have : (fun ω => -(ηs n ω - η ω)) = -(ηs n - η) := by funext ω; simp
          rw [this, eLpNorm_neg]; simp [u]
  have hzero : eLpNorm (fun ω => η ω - (c0 + ∑ j, Ji j T ω)) 2 P = 0 := by
    have ht : Tendsto (fun n => u n + ∑ j, eLpNorm (fun ω => J n j T ω - Ji j T ω) 2 P)
        atTop (𝓝 0) := by
      have := hu.add (tendsto_finsetSum (Finset.univ) fun j _ => hJconv j)
      simpa using this
    exact le_antisymm (ge_of_tendsto' ht hbound) zero_le
  have hz : eLpNorm (η - fun ω => c0 + ∑ j, Ji j T ω) 2 P = 0 := hzero
  rw [eLpNorm_eq_zero_iff (hη.1.sub hYm) (by norm_num)] at hz
  filter_upwards [hz] with ω hω
  simpa [sub_eq_zero] using hω

end Rep

section Gauss

variable {P : Measure Ω} [IsProbabilityMeasure P]

lemma gauss_mgf {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ} (hind : iIndepFun X P)
    (hm : ∀ j, Measurable (X j)) {h : ℝ≥0} (hlaw : ∀ j, HasLaw (X j) (gaussianReal 0 h) P)
    (φ : ι → ℝ) (t : ℝ) :
    mgf (fun ω => ∑ j, φ j * X j ω) P t = Real.exp ((∑ j, φ j ^ 2) * h * t ^ 2 / 2) := by
  have hind' : iIndepFun (fun j ω => φ j * X j ω) P :=
    hind.comp (fun j x => φ j * x) (fun j => measurable_const.mul measurable_id)
  have hm' : ∀ j, Measurable (fun ω => φ j * X j ω) := fun j => measurable_const.mul (hm j)
  have e : (fun ω => ∑ j, φ j * X j ω) = ∑ j ∈ Finset.univ, (fun ω => φ j * X j ω) := by
    funext ω; simp [Finset.sum_apply]
  rw [e, hind'.mgf_sum hm' Finset.univ]
  have hj : ∀ j, mgf (fun ω => φ j * X j ω) P t = Real.exp (φ j ^ 2 * h * t ^ 2 / 2) := by
    intro j
    have h1 : mgf (fun ω => φ j * X j ω) P t = mgf (X j) P (φ j * t) := by
      simp only [mgf]; congr 1; funext ω; congr 1; ring
    rw [h1, mgf_gaussianReal (hlaw j).map_eq]; congr 1; ring
  simp_rw [hj, ← Real.exp_sum]
  congr 1
  simp only [Finset.sum_mul, Finset.sum_div]

lemma gaussY_int {Y : Ω → ℝ} {v : ℝ} (hY : ∀ t, mgf Y P t = Real.exp (v * t ^ 2 / 2))
    (t : ℝ) : Integrable (fun ω => Real.exp (t * Y ω)) P :=
  (mgf_pos_iff).1 (by rw [hY]; positivity)

lemma gaussY_interior {Y : Ω → ℝ} {v : ℝ} (hY : ∀ t, mgf Y P t = Real.exp (v * t ^ 2 / 2))
    (t : ℝ) : t ∈ interior (integrableExpSet Y P) := by
  have : integrableExpSet Y P = Set.univ := by
    ext u; simp [integrableExpSet, gaussY_int hY u]
  simp [this]

lemma gaussY_deriv {Y : Ω → ℝ} {v : ℝ} (hY : ∀ t, mgf Y P t = Real.exp (v * t ^ 2 / 2))
    (t : ℝ) : ∫ ω, Y ω * Real.exp (t * Y ω) ∂P = v * t * Real.exp (v * t ^ 2 / 2) := by
  have h1 := hasDerivAt_mgf (gaussY_interior hY t)
  have he : mgf Y P = fun t => Real.exp (v * t ^ 2 / 2) := funext hY
  rw [he] at h1
  have h2 := (((hasDerivAt_pow 2 t).const_mul v).div_const 2).exp
  rw [h1.unique h2]
  have : (2 : ℕ) - 1 = 1 := rfl
  simp only [this, pow_one]; push_cast; ring

lemma gaussY_sq {Y : Ω → ℝ} {v : ℝ} (hY : ∀ t, mgf Y P t = Real.exp (v * t ^ 2 / 2)) :
    ∫ ω, Y ω ^ 2 ∂P = v := by
  have h1 := hasDerivAt_integral_pow_mul_exp_real (gaussY_interior hY 0) 1
  have h2 := ((hasDerivAt_id (0:ℝ)).const_mul v).mul
    ((((hasDerivAt_pow 2 (0:ℝ)).const_mul v).div_const 2).exp)
  have h3 := h2.congr_of_eventuallyEq (f₁ := fun t => ∫ ω, Y ω ^ 1 * Real.exp (t * Y ω) ∂P)
    (Eventually.of_forall fun t => by simp only [pow_one, id]; exact gaussY_deriv hY t)
  have := h1.unique h3
  simpa using this

lemma gaussY_facts {Y : Ω → ℝ} {v : ℝ} (hYm : Measurable Y)
    (hY : ∀ t, mgf Y P t = Real.exp (v * t ^ 2 / 2)) :
    MemLp (fun ω => Real.exp (Y ω - v / 2)) 2 P ∧
    MemLp (fun ω => Real.exp (Y ω - v / 2) - 1 - Y ω) 2 P ∧
    ∫ ω, Real.exp (Y ω - v / 2) ^ 2 ∂P = Real.exp v ∧
    ∫ ω, (Real.exp (Y ω - v / 2) - 1 - Y ω) ∂P = 0 ∧
    ∫ ω, (Real.exp (Y ω - v / 2) - 1 - Y ω) ^ 2 ∂P = Real.exp v - 1 - v := by
  have eG : ∀ ω, Real.exp (Y ω - v / 2) = Real.exp (-(v / 2)) * Real.exp (1 * Y ω) := by
    intro ω; rw [← Real.exp_add]; congr 1; ring
  have eG2 : ∀ ω, Real.exp (Y ω - v / 2) ^ 2 = Real.exp (-v) * Real.exp (2 * Y ω) := by
    intro ω; rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have int1 : ∫ ω, Real.exp (1 * Y ω) ∂P = Real.exp (v / 2) := by
    have := hY 1; simp only [mgf] at this; rw [this]; congr 1; ring
  have int2 : ∫ ω, Real.exp (2 * Y ω) ∂P = Real.exp (2 * v) := by
    have := hY 2; simp only [mgf] at this; rw [this]; congr 1; ring
  have YG : ∫ ω, Y ω * Real.exp (1 * Y ω) ∂P = v * Real.exp (v / 2) := by
    rw [gaussY_deriv hY 1]; congr 1 <;> ring_nf
  have EY : ∫ ω, Y ω ∂P = 0 := by
    have := gaussY_deriv hY 0; simpa using this
  have EY2 := gaussY_sq hY
  have i1 := gaussY_int hY 1
  have i2 := gaussY_int hY 2
  have iYe : Integrable (fun ω => Y ω * Real.exp (1 * Y ω)) P := by
    simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet (gaussY_interior hY 1) 1
  have iY : Integrable Y P := integrable_of_mem_interior_integrableExpSet (gaussY_interior hY 0)
  have iY2 : Integrable (fun ω => Y ω ^ 2) P := by
    simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet (gaussY_interior hY 0) 2
  have hGm : Measurable (fun ω => Real.exp (Y ω - v / 2)) := by fun_prop
  have hG : MemLp (fun ω => Real.exp (Y ω - v / 2)) 2 P := by
    rw [memLp_two_iff_integrable_sq hGm.aestronglyMeasurable]
    simp_rw [eG2]; exact i2.const_mul _
  have hYL : MemLp Y 2 P := by
    rw [memLp_two_iff_integrable_sq hYm.aestronglyMeasurable]; exact iY2
  have hR : MemLp (fun ω => Real.exp (Y ω - v / 2) - 1 - Y ω) 2 P :=
    (hG.sub (memLp_const 1)).sub hYL
  refine ⟨hG, hR, ?_, ?_, ?_⟩
  · simp_rw [eG2]; rw [integral_const_mul, int2, ← Real.exp_add]; congr 1; ring
  · have iG : Integrable (fun ω => Real.exp (Y ω - v / 2)) P := hG.integrable one_le_two
    have iG1 : Integrable (fun ω => Real.exp (Y ω - v / 2) - 1) P := iG.sub (integrable_const 1)
    rw [integral_sub iG1 iY, integral_sub iG (integrable_const 1)]
    simp_rw [eG]; rw [integral_const_mul, int1, EY, ← Real.exp_add]; simp
  · have hpt : ∀ ω, (Real.exp (Y ω - v / 2) - 1 - Y ω) ^ 2 =
        Real.exp (-v) * Real.exp (2 * Y ω) - 2 * Real.exp (-(v / 2)) * Real.exp (1 * Y ω)
          - 2 * Real.exp (-(v / 2)) * (Y ω * Real.exp (1 * Y ω)) + 1 + 2 * Y ω + Y ω ^ 2 := by
      intro ω
      have h2Y : Real.exp (2 * Y ω) = Real.exp (1 * Y ω) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hv : Real.exp (-v) = Real.exp (-(v / 2)) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [eG, h2Y, hv]; ring
    have iA : Integrable (fun ω => Real.exp (-v) * Real.exp (2 * Y ω)) P := i2.const_mul _
    have iB : Integrable (fun ω => 2 * Real.exp (-(v / 2)) * Real.exp (1 * Y ω)) P :=
      i1.const_mul _
    have iC : Integrable (fun ω => 2 * Real.exp (-(v / 2)) * (Y ω * Real.exp (1 * Y ω))) P :=
      iYe.const_mul _
    have iD : Integrable (fun ω => 2 * Y ω) P := iY.const_mul 2
    have iAB : Integrable (fun ω => Real.exp (-v) * Real.exp (2 * Y ω)
        - 2 * Real.exp (-(v / 2)) * Real.exp (1 * Y ω)) P := iA.sub iB
    have iABC : Integrable (fun ω => Real.exp (-v) * Real.exp (2 * Y ω)
        - 2 * Real.exp (-(v / 2)) * Real.exp (1 * Y ω)
        - 2 * Real.exp (-(v / 2)) * (Y ω * Real.exp (1 * Y ω))) P := iAB.sub iC
    have iABC1 : Integrable (fun ω => Real.exp (-v) * Real.exp (2 * Y ω)
        - 2 * Real.exp (-(v / 2)) * Real.exp (1 * Y ω)
        - 2 * Real.exp (-(v / 2)) * (Y ω * Real.exp (1 * Y ω)) + 1) P :=
      iABC.add (integrable_const 1)
    have iABC1D : Integrable (fun ω => Real.exp (-v) * Real.exp (2 * Y ω)
        - 2 * Real.exp (-(v / 2)) * Real.exp (1 * Y ω)
        - 2 * Real.exp (-(v / 2)) * (Y ω * Real.exp (1 * Y ω)) + 1 + 2 * Y ω) P :=
      iABC1.add iD
    simp_rw [hpt]
    rw [integral_add iABC1D iY2, integral_add iABC1 iD, integral_add iABC (integrable_const 1),
      integral_sub iAB iC, integral_sub iA iB, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, int1, int2, YG, EY, EY2]
    have h1 : Real.exp (-v) * Real.exp (2 * v) = Real.exp v := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(v / 2)) * Real.exp (v / 2) = 1 := by
      rw [← Real.exp_add]; simp
    simp only [integral_const, probReal_univ, smul_eq_mul]
    linear_combination h1 - (2 + 2 * v) * h2

end Gauss

section Core

variable {P : Measure Ω} [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 mΩ) {s : ℕ → ℝ≥0}
  {Y : ℕ → Ω → ℝ} {v : ℕ → ℝ}

noncomputable def cG (Y : ℕ → Ω → ℝ) (v : ℕ → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  Real.exp (Y i ω - v i / 2)
noncomputable def cM (Y : ℕ → Ω → ℝ) (v : ℕ → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∏ i ∈ Finset.range k, cG Y v i ω
noncomputable def cR (Y : ℕ → Ω → ℝ) (v : ℕ → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  cG Y v i ω - 1 - Y i ω
noncomputable def cS (Y : ℕ → Ω → ℝ) (v : ℕ → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range k, cM Y v i ω * cR Y v i ω

omit [IsProbabilityMeasure P] in
lemma cM_identity (n : ℕ) (ω : Ω) :
    cM Y v n ω = 1 + ∑ i ∈ Finset.range n, cM Y v i ω * Y i ω + cS Y v n ω := by
  induction n with
  | zero => simp [cM, cS]
  | succ n ih =>
    have e : cM Y v (n+1) ω = cM Y v n ω * cG Y v n ω := Finset.prod_range_succ _ _
    rw [e]
    simp only [cS, Finset.sum_range_succ] at ih ⊢
    rw [ih]; simp only [cR]; ring

omit [IsProbabilityMeasure P] in
lemma cM_meas (hs : Monotone s) (hYm : ∀ i, Measurable[𝓕 (s (i+1))] (Y i)) (k : ℕ) :
    Measurable[𝓕 (s k)] (cM Y v k) := by
  unfold cM
  refine Finset.measurable_prod _ fun i hi => ?_
  have hik : i + 1 ≤ k := Finset.mem_range.1 hi
  exact (((hYm i).sub_const _).exp).mono (𝓕.mono (hs hik)) le_rfl

omit [IsProbabilityMeasure P] in
lemma cR_meas (hYm : ∀ i, Measurable[𝓕 (s (i+1))] (Y i)) (i : ℕ) :
    Measurable[𝓕 (s (i+1))] (cR Y v i) := by
  unfold cR cG
  exact (((hYm i).sub_const _).exp.sub_const _).sub (hYm i)

omit [IsProbabilityMeasure P] in
lemma cS_meas (hs : Monotone s) (hYm : ∀ i, Measurable[𝓕 (s (i+1))] (Y i)) (k : ℕ) :
    Measurable[𝓕 (s k)] (cS Y v k) := by
  unfold cS
  refine Finset.measurable_sum _ fun i hi => ?_
  have hik : i + 1 ≤ k := Finset.mem_range.1 hi
  exact ((cM_meas 𝓕 hs hYm i).mono (𝓕.mono (hs (by omega))) le_rfl).mul
    ((cR_meas 𝓕 hYm i).mono (𝓕.mono (hs hik)) le_rfl)

omit [IsProbabilityMeasure P] in
lemma core_indepFun
    (hYind : ∀ i, Indep (𝓕 (s i)) (MeasurableSpace.comap (Y i) inferInstance) P)
    (i : ℕ) {U : Ω → ℝ} (hU : Measurable[𝓕 (s i)] U) {g : ℝ → ℝ} (hg : Measurable g) :
    IndepFun U (fun ω => g (Y i ω)) P := by
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left (hYind i) hU.comap_le) ?_
  exact (hg.comp (comap_measurable (Y i))).comap_le

lemma cM_sq (hs : Monotone s) (hYm : ∀ i, Measurable[𝓕 (s (i+1))] (Y i))
    (hYind : ∀ i, Indep (𝓕 (s i)) (MeasurableSpace.comap (Y i) inferInstance) P)
    (hYg : ∀ i t, mgf (Y i) P t = Real.exp (v i * t ^ 2 / 2)) (k : ℕ) :
    Integrable (fun ω => cM Y v k ω ^ 2) P ∧
      ∫ ω, cM Y v k ω ^ 2 ∂P = Real.exp (∑ i ∈ Finset.range k, v i) := by
  induction k with
  | zero => simp [cM]
  | succ k ih =>
    have hYm' : Measurable (Y k) := (hYm k).mono (𝓕.le _) le_rfl
    have hf := gaussY_facts hYm' (hYg k)
    have hU : Measurable[𝓕 (s k)] (fun ω => cM Y v k ω ^ 2) := (cM_meas 𝓕 hs hYm k).pow_const 2
    have hind := core_indepFun 𝓕 hYind k hU (g := fun y => Real.exp (y - v k / 2) ^ 2)
      (by fun_prop)
    have e : (fun ω => cM Y v (k+1) ω ^ 2) =
        fun ω => cM Y v k ω ^ 2 * Real.exp (Y k ω - v k / 2) ^ 2 := by
      funext ω; simp only [cM, Finset.prod_range_succ, cG, mul_pow]
    rw [e]
    refine ⟨hind.integrable_mul ih.1 hf.1.integrable_sq, ?_⟩
    have := hind.integral_fun_mul_eq_mul_integral
      (hU.mono (𝓕.le _) le_rfl).aestronglyMeasurable
      (by fun_prop : Measurable (fun ω => Real.exp (Y k ω - v k / 2) ^ 2)).aestronglyMeasurable
    rw [this, ih.2, hf.2.2.1, Finset.sum_range_succ, Real.exp_add]

lemma cS_sq (hs : Monotone s) (hYm : ∀ i, Measurable[𝓕 (s (i+1))] (Y i))
    (hYind : ∀ i, Indep (𝓕 (s i)) (MeasurableSpace.comap (Y i) inferInstance) P)
    (hYg : ∀ i t, mgf (Y i) P t = Real.exp (v i * t ^ 2 / 2)) (k : ℕ) :
    MemLp (cS Y v k) 2 P ∧ ∫ ω, cS Y v k ω ^ 2 ∂P =
      ∑ i ∈ Finset.range k, Real.exp (∑ l ∈ Finset.range i, v l) * (Real.exp (v i) - 1 - v i) := by
  induction k with
  | zero =>
    have : cS Y v 0 = fun _ => 0 := by funext ω; simp [cS]
    rw [this]; simp
  | succ k ih =>
    have hYm' : Measurable (Y k) := (hYm k).mono (𝓕.le _) le_rfl
    have hf := gaussY_facts hYm' (hYg k)
    have hMk := cM_sq 𝓕 hs hYm hYind hYg k
    have hMm : Measurable[𝓕 (s k)] (cM Y v k) := cM_meas 𝓕 hs hYm k
    have hSm : Measurable[𝓕 (s k)] (cS Y v k) := cS_meas 𝓕 hs hYm k
    have hM' : Measurable (cM Y v k) := hMm.mono (𝓕.le _) le_rfl
    have hS' : Measurable (cS Y v k) := hSm.mono (𝓕.le _) le_rfl
    have hR' : Measurable (cR Y v k) := (cR_meas 𝓕 hYm k).mono (𝓕.le _) le_rfl
    have hDm : Measurable (fun ω => cM Y v k ω * cR Y v k ω) := hM'.mul hR'
    have hind2 := core_indepFun 𝓕 hYind k (hMm.pow_const 2)
      (g := fun y => (Real.exp (y - v k / 2) - 1 - y) ^ 2) (by fun_prop)
    have hD2 : (fun ω => (cM Y v k ω * cR Y v k ω) ^ 2) =
        fun ω => cM Y v k ω ^ 2 * (Real.exp (Y k ω - v k / 2) - 1 - Y k ω) ^ 2 := by
      funext ω; simp only [cR, cG, mul_pow]
    have hDint : Integrable (fun ω => (cM Y v k ω * cR Y v k ω) ^ 2) P := by
      rw [hD2]; exact hind2.integrable_mul hMk.1 hf.2.1.integrable_sq
    have hDL : MemLp (fun ω => cM Y v k ω * cR Y v k ω) 2 P :=
      (memLp_two_iff_integrable_sq hDm.aestronglyMeasurable).2 hDint
    have hDval : ∫ ω, (cM Y v k ω * cR Y v k ω) ^ 2 ∂P =
        Real.exp (∑ l ∈ Finset.range k, v l) * (Real.exp (v k) - 1 - v k) := by
      rw [hD2]
      have := hind2.integral_fun_mul_eq_mul_integral
        (hM'.pow_const 2).aestronglyMeasurable
        (by fun_prop : Measurable
          (fun ω => (Real.exp (Y k ω - v k / 2) - 1 - Y k ω) ^ 2)).aestronglyMeasurable
      rw [this, hMk.2, hf.2.2.2.2]
    have hind1 := core_indepFun 𝓕 hYind k (hSm.mul hMm)
      (g := fun y => Real.exp (y - v k / 2) - 1 - y) (by fun_prop)
    have hcross : ∫ ω, cS Y v k ω * (cM Y v k ω * cR Y v k ω) ∂P = 0 := by
      have := hind1.integral_fun_mul_eq_mul_integral
        (hS'.mul hM').aestronglyMeasurable
        (by fun_prop : Measurable
          (fun ω => Real.exp (Y k ω - v k / 2) - 1 - Y k ω)).aestronglyMeasurable
      have e : (fun ω => cS Y v k ω * (cM Y v k ω * cR Y v k ω)) =
          fun ω => cS Y v k ω * cM Y v k ω * (Real.exp (Y k ω - v k / 2) - 1 - Y k ω) := by
        funext ω; simp only [cR, cG]; ring
      simp only [Pi.mul_apply] at this
      rw [e, this, hf.2.2.2.1, mul_zero]
    have eS : cS Y v (k+1) = fun ω => cS Y v k ω + cM Y v k ω * cR Y v k ω := by
      funext ω; simp only [cS, Finset.sum_range_succ]
    rw [eS]
    refine ⟨ih.1.add hDL, ?_⟩
    have e2 : (fun ω => (cS Y v k ω + cM Y v k ω * cR Y v k ω) ^ 2) = fun ω =>
        cS Y v k ω ^ 2 + 2 * (cS Y v k ω * (cM Y v k ω * cR Y v k ω)) +
          (cM Y v k ω * cR Y v k ω) ^ 2 := by funext ω; ring
    have hI1 : Integrable (fun ω => cS Y v k ω ^ 2) P := ih.1.integrable_sq
    have hI2 : Integrable (fun ω => 2 * (cS Y v k ω * (cM Y v k ω * cR Y v k ω))) P :=
      (ih.1.integrable_mul hDL).const_mul 2
    have hI12 : Integrable (fun ω => cS Y v k ω ^ 2 +
        2 * (cS Y v k ω * (cM Y v k ω * cR Y v k ω))) P := hI1.add hI2
    rw [e2, integral_add hI12 hDint, integral_add hI1 hI2, integral_const_mul, hcross, ih.2,
      hDval, Finset.sum_range_succ]
    ring

lemma core_bound {n : ℕ} {v : ℕ → ℝ} {V ε : ℝ} (hv0 : ∀ i, 0 ≤ v i)
    (hvε : ∀ i < n, v i ≤ ε) (hε1 : ε ≤ 1) (hV : ∑ i ∈ Finset.range n, v i = V) :
    ∑ i ∈ Finset.range n, Real.exp (∑ l ∈ Finset.range i, v l) * (Real.exp (v i) - 1 - v i)
      ≤ Real.exp V * (ε * V) := by
  have h1 : ∀ i ∈ Finset.range n, Real.exp (∑ l ∈ Finset.range i, v l) *
      (Real.exp (v i) - 1 - v i) ≤ Real.exp V * (ε * v i) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have hsum : ∑ l ∈ Finset.range i, v l ≤ V := hV ▸
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi'.le) (fun l _ _ => hv0 l)
    have hq : Real.exp (v i) - 1 - v i ≤ v i ^ 2 := by
      have := Real.abs_exp_sub_one_sub_id_le (x := v i)
        (by rw [abs_of_nonneg (hv0 i)]; linarith [hvε i hi'])
      exact (le_abs_self _).trans this
    have hq0 : 0 ≤ Real.exp (v i) - 1 - v i := by linarith [Real.add_one_le_exp (v i)]
    calc _ ≤ Real.exp V * v i ^ 2 :=
          mul_le_mul (Real.exp_le_exp.2 hsum) hq hq0 (Real.exp_pos _).le
      _ ≤ Real.exp V * (ε * v i) := by
          gcongr; nlinarith [hv0 i, hvε i hi']
  calc _ ≤ ∑ i ∈ Finset.range n, Real.exp V * (ε * v i) := Finset.sum_le_sum h1
    _ = Real.exp V * (ε * V) := by rw [← Finset.mul_sum, ← Finset.mul_sum, hV]

end Core

section Simple

lemma simple_L2F {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0}
    (H : SimpleIntegrand 𝓕 P T) : L2F 𝓕 P T H.eval := by
  refine ⟨simple_eval_progressive H, ?_⟩
  have hξ : ∀ i, MemLp (H.ξ i) 2 P := fun i => by
    refine ⟨((H.meas i).mono (𝓕.le _)).aestronglyMeasurable, ?_⟩
    have := H.sq i
    rw [← eLpNorm_two_sq] at this
    simpa using this
  let F : Ω → ℝ := fun ω => ∑ i, ‖H.ξ i ω‖
  have hF : MemLp F 2 P := memLp_finsetSum _ fun i _ => (hξ i).norm
  have hpt : ∀ s ω, ‖H.eval s ω‖ₑ ≤ ‖F ω‖ₑ := by
    intro s ω
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
    apply ENNReal.ofReal_le_ofReal
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]
    simp only [SimpleIntegrand.eval]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    split_ifs <;> simp [Real.norm_eq_abs]
  calc ∫⁻ ω, ∫⁻ s in Set.Icc (0:ℝ) T, ‖H.eval s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P
      ≤ ∫⁻ ω, ∫⁻ s in Set.Icc (0:ℝ) T, ‖F ω‖ₑ ^ 2 ∂volume ∂P := by
        gcongr with ω s; exact hpt _ _
    _ = ∫⁻ ω, ‖F ω‖ₑ ^ 2 * ENNReal.ofReal T ∂P := by
        simp [lintegral_const, Real.volume_Icc, mul_comm]
    _ = (∫⁻ ω, ‖F ω‖ₑ ^ 2 ∂P) * ENNReal.ofReal T := lintegral_mul_const' _ _ (by simp)
    _ < ⊤ := by
        refine ENNReal.mul_lt_top ?_ (by simp)
        rw [← eLpNorm_two_sq]; exact (ENNReal.pow_ne_top hF.2.ne).lt_top

variable {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ}

lemma simple_ito (hB : IsStdBrownian P B) {T : ℝ≥0} (H : SimpleIntegrand (brownianFiltration hB) P T)
    (j : Fin d) : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H.eval
      (H.integral (fun s ω => B s ω j)) := by
  refine ⟨simple_L2F H, fun t => simple_integral_adapted hB H j t, fun _ => H, ?_, fun t _ => ?_⟩
  · simp
  · simp

end Simple

section Fine

variable {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

noncomputable def bY (B : ℝ≥0 → Ω → Fin d → ℝ) (s : ℕ → ℝ≥0) (φ : ℕ → Fin d → ℝ) (i : ℕ)
    (ω : Ω) : ℝ :=
  ∑ j, φ i j * (B (s (i+1)) ω j - B (s i) ω j)

noncomputable def bv (s : ℕ → ℝ≥0) (φ : ℕ → Fin d → ℝ) (i : ℕ) : ℝ :=
  (∑ j, φ i j ^ 2) * ((s (i+1) : ℝ) - s i)

lemma bv_nonneg {s : ℕ → ℝ≥0} (hs : Monotone s) (φ : ℕ → Fin d → ℝ) (i : ℕ) :
    0 ≤ bv s φ i :=
  mul_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)
    (sub_nonneg.2 (by exact_mod_cast hs (Nat.le_succ i)))

noncomputable def uS (t : ℕ → ℝ≥0) (R k r : ℕ) : ℝ≥0 :=
  t k + (r : ℝ≥0) / ((R + 1 : ℕ) : ℝ≥0) * (t (k + 1) - t k)

noncomputable def fineS (t : ℕ → ℝ≥0) (R i : ℕ) : ℝ≥0 := uS t R (i / (R + 1)) (i % (R + 1))

variable {t : ℕ → ℝ≥0}

lemma uS_zero (R k : ℕ) : uS t R k 0 = t k := by simp [uS]

lemma uS_top (ht : Monotone t) (R k : ℕ) : uS t R k (R + 1) = t (k + 1) := by
  have h : ((R + 1 : ℕ) : ℝ≥0) ≠ 0 := by positivity
  simp only [uS, div_self h, one_mul]
  exact add_tsub_cancel_of_le (ht (Nat.le_succ k))

lemma uS_mono (R k : ℕ) : Monotone (uS t R k) := by
  intro a b hab; unfold uS; gcongr

lemma uS_coe (ht : Monotone t) (R k r : ℕ) :
    (uS t R k r : ℝ) = (t k : ℝ) + (r : ℝ) / ((R : ℝ) + 1) * ((t (k + 1) : ℝ) - t k) := by
  simp [uS, NNReal.coe_sub (ht (Nat.le_succ k))]

lemma fineS_eq (ht : Monotone t) (R k r : ℕ) (hr : r ≤ R + 1) :
    fineS t R (r + (R + 1) * k) = uS t R k r := by
  rcases Nat.lt_or_ge r (R + 1) with h | h
  · have h1 : (r + (R + 1) * k) / (R + 1) = k := by
      rw [Nat.add_mul_div_left _ _ (Nat.succ_pos R), Nat.div_eq_of_lt h, zero_add]
    have h2 : (r + (R + 1) * k) % (R + 1) = r := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
    simp only [fineS, h1, h2]
  · have hr' : r = R + 1 := le_antisymm hr h
    subst hr'
    have he : R + 1 + (R + 1) * k = 0 + (R + 1) * (k + 1) := by ring
    have h1 : (0 + (R + 1) * (k + 1)) / (R + 1) = k + 1 := by
      rw [Nat.add_mul_div_left _ _ (Nat.succ_pos R)]; simp
    have h2 : (0 + (R + 1) * (k + 1)) % (R + 1) = 0 := by
      rw [Nat.add_mul_mod_self_left, Nat.zero_mod]
    rw [he]; simp only [fineS, h1, h2]
    rw [uS_zero, uS_top ht]

lemma fineS_mono (ht : Monotone t) (R : ℕ) : Monotone (fineS t R) := by
  refine monotone_nat_of_le_succ fun i => ?_
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < R + 1 ∧ i = r + (R + 1) * k :=
    ⟨i / (R + 1), i % (R + 1), Nat.mod_lt _ (Nat.succ_pos R), (Nat.mod_add_div i (R + 1)).symm⟩
  rw [show r + (R + 1) * k + 1 = (r + 1) + (R + 1) * k by ring, fineS_eq ht R k r hr.le,
    fineS_eq ht R k (r + 1) hr]
  exact uS_mono R k (Nat.le_succ r)

lemma fineS_zero (R : ℕ) : fineS t R 0 = t 0 := by simp [fineS, uS]

lemma fineS_last (ht : Monotone t) (R N : ℕ) : fineS t R ((R + 1) * N) = t N := by
  have := fineS_eq ht R N 0 (Nat.zero_le _)
  rw [zero_add] at this; rw [this, uS_zero]

lemma sum_range_mul_eq (f : ℕ → ℝ) (N R : ℕ) :
    ∑ i ∈ Finset.range ((R + 1) * N), f i =
      ∑ k ∈ Finset.range N, ∑ r ∈ Finset.range (R + 1), f (r + (R + 1) * k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih,
      Finset.sum_range_succ (fun k => ∑ r ∈ Finset.range (R + 1), f (r + (R + 1) * k)) N]
    simp only [Nat.add_comm ((R + 1) * N)]

lemma fine_sumY (ht : Monotone t) (lam : ℕ → Fin d → ℝ) (N R : ℕ) (ω : Ω) :
    ∑ i ∈ Finset.range ((R + 1) * N), bY B (fineS t R) (fun i => lam (i / (R + 1))) i ω =
      ∑ k ∈ Finset.range N, ∑ j, lam k j * (B (t (k + 1)) ω j - B (t k) ω j) := by
  rw [sum_range_mul_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ∀ r ∈ Finset.range (R + 1),
      bY B (fineS t R) (fun i => lam (i / (R + 1))) (r + (R + 1) * k) ω =
        ∑ j, lam k j * (B (uS t R k (r + 1)) ω j - B (uS t R k r) ω j) := by
    intro r hr
    have hr' := Finset.mem_range.1 hr
    have hdiv : (r + (R + 1) * k) / (R + 1) = k := by
      rw [Nat.add_mul_div_left _ _ (Nat.succ_pos R), Nat.div_eq_of_lt hr', zero_add]
    have e1 : r + (R + 1) * k + 1 = (r + 1) + (R + 1) * k := by ring
    simp only [bY, hdiv, e1, fineS_eq ht R k r hr'.le, fineS_eq ht R k (r + 1) hr']
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  have := Finset.sum_range_sub (fun r => B (uS t R k r) ω j) (R + 1)
  rw [this, uS_top ht, uS_zero]

lemma fine_sumv (ht : Monotone t) (lam : ℕ → Fin d → ℝ) (N R : ℕ) :
    ∑ i ∈ Finset.range ((R + 1) * N), bv (fineS t R) (fun i => lam (i / (R + 1))) i =
      ∑ k ∈ Finset.range N, (∑ j, lam k j ^ 2) * ((t (k + 1) : ℝ) - t k) := by
  rw [sum_range_mul_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ∀ r ∈ Finset.range (R + 1),
      bv (fineS t R) (fun i => lam (i / (R + 1))) (r + (R + 1) * k) =
        (∑ j, lam k j ^ 2) * ((uS t R k (r + 1) : ℝ) - uS t R k r) := by
    intro r hr
    have hr' := Finset.mem_range.1 hr
    have hdiv : (r + (R + 1) * k) / (R + 1) = k := by
      rw [Nat.add_mul_div_left _ _ (Nat.succ_pos R), Nat.div_eq_of_lt hr', zero_add]
    have e1 : r + (R + 1) * k + 1 = (r + 1) + (R + 1) * k := by ring
    simp only [bv, hdiv, e1, fineS_eq ht R k r hr'.le, fineS_eq ht R k (r + 1) hr']
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  have := Finset.sum_range_sub (fun r => (uS t R k r : ℝ)) (R + 1)
  rw [this, uS_top ht, uS_zero]

lemma fine_v_eq (ht : Monotone t) (lam : ℕ → Fin d → ℝ) (R i : ℕ) :
    bv (fineS t R) (fun i => lam (i / (R + 1))) i =
      (∑ j, lam (i / (R + 1)) j ^ 2) *
        (((t (i / (R + 1) + 1) : ℝ) - t (i / (R + 1))) / ((R : ℝ) + 1)) := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < R + 1 ∧ i = r + (R + 1) * k :=
    ⟨i / (R + 1), i % (R + 1), Nat.mod_lt _ (Nat.succ_pos R), (Nat.mod_add_div i (R + 1)).symm⟩
  have hdiv : (r + (R + 1) * k) / (R + 1) = k := by
    rw [Nat.add_mul_div_left _ _ (Nat.succ_pos R), Nat.div_eq_of_lt hr, zero_add]
  have e1 : r + (R + 1) * k + 1 = (r + 1) + (R + 1) * k := by ring
  simp only [bv, hdiv, e1, fineS_eq ht R k r hr.le, fineS_eq ht R k (r + 1) hr,
    uS_coe ht]
  have : (R : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  push_cast
  ring

end Fine

section RepB

variable {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ}
  {T : ℝ≥0}

variable (hB : IsStdBrownian P B)
include hB

lemma bY_meas {s : ℕ → ℝ≥0} (hs : Monotone s) (φ : ℕ → Fin d → ℝ) (i : ℕ) :
    Measurable[brownianFiltration hB (s (i+1))] (bY B s φ i) := by
  have h1 : Measurable[brownianFiltration hB (s (i+1))] (B (s (i+1))) :=
    (bm_measurable_filtration hB le_rfl).measurable
  have h2 : Measurable[brownianFiltration hB (s (i+1))] (B (s i)) :=
    (bm_measurable_filtration hB (hs (Nat.le_succ i))).measurable
  unfold bY
  refine Finset.measurable_sum _ fun j _ => ?_
  exact measurable_const.mul
    (((measurable_pi_apply j).comp h1).sub ((measurable_pi_apply j).comp h2))

lemma bY_indep {s : ℕ → ℝ≥0} (hs : Monotone s) (φ : ℕ → Fin d → ℝ) (i : ℕ) :
    Indep (brownianFiltration hB (s i)) (MeasurableSpace.comap (bY B s φ i) inferInstance) P := by
  refine indep_of_indep_of_le_right (bm_indep_increment hB (hs (Nat.le_succ i))) ?_
  have hL : Measurable (fun x : Fin d → ℝ => ∑ j, φ i j * x j) := by fun_prop
  have e : bY B s φ i =
      (fun x : Fin d → ℝ => ∑ j, φ i j * x j) ∘ (fun ω => B (s (i+1)) ω - B (s i) ω) := by
    funext ω; simp [bY]
  rw [e]
  exact (hL.comp (comap_measurable _)).comap_le

lemma bY_mgf {s : ℕ → ℝ≥0} (hs : Monotone s) (φ : ℕ → Fin d → ℝ) (i : ℕ) (t : ℝ) :
    mgf (bY B s φ i) P t = Real.exp (bv s φ i * t ^ 2 / 2) := by
  have hle : s i ≤ s (i+1) := hs (Nat.le_succ i)
  have hm : ∀ j, Measurable (fun ω => B (s (i+1)) ω j - B (s i) ω j) := fun j =>
    ((measurable_pi_apply j).comp (hB.meas _)).sub ((measurable_pi_apply j).comp (hB.meas _))
  have := gauss_mgf (bm_increment_iIndep hB hle) hm (bm_increment_law hB hle) (φ i) t
  have e : bv s φ i = (∑ j, φ i j ^ 2) * ((s (i+1) - s i : ℝ≥0) : ℝ) := by
    simp [bv, NNReal.coe_sub hle]
  rw [e]; exact this

lemma rep_fine {n : ℕ} {s : ℕ → ℝ≥0} (hs : Monotone s) (h0 : s 0 = 0) (hn : s n = T)
    (φ : ℕ → Fin d → ℝ) :
    Rep hB T (fun ω => 1 + ∑ i ∈ Finset.range n,
      cM (bY B s φ) (bv s φ) i ω * bY B s φ i ω) := by
  have hle : ∀ k ≤ n, s k ≤ T := fun k hk => hn ▸ hs hk
  have hMm : ∀ i, Measurable[brownianFiltration hB (s i)] (cM (bY B s φ) (bv s φ) i) :=
    cM_meas (brownianFiltration hB) hs (bY_meas hB hs φ)
  have hMsq := cM_sq (brownianFiltration hB) hs (bY_meas hB hs φ) (bY_indep hB hs φ)
    (bY_mgf hB hs φ)
  have hML : ∀ i, MemLp (cM (bY B s φ) (bv s φ) i) 2 P := fun i =>
    (memLp_two_iff_integrable_sq ((hMm i).mono ((brownianFiltration hB).le _)
      le_rfl).aestronglyMeasurable).2 (hMsq i).1
  let H : Fin d → SimpleIntegrand (brownianFiltration hB) P T := fun j =>
    { r := n
      t := fun i => s i
      mono := fun a b hab => hs (Fin.le_iff_val_le_val.1 hab)
      start := by simp [h0]
      finish := by simp [hn]
      ξ := fun i ω => φ i j * cM (bY B s φ) (bv s φ) i ω
      meas := fun i => (measurable_const.mul (hMm i)).stronglyMeasurable
      sq := fun i => by
        have : MemLp (fun ω => φ i j * cM (bY B s φ) (bv s φ) i ω) 2 P := (hML i).const_mul _
        rw [← eLpNorm_two_sq]; exact (ENNReal.pow_ne_top this.2.ne).lt_top }
  refine ⟨1, fun j => (H j).eval, fun j => (H j).integral (fun s ω => B s ω j),
    fun j => simple_ito hB (H j) j, Eventually.of_forall fun ω => ?_⟩
  simp only [H, SimpleIntegrand.integral]
  congr 1
  have hL : ∀ i ∈ Finset.range n, cM (bY B s φ) (bv s φ) i ω * bY B s φ i ω =
      ∑ j, φ i j * cM (bY B s φ) (bv s φ) i ω * (B (s (i+1)) ω j - B (s i) ω j) := by
    intro i _; simp only [bY, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun i => φ i j * cM (bY B s φ) (bv s φ) i ω *
    (B (s (i+1)) ω j - B (s i) ω j)) n]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.val_succ, Fin.val_castSucc, min_eq_left (hle (i + 1) i.isLt),
    min_eq_left (hle i i.isLt.le)]

omit hB in
lemma enn_sqrt_tendsto {f : ℕ → ℝ≥0∞} (h : Tendsto (fun n => f n ^ 2) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  have key : ∀ x : ℝ≥0∞, (x ^ 2) ^ (1 / 2 : ℝ) = x := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp h
  simp only [Function.comp_def, key] at this
  rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at this

lemma rep_exp {N : ℕ} {t : ℕ → ℝ≥0} (ht : Monotone t) (ht0 : t 0 = 0) (htN : t N = T)
    (lam : ℕ → Fin d → ℝ) :
    Rep hB T (fun ω => Real.exp (∑ k ∈ Finset.range N,
      ∑ j, lam k j * (B (t (k+1)) ω j - B (t k) ω j))) := by
  set V : ℝ := ∑ k ∈ Finset.range N, (∑ j, lam k j ^ 2) * ((t (k+1) : ℝ) - t k) with hVdef
  have ha0 : ∀ k, 0 ≤ (∑ j, lam k j ^ 2) * ((t (k+1) : ℝ) - t k) := fun k =>
    mul_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)
      (sub_nonneg.2 (by exact_mod_cast ht (Nat.le_succ k)))
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun k _ => ha0 k
  let Z : Ω → ℝ := fun ω => ∑ k ∈ Finset.range N, ∑ j, lam k j * (B (t (k+1)) ω j - B (t k) ω j)
  let η : Ω → ℝ := fun ω => Real.exp (Z ω - V / 2)
  let s : ℕ → ℕ → ℝ≥0 := fun R => fineS t R
  let φ : ℕ → ℕ → Fin d → ℝ := fun R i => lam (i / (R + 1))
  have hs : ∀ R, Monotone (s R) := fun R => fineS_mono ht R
  have hs0 : ∀ R, s R 0 = 0 := fun R => by simp only [s, fineS_zero, ht0]
  have hsn : ∀ R, s R ((R + 1) * N) = T := fun R => by simp only [s, fineS_last ht, htN]
  have hMη : ∀ R, cM (bY B (s R) (φ R)) (bv (s R) (φ R)) ((R + 1) * N) = η := by
    intro R; funext ω
    simp only [cM, cG, η]
    rw [← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.sum_div]
    simp only [s, φ, fine_sumY ht, fine_sumv ht, Z, V]
  have hMsq0 := cM_sq (brownianFiltration hB) (hs 0) (bY_meas hB (hs 0) (φ 0))
    (bY_indep hB (hs 0) (φ 0)) (bY_mgf hB (hs 0) (φ 0)) ((0 + 1) * N)
  have hMm0 := cM_meas (brownianFiltration hB) (hs 0) (bY_meas hB (hs 0) (φ 0))
    (v := bv (s 0) (φ 0)) ((0 + 1) * N)
  have hηL : MemLp η 2 P := by
    rw [← hMη 0]
    exact (memLp_two_iff_integrable_sq (hMm0.mono ((brownianFiltration hB).le _)
      le_rfl).aestronglyMeasurable).2 hMsq0.1
  let ηs : ℕ → Ω → ℝ := fun R ω => 1 + ∑ i ∈ Finset.range ((R + 1) * N),
    cM (bY B (s R) (φ R)) (bv (s R) (φ R)) i ω * bY B (s R) (φ R) i ω
  have hrep : ∀ R, Rep hB T (ηs R) := fun R => rep_fine hB (hs R) (hs0 R) (hsn R) (φ R)
  have hcore := fun R => cS_sq (brownianFiltration hB) (hs R) (bY_meas hB (hs R) (φ R))
    (bY_indep hB (hs R) (φ R)) (bY_mgf hB (hs R) (φ R)) ((R + 1) * N)
  have hdiff : ∀ R, ηs R - η =
      fun ω => -cS (bY B (s R) (φ R)) (bv (s R) (φ R)) ((R + 1) * N) ω := by
    intro R; funext ω
    rw [Pi.sub_apply, ← hMη R, cM_identity]
    simp only [ηs]; ring
  have hnorm : ∀ R, eLpNorm (ηs R - η) 2 P ^ 2 = ENNReal.ofReal
      (∫ ω, cS (bY B (s R) (φ R)) (bv (s R) (φ R)) ((R + 1) * N) ω ^ 2 ∂P) := by
    intro R
    rw [hdiff R, ofReal_integral_sq (hcore R).1]
    have : (fun ω => -cS (bY B (s R) (φ R)) (bv (s R) (φ R)) ((R + 1) * N) ω) =
      -(cS (bY B (s R) (φ R)) (bv (s R) (φ R)) ((R + 1) * N)) := rfl
    rw [this, eLpNorm_neg]
  have hupper : Tendsto (fun R : ℕ => ENNReal.ofReal
      (Real.exp V * V ^ 2 * (1 / ((R : ℝ) + 1)))) atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (Real.exp V * V ^ 2)
    rw [mul_zero] at this
    simpa using ENNReal.tendsto_ofReal this
  have hbd : ∀ᶠ R : ℕ in atTop, eLpNorm (ηs R - η) 2 P ^ 2 ≤
      ENNReal.ofReal (Real.exp V * V ^ 2 * (1 / ((R : ℝ) + 1))) := by
    filter_upwards [eventually_ge_atTop ⌈V⌉₊] with R hR
    rw [hnorm R]
    apply ENNReal.ofReal_le_ofReal
    rw [(hcore R).2]
    have hR1 : (0 : ℝ) < (R : ℝ) + 1 := by positivity
    have hε1 : V / ((R : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hR1]
      have : V ≤ (R : ℝ) := (Nat.le_ceil V).trans (by exact_mod_cast hR)
      linarith
    have hvε : ∀ i < (R + 1) * N, bv (s R) (φ R) i ≤ V / ((R : ℝ) + 1) := by
      intro i hi
      have hk : i / (R + 1) < N := by
        rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos R)]; linarith [hi]
      simp only [s, φ]
      rw [fine_v_eq ht, ← mul_div_assoc]
      gcongr
      exact Finset.single_le_sum (f := fun k => (∑ j, lam k j ^ 2) * ((t (k+1) : ℝ) - t k))
        (fun k _ => ha0 k) (Finset.mem_range.2 hk)
    have hVsum : ∑ i ∈ Finset.range ((R + 1) * N), bv (s R) (φ R) i = V := by
      simp only [s, φ]; rw [fine_sumv ht]
    refine (core_bound (bv_nonneg (hs R) (φ R)) hvε hε1 hVsum).trans (le_of_eq ?_)
    field_simp
  have hsq : Tendsto (fun R => eLpNorm (ηs R - η) 2 P ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun R => zero_le) hbd
  have hηrep : Rep hB T η := rep_closed hB hrep hηL (enn_sqrt_tendsto hsq)
  refine rep_congr hB (rep_smul hB hηrep (Real.exp (V / 2))) (Eventually.of_forall fun ω => ?_)
  simp only [η]
  rw [← Real.exp_add]; congr 1; ring

end RepB

section Ortho

lemma lin_expand {N d : ℕ} (L : StrongDual ℝ (Fin N → Fin d → ℝ)) (z : Fin N → Fin d → ℝ) :
    L z = ∑ k, ∑ j, L (Pi.single k (Pi.single j (1:ℝ))) * z k j := by
  have hz : z = ∑ k, ∑ j, z k j •
      (Pi.single k (Pi.single j (1:ℝ) : Fin d → ℝ) : Fin N → Fin d → ℝ) := by
    ext k j; simp [Finset.sum_apply, Pi.single_apply, ite_apply, Finset.sum_ite_eq]
  conv_lhs => rw [hz]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma measure_eq_of_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ L : StrongDual ℝ E, Integrable (fun x => Real.exp (L x)) μ)
    (h : ∀ L : StrongDual ℝ E, ∫ x, Real.exp (L x) ∂μ = ∫ x, Real.exp (L x) ∂ν) : μ = ν := by
  apply Measure.ext_of_charFunDual
  funext L
  have hLm : Measurable L := L.continuous.measurable
  have hmap : μ.map L = ν.map L := by
    have hm : mgf id (μ.map L) = mgf id (ν.map L) := by
      funext u
      simp only [mgf, id]
      rw [integral_map hLm.aemeasurable
          (by fun_prop : Measurable fun x : ℝ => Real.exp (u * x)).aestronglyMeasurable,
        integral_map hLm.aemeasurable
          (by fun_prop : Measurable fun x : ℝ => Real.exp (u * x)).aestronglyMeasurable]
      have := h (u • L)
      simpa using this
    have key : ∀ (ρ : Measure E) [IsFiniteMeasure ρ], ρ = 0 ↔ ρ.real Set.univ = 0 :=
      fun ρ _ => by simp [Measure.real, ENNReal.toReal_eq_zero_iff, measure_ne_top]
    have h1 : μ.real Set.univ = ν.real Set.univ := by
      have := h 0; simpa using this
    have h0 : μ.map L = 0 ↔ ν.map L = 0 := by
      rw [Measure.map_eq_zero_iff hLm.aemeasurable, Measure.map_eq_zero_iff hLm.aemeasurable,
        key μ, key ν, h1]
    have hS : integrableExpSet id (μ.map L) = Set.univ := by
      ext u
      simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true, id]
      rw [integrable_map_measure
        (by fun_prop : Measurable fun x : ℝ => Real.exp (u * x)).aestronglyMeasurable
        hLm.aemeasurable]
      simpa [Function.comp_def] using hμ (u • L)
    have hc := eqOn_complexMGF_of_mgf' hm h0
    apply Measure.ext_of_complexMGF_id_eq
    funext z
    exact hc (by simp [hS])
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one, hmap]

variable {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ}
  {T : ℝ≥0}

variable (hB : IsStdBrownian P B)
include hB

lemma ortho_preimage (X : Ω → ℝ) (hX : MemLp X 2 P)
    (horth : ∀ η, Rep hB T η → ∫ ω, X ω * η ω ∂P = 0)
    {N : ℕ} {t : ℕ → ℝ≥0} (ht : Monotone t) (ht0 : t 0 = 0) (htN : t N = T)
    {S : Set (Fin N → Fin d → ℝ)} (hS : MeasurableSet S) :
    ∫ ω in (fun ω (k : Fin N) (j : Fin d) => B (t ((k : ℕ) + 1)) ω j - B (t (k : ℕ)) ω j) ⁻¹' S,
      X ω ∂P = 0 := by
  set Z : Ω → (Fin N → Fin d → ℝ) :=
    fun ω (k : Fin N) (j : Fin d) => B (t ((k : ℕ) + 1)) ω j - B (t (k : ℕ)) ω j with hZdef
  have hZ : Measurable Z := by
    refine measurable_pi_lambda _ fun k => measurable_pi_lambda _ fun j => ?_
    exact ((measurable_pi_apply j).comp (hB.meas _)).sub
      ((measurable_pi_apply j).comp (hB.meas _))
  set Xm := hX.1.mk X with hXmdef
  have hXm : StronglyMeasurable Xm := hX.1.stronglyMeasurable_mk
  have hXX : X =ᵐ[P] Xm := hX.1.ae_eq_mk
  have hXmL : MemLp Xm 2 P := hX.ae_eq hXX
  have hexpRep : ∀ L : StrongDual ℝ (Fin N → Fin d → ℝ),
      Rep hB T (fun ω => Real.exp (L (Z ω))) := by
    intro L
    let lam : ℕ → Fin d → ℝ := fun k j =>
      if h : k < N then L (Pi.single ⟨k, h⟩ (Pi.single j (1:ℝ))) else 0
    have := rep_exp hB ht ht0 htN lam
    refine rep_congr hB this (Eventually.of_forall fun ω => ?_)
    simp only
    congr 1
    rw [lin_expand L (Z ω), ← Fin.sum_univ_eq_sum_range
      (fun k => ∑ j, lam k j * (B (t (k+1)) ω j - B (t k) ω j)) N]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    simp [lam, k.isLt, hZdef]
  have hexpL2 : ∀ L : StrongDual ℝ (Fin N → Fin d → ℝ),
      MemLp (fun ω => Real.exp (L (Z ω))) 2 P := fun L => rep_memLp hB (hexpRep L)
  have hint0 : ∀ L : StrongDual ℝ (Fin N → Fin d → ℝ),
      ∫ ω, Xm ω * Real.exp (L (Z ω)) ∂P = 0 := fun L => by
    have := horth _ (hexpRep L)
    rwa [integral_congr_ae (f := fun ω => X ω * Real.exp (L (Z ω)))
      (g := fun ω => Xm ω * Real.exp (L (Z ω))) (hXX.mono fun ω h => by simp only [h])] at this
  have hXe : ∀ L : StrongDual ℝ (Fin N → Fin d → ℝ),
      Integrable (fun ω => Xm ω * Real.exp (L (Z ω))) P := fun L =>
    hXmL.integrable_mul (hexpL2 L)
  let f1 : Ω → ℝ≥0 := fun ω => (Xm ω).toNNReal
  let f2 : Ω → ℝ≥0 := fun ω => (-Xm ω).toNNReal
  have hf1 : Measurable f1 := hXm.measurable.real_toNNReal
  have hf2 : Measurable f2 := hXm.measurable.neg.real_toNNReal
  have hfin : ∀ f : Ω → ℝ≥0, (∀ ω, (f ω : ℝ) ≤ |Xm ω|) →
      IsFiniteMeasure (P.withDensity fun ω => (f ω : ℝ≥0∞)) := by
    intro f hf
    refine isFiniteMeasure_withDensity ?_
    refine ne_top_of_le_ne_top (LT.lt.ne (hXmL.integrable one_le_two).2) ?_
    refine lintegral_mono fun ω => ?_
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hf ω)
  have hb1 : ∀ ω, (f1 ω : ℝ) ≤ |Xm ω| := fun ω => by
    simp only [f1, Real.coe_toNNReal']; exact max_le (le_abs_self _) (abs_nonneg _)
  have hb2 : ∀ ω, (f2 ω : ℝ) ≤ |Xm ω| := fun ω => by
    simp only [f2, Real.coe_toNNReal']; exact max_le (neg_le_abs _) (abs_nonneg _)
  have := hfin f1 hb1
  have := hfin f2 hb2
  have hI : ∀ f : Ω → ℝ≥0, Measurable f → (∀ ω, (f ω : ℝ) ≤ |Xm ω|) →
      ∀ L : StrongDual ℝ (Fin N → Fin d → ℝ),
      Integrable (fun x => Real.exp (L x)) ((P.withDensity fun ω => (f ω : ℝ≥0∞)).map Z) ∧
      ∫ x, Real.exp (L x) ∂((P.withDensity fun ω => (f ω : ℝ≥0∞)).map Z) =
        ∫ ω, (f ω : ℝ) * Real.exp (L (Z ω)) ∂P ∧
      Integrable (fun ω => (f ω : ℝ) * Real.exp (L (Z ω))) P := by
    intro f hf hfb L
    have hLm : Measurable fun x : Fin N → Fin d → ℝ => Real.exp (L x) :=
      Real.measurable_exp.comp L.continuous.measurable
    have hint : Integrable (fun ω => (f ω : ℝ) * Real.exp (L (Z ω))) P := by
      refine (hXe L).mono ((hf.coe_nnreal_real.mul
        (hLm.comp hZ)).aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
      rw [norm_mul, norm_mul]
      gcongr
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
      exact hfb ω
    refine ⟨?_, ?_, hint⟩
    · rw [integrable_map_measure hLm.aestronglyMeasurable hZ.aemeasurable,
        integrable_withDensity_iff_integrable_smul hf]
      simpa [Function.comp_def, NNReal.smul_def] using hint
    · rw [integral_map hZ.aemeasurable hLm.aestronglyMeasurable,
        integral_withDensity_eq_integral_smul hf]
      simp [NNReal.smul_def]
  have heq : (P.withDensity fun ω => (f1 ω : ℝ≥0∞)).map Z =
      (P.withDensity fun ω => (f2 ω : ℝ≥0∞)).map Z := by
    refine measure_eq_of_exp _ _ (fun L => (hI f1 hf1 hb1 L).1) (fun L => ?_)
    rw [(hI f1 hf1 hb1 L).2.1, (hI f2 hf2 hb2 L).2.1]
    have hd : ∀ ω, (f1 ω : ℝ) * Real.exp (L (Z ω)) =
        Xm ω * Real.exp (L (Z ω)) + (f2 ω : ℝ) * Real.exp (L (Z ω)) := by
      intro ω
      simp only [f1, f2, Real.coe_toNNReal']
      rcases le_total 0 (Xm ω) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have hint2 : Integrable (fun ω => (f2 ω : ℝ) * Real.exp (L (Z ω))) P :=
      (hI f2 hf2 hb2 L).2.2
    simp_rw [hd]
    rw [integral_add (hXe L) hint2, hint0 L, zero_add]

  have hS1 := congrArg (fun μ => μ S) heq
  rw [Measure.map_apply hZ hS, Measure.map_apply hZ hS, withDensity_apply _ (hZ hS),
    withDensity_apply _ (hZ hS)] at hS1
  have hA : MeasurableSet (Z ⁻¹' S) := hZ hS
  rw [integral_congr_ae (ae_restrict_of_ae hXX)]
  have hsplit : ∀ ω, Xm ω = (f1 ω : ℝ) - (f2 ω : ℝ) := by
    intro ω
    simp only [f1, f2, Real.coe_toNNReal']
    rcases le_total 0 (Xm ω) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hi1 : Integrable (fun ω => (f1 ω : ℝ)) P :=
    (hXmL.integrable one_le_two).mono hf1.coe_nnreal_real.aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]; exact hb1 ω)
  have hi2 : Integrable (fun ω => (f2 ω : ℝ)) P :=
    (hXmL.integrable one_le_two).mono hf2.coe_nnreal_real.aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]; exact hb2 ω)
  simp_rw [hsplit]
  rw [integral_sub hi1.integrableOn hi2.integrableOn,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => NNReal.coe_nonneg _)
      hf1.coe_nnreal_real.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => NNReal.coe_nonneg _)
      hf2.coe_nnreal_real.aestronglyMeasurable]
  simp only [ENNReal.ofReal_coe_nnreal]
  rw [hS1, sub_self]

lemma ortho_finite (X : Ω → ℝ) (hX : MemLp X 2 P)
    (horth : ∀ η, Rep hB T η → ∫ ω, X ω * η ω ∂P = 0)
    (F : Finset ℝ≥0) (hF : ∀ s ∈ F, s ≤ T) {A : Set Ω}
    (hA : MeasurableSet[⨆ s ∈ F, MeasurableSpace.comap (B s) inferInstance] A) :
    ∫ ω in A, X ω ∂P = 0 := by
  classical
  set G : Finset ℝ≥0 := insert 0 (insert T F) with hG
  have hkpos : 0 < G.card := Finset.card_pos.2 ⟨0, by simp [hG]⟩
  have hGT : ∀ s ∈ G, s ≤ T := by
    intro s hs; simp only [hG, Finset.mem_insert] at hs
    rcases hs with rfl | rfl | hs
    · exact zero_le
    · exact le_rfl
    · exact hF s hs
  let t : ℕ → ℝ≥0 := fun i => if h : i < G.card then G.orderEmbOfFin rfl ⟨i, h⟩ else T
  have ht : Monotone t := by
    intro i i' hii'
    simp only [t]
    split_ifs with h1 h2 h2
    · exact (G.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.2 hii')
    · exact hGT _ (G.orderEmbOfFin_mem rfl _)
    · omega
    · exact le_rfl
  have ht0 : t 0 = 0 := by
    simp only [t, dif_pos hkpos]
    rw [Finset.orderEmbOfFin_zero rfl hkpos]
    exact le_antisymm (Finset.min'_le _ _ (by simp [hG])) zero_le
  set N := G.card - 1 with hN
  have htN : t N = T := by
    simp only [t, hN, dif_pos (Nat.sub_lt hkpos one_pos)]
    rw [Finset.orderEmbOfFin_last rfl hkpos]
    exact le_antisymm (Finset.max'_le _ _ _ hGT) (Finset.le_max' _ _ (by simp [hG]))
  have hcover : ∀ s ∈ F, ∃ i : Fin (N + 1), t i = s := by
    intro s hs
    have : s ∈ Set.range (G.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; simp [hG, hs]
    obtain ⟨i, hi⟩ := this
    refine ⟨⟨i, by omega⟩, ?_⟩
    simpa [t, i.isLt] using hi
  let W : Ω → (Fin (N + 1) → Fin d → ℝ) := fun ω i => B (t i) ω
  have hle : (⨆ s ∈ F, MeasurableSpace.comap (B s) inferInstance) ≤
      MeasurableSpace.comap W inferInstance := by
    refine iSup₂_le fun s hs => ?_
    obtain ⟨i, hi⟩ := hcover s hs
    have : Measurable[MeasurableSpace.comap W inferInstance] (B s) := by
      rw [← hi]; exact (measurable_pi_apply i).comp (comap_measurable W)
    exact this.comap_le
  obtain ⟨S', hS', hWS⟩ := MeasurableSpace.measurableSet_comap.1 (hle A hA)
  let Z : Ω → (Fin N → Fin d → ℝ) :=
    fun ω (k : Fin N) (j : Fin d) => B (t ((k : ℕ) + 1)) ω j - B (t (k : ℕ)) ω j
  let Φ : (Fin N → Fin d → ℝ) → (Fin (N + 1) → Fin d → ℝ) := fun z i =>
    ∑ k ∈ Finset.range i, (if h : k < N then z ⟨k, h⟩ else 0)
  have hΦ : Measurable Φ := by
    refine measurable_pi_lambda _ fun i => ?_
    refine Finset.measurable_sum _ fun k _ => ?_
    by_cases h : k < N
    · simp only [h, dif_pos]; exact measurable_pi_apply _
    · simp only [h, dif_neg, not_false_eq_true]; exact measurable_const
  have hB0 : ∀ᵐ ω ∂P, B 0 ω = 0 := by
    have : ∀ j, ∀ᵐ ω ∂P, B 0 ω j = 0 := fun j => by
      simpa using (hB.brownian j).eval_zero_ae_eq_zero
    filter_upwards [ae_all_iff.2 this] with ω hω
    funext j; exact hω j
  have hWZ : W =ᵐ[P] Φ ∘ Z := by
    filter_upwards [hB0] with ω hω
    funext i j
    simp only [W, Φ, Function.comp, Finset.sum_apply]
    have hterm : ∀ k ∈ Finset.range (i : ℕ),
        (if h : k < N then Z ω ⟨k, h⟩ else 0) j = B (t (k + 1)) ω j - B (t k) ω j := by
      intro k hk
      have hkN : k < N := lt_of_lt_of_le (Finset.mem_range.1 hk) (Nat.lt_succ_iff.1 i.isLt)
      simp [hkN, Z]
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun k => B (t k) ω j), ht0, hω]
    simp
  have hA' : A =ᵐ[P] Z ⁻¹' (Φ ⁻¹' S') := by
    rw [← hWS]; exact hWZ.preimage S'
  rw [setIntegral_congr_set hA']
  exact ortho_preimage hB X hX horth ht ht0 htN (hΦ hS')

lemma ortho_ae_zero (X : Ω → ℝ) (hX : MemLp X 2 P)
    (hXm : AEStronglyMeasurable[brownianFiltration hB T] X P)
    (horth : ∀ η, Rep hB T η → ∫ ω, X ω * η ω ∂P = 0) : X =ᵐ[P] 0 := by
  have hm : brownianFiltration hB T ≤ mΩ := (brownianFiltration hB).le T
  have hXint : Integrable X P := hX.integrable one_le_two
  have hXtot : ∫ ω, X ω ∂P = 0 := by
    have := horth _ (rep_const hB 1); simpa using this
  have hset : ∀ A, MeasurableSet[brownianFiltration hB T] A → ∫ ω in A, X ω ∂P = 0 := by
    let π : Set (Set Ω) := {A | ∃ F : Finset ℝ≥0, (∀ s ∈ F, s ≤ T) ∧
      MeasurableSet[⨆ s ∈ F, MeasurableSpace.comap (B s) inferInstance] A}
    have hπ : IsPiSystem π := by
      classical
      rintro A ⟨F, hF, hA⟩ A' ⟨F', hF', hA'⟩ _
      refine ⟨F ∪ F', fun s hs => ?_, ?_⟩
      · rcases Finset.mem_union.1 hs with h | h
        · exact hF s h
        · exact hF' s h
      · have h1 : (⨆ s ∈ F, MeasurableSpace.comap (B s) inferInstance) ≤
            ⨆ s ∈ F ∪ F', MeasurableSpace.comap (B s) inferInstance :=
          biSup_mono fun s hs => Finset.mem_union_left _ hs
        have h2 : (⨆ s ∈ F', MeasurableSpace.comap (B s) inferInstance) ≤
            ⨆ s ∈ F ∪ F', MeasurableSpace.comap (B s) inferInstance :=
          biSup_mono fun s hs => Finset.mem_union_right _ hs
        exact (h1 A hA).inter (h2 A' hA')
    have hgen : brownianFiltration hB T = MeasurableSpace.generateFrom π := by
      apply le_antisymm
      · show (⨆ j ≤ T, MeasurableSpace.comap (B j) inferInstance) ≤ _
        refine iSup₂_le fun j hj => ?_
        intro A hA
        refine MeasurableSpace.measurableSet_generateFrom ⟨{j}, by simpa using hj, ?_⟩
        exact (le_iSup₂ (f := fun s (_ : s ∈ ({j} : Finset ℝ≥0)) =>
          MeasurableSpace.comap (B s) inferInstance) j (Finset.mem_singleton_self j)) A hA
      · refine MeasurableSpace.generateFrom_le fun A ⟨F, hF, hA⟩ => ?_
        have : (⨆ s ∈ F, MeasurableSpace.comap (B s) inferInstance) ≤
            brownianFiltration hB T :=
          iSup₂_le fun s hs =>
            le_iSup₂ (f := fun j (_ : j ≤ T) => MeasurableSpace.comap (B j) inferInstance) s
              (hF s hs)
        exact this A hA
    refine fun A hA => MeasurableSpace.induction_on_inter
      (C := fun A _ => ∫ ω in A, X ω ∂P = 0) hgen hπ ?_ ?_ ?_ ?_ A hA
    · simp
    · rintro A ⟨F, hF, hA⟩
      exact ortho_finite hB X hX horth F hF hA
    · intro A hAm hA0
      have := integral_add_compl (hm A hAm) hXint
      rw [hA0, hXtot, zero_add] at this
      exact this
    · intro f hdisj hfm hf0
      rw [integral_iUnion (fun i => hm _ (hfm i)) hdisj hXint.integrableOn]
      simp [hf0]
  have hXm' := hXm.stronglyMeasurable_mk
  have hXX' : X =ᵐ[P] hXm.mk X := hXm.ae_eq_mk
  have h0 : hXm.mk X =ᵐ[P.trim hm] 0 := by
    refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun s hs _ => ?_)
      (fun s hs _ => ?_)
    · exact ((hXint.congr hXX').trim hm hXm').integrableOn
    · rw [← setIntegral_trim hm hXm' hs, ← hset s hs]
      exact integral_congr_ae (ae_restrict_of_ae hXX'.symm)
  exact hXX'.trans (ae_eq_of_ae_eq_trim h0)

lemma rep_all (ξ : Ω → ℝ) (hξm : AEStronglyMeasurable[brownianFiltration hB T] ξ P)
    (hξ : MemLp ξ 2 P) : Rep hB T ξ := by
  let S : Submodule ℝ (Lp ℝ 2 P) :=
    { carrier := {f | Rep hB T (f : Ω → ℝ)}
      add_mem' := fun {f g} hf hg => rep_congr hB (rep_add hB hf hg) (Lp.coeFn_add f g)
      zero_mem' := rep_congr hB (rep_const hB 0) (Lp.coeFn_zero _ _ _)
      smul_mem' := fun a f hf => rep_congr hB (rep_smul hB hf a) (Lp.coeFn_smul a f) }
  have hSc : IsClosed (S : Set (Lp ℝ 2 P)) := by
    refine isClosed_of_closure_subset fun f hf => ?_
    obtain ⟨fs, hfs, hlim⟩ := mem_closure_iff_seq_limit.1 hf
    show Rep hB T (f : Ω → ℝ)
    exact rep_closed hB (fun n => hfs n) (Lp.memLp f)
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hlim)
  have : CompleteSpace S := hSc.completeSpace_coe
  obtain ⟨y, hy, z, hz, hdec⟩ := Submodule.exists_add_mem_mem_orthogonal (K := S) (hξ.toLp ξ)
  have hyRep : Rep hB T (y : Ω → ℝ) := hy
  have hzF : AEStronglyMeasurable[brownianFiltration hB T] (z : Ω → ℝ) P := by
    have hz' : (z : Ω → ℝ) =ᵐ[P] fun ω => ξ ω - y ω := by
      have h1 : z = hξ.toLp ξ - y := by rw [hdec]; abel
      filter_upwards [Lp.coeFn_sub (hξ.toLp ξ) y, MemLp.coeFn_toLp hξ] with ω h2 h3
      rw [h1, h2, Pi.sub_apply, h3]
    exact (hξm.sub (rep_aesm hB hyRep)).congr hz'.symm
  have hzorth : ∀ η, Rep hB T η → ∫ ω, z ω * η ω ∂P = 0 := by
    intro η hη
    have hηL := rep_memLp hB hη
    have hmem : hηL.toLp η ∈ S := rep_congr hB hη (MemLp.coeFn_toLp hηL)
    have := (Submodule.mem_orthogonal S z).1 hz _ hmem
    rw [L2.inner_def] at this
    rw [← this]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hηL] with ω h
    simp [h, mul_comm]
  have hz0 := ortho_ae_zero hB z (Lp.memLp z) hzF hzorth
  refine rep_congr hB hyRep ?_
  filter_upwards [MemLp.coeFn_toLp hξ, Lp.coeFn_add y z, hz0] with ω h1 h2 h3
  rw [← h1, hdec, h2, Pi.add_apply, h3, Pi.zero_apply, add_zero]

end Ortho

end MRT

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0}

theorem mrt (hB : IsStdBrownian P B) (ξ : Ω → ℝ)
    (hξm : StronglyMeasurable[brownianFiltration hB T] ξ) (hξ : MemLp ξ 2 P) :
    ∃ (K J : Fin d → ℝ≥0 → Ω → ℝ),
      (∀ j, IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) (K j) (J j)) ∧
      ξ =ᵐ[P] fun ω => (∫ ω', ξ ω' ∂P) + ∑ j, J j T ω := by
  obtain ⟨c, K, J, hJ, hξe⟩ := MRT.rep_all hB ξ hξm.aestronglyMeasurable hξ
  have hc := MRT.rep_c_eq hB hJ hξe
  exact ⟨K, J, hJ, by rw [hc]; exact hξe⟩

end Peng1990.SMP
end

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0} (hB : Peng1990.SMP.IsStdBrownian P B) (ξ : Ω → ℝ) (hξm : StronglyMeasurable[Peng1990.SMP.brownianFiltration hB T] ξ)
  (hξ : MemLp ξ 2 P) :
    ∃ (K J : Fin d → ℝ≥0 → Ω → ℝ),
      (∀ j, IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) (K j) (J j)) ∧
      ξ =ᵐ[P] fun ω => (∫ ω', ξ ω' ∂P) + ∑ j, J j T ω := by
  apply Peng1990.SMP.mrt <;> assumption

