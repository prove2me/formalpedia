-- Prove2me | solution 1 for SwitchingRegret.Dyadic.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:57:10.241361+00:00
-- url     : https://prove2.me/submissions/802b5a47-aa7b-4ee3-9b92-46b9a7378d29

import Theorems.hex_2f.hex_11.Thm_SwitchingRegret_Dyadic_dyadic_counts
import Theorems.hex_bc.hex_f9.Thm_SwitchingRegret_Dyadic_constants_facts

open MeasureTheory

namespace SwitchingRegret.Dyadic.L46

instance L46_uniform01_prob : IsProbabilityMeasure uniform01 :=
  ⟨by simp [uniform01, Real.volume_Ioo]⟩

lemma L46_g_meas (c : ℝ) : Measurable (fun u : ℝ => min (c / u) 1) :=
  (measurable_const.div measurable_id).min measurable_const

lemma L46_g_bound_ae (c : ℝ) (hc : 0 < c) : ∀ᵐ u ∂uniform01, ‖min (c / u) 1‖ ≤ 1 := by
  rw [uniform01, ae_restrict_iff' measurableSet_Ioo]
  refine Filter.Eventually.of_forall (fun u hu => ?_)
  have : 0 < c / u := div_pos hc hu.1
  rw [Real.norm_eq_abs, abs_of_pos (lt_min this one_pos)]
  exact min_le_right _ _

lemma L46_g_int (c : ℝ) (hc : 0 < c) : Integrable (fun u : ℝ => min (c / u) 1) uniform01 :=
  Integrable.of_bound (L46_g_meas c).aestronglyMeasurable 1 (L46_g_bound_ae c hc)

lemma L46_int_min_lt (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    ∫ u in Set.Ioo (0:ℝ) 1, min (c / u) 1 = c + c * Real.log (1 / c) := by
  have hint : IntegrableOn (fun u : ℝ => min (c / u) 1) (Set.Ioo 0 1) := by
    have := L46_g_int c hc
    simpa [uniform01, IntegrableOn] using this
  have hsplit : Set.Ioo (0:ℝ) 1 = Set.Ioc 0 c ∪ Set.Ioo c 1 := by
    ext u; simp only [Set.mem_Ioo, Set.mem_Ioc, Set.mem_union]; constructor
    · rintro ⟨h0, h1⟩
      by_cases h : u ≤ c
      · exact Or.inl ⟨h0, h⟩
      · exact Or.inr ⟨lt_of_not_ge h, h1⟩
    · rintro (⟨h0, h⟩ | ⟨h0, h1⟩)
      · exact ⟨h0, lt_of_le_of_lt h hc1⟩
      · exact ⟨hc.trans h0, h1⟩
  have h1 : IntegrableOn (fun u : ℝ => min (c / u) 1) (Set.Ioc 0 c) :=
    hint.mono_set (fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 hc1⟩)
  have h2 : IntegrableOn (fun u : ℝ => min (c / u) 1) (Set.Ioo c 1) :=
    hint.mono_set (fun u hu => ⟨hc.trans hu.1, hu.2⟩)
  have e1 : ∫ u in Set.Ioc 0 c, min (c / u) 1 = c := by
    rw [setIntegral_congr_fun (g := fun _ => (1:ℝ)) measurableSet_Ioc ?_]
    · simp [Measure.real, Real.volume_Ioc, hc.le]
    · intro u hu
      exact min_eq_right ((one_le_div hu.1).mpr hu.2)
  have e2 : ∫ u in Set.Ioo c 1, min (c / u) 1 = c * Real.log (1 / c) := by
    rw [setIntegral_congr_fun (g := fun u => c * u⁻¹) measurableSet_Ioo ?_]
    · rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hc1.le, integral_inv_of_pos hc one_pos]
    · intro u hu
      have hu0 : 0 < u := hc.trans hu.1
      simp only
      rw [min_eq_left ((div_le_one hu0).mpr hu.1.le), div_eq_mul_inv]
  rw [hsplit, setIntegral_union _ measurableSet_Ioo h1 h2, e1, e2]
  rw [Set.disjoint_left]
  rintro u ⟨_, hu1⟩ ⟨hu2, _⟩
  linarith

lemma L46_exp_min_le (c LT : ℝ) (hc : 0 < c) (hLT : 1 < LT) (hcl : Real.log (1 / c) ≤ LT / 2) :
    ∫ u, min (c / u) 1 ∂uniform01 ≤ 3 / 2 * c * LT := by
  by_cases hc1 : c < 1
  · rw [uniform01, L46_int_min_lt c hc hc1]
    nlinarith
  · push Not at hc1
    have : ∫ u, min (c / u) 1 ∂uniform01 ≤ ∫ _u, (1:ℝ) ∂uniform01 :=
      integral_mono (L46_g_int c hc) (integrable_const _) (fun u => min_le_right _ _)
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at this
    nlinarith

end SwitchingRegret.Dyadic.L46

open SwitchingRegret.Dyadic SwitchingRegret.Dyadic.L46

theorem solution {K T : ℕ} (hK : 2 ≤ K) (hT : K < T)
    (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T) (htau : tau ∈ Finset.Icc 1 T) :
    Integrable (Gamma K T j tau) (epochLaw T) ∧
      (∫ xi, Gamma K T j tau xi ∂epochLaw T) ≤ (K : ℝ) * T * eta K T j / 16 := by
  obtain ⟨hlog1, hL8, -, hL9, hnl, heta_pos, heta_mono, -, -, -⟩ := constants_facts hK hT
  obtain ⟨-, -, hsum, -⟩ := dyadic_counts T (by omega)
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  set c : ℝ := (K : ℝ) * eta K T j with hc_def
  have hKpos : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hTpos : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hc : 0 < c := mul_pos hKpos (heta_pos j)
  have hLpos : (0:ℝ) < L T := by exact_mod_cast (show 0 < L T by omega)
  have halpha : 0 < alpha T := by unfold alpha; positivity
  -- 1/c^2 ≤ T
  have hcl : Real.log (1 / c) ≤ Real.log T / 2 := by
    have hc1 : (K : ℝ) * eta K T 1 ≤ c := mul_le_mul_of_nonneg_left (heta_mono j hj1) hKpos.le
    have he1 : (eta K T 1) ^ 2 = (L T : ℝ) ^ 2 / ((K : ℝ) * T) := by
      simp only [eta, Nat.sub_self, pow_zero, one_mul, div_pow, Nat.cast_mul]
      rw [Real.sq_sqrt (by positivity)]
    have hTc : 1 ≤ (T : ℝ) * c ^ 2 := by
      have h0 : 0 ≤ (K : ℝ) * eta K T 1 := mul_nonneg hKpos.le (heta_pos 1).le
      have hsq : ((K : ℝ) * eta K T 1) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ h0 hc1 2
      have : (T : ℝ) * ((K : ℝ) * eta K T 1) ^ 2 = K * (L T : ℝ) ^ 2 := by
        rw [mul_pow, he1]; field_simp
      have hL1 : (1:ℝ) ≤ (L T : ℝ) := by exact_mod_cast (show 1 ≤ L T by omega)
      have hK1 : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
      nlinarith [mul_le_mul_of_nonneg_left hsq hTpos.le]
    have h2 : Real.log (1 / c) * 2 = Real.log ((1 / c) ^ 2) := by
      rw [Real.log_pow]; ring
    have h3 : Real.log ((1 / c) ^ 2) ≤ Real.log T := by
      apply Real.log_le_log (by positivity)
      rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
      linarith
    linarith
  -- pointwise rewrite
  let k : Dyad T → SeedKey T := fun J => .inr (.inr (.inr J))
  have hpt : ∀ xi : EpochSeed T, Gamma K T j tau xi =
      ∑ J ∈ future T tau, ((rounds J).card : ℝ) * (alpha T * min (c / xi (k J)) 1) := by
    intro xi
    unfold Gamma
    refine Finset.sum_congr rfl (fun J _ => ?_)
    congr 1
    rw [mul_min_of_nonneg _ _ halpha.le, mul_one]
    congr 1
    simp only [intervalRate, rateSeed, hc_def, k]
    ring
  have hmp : ∀ J : Dyad T, MeasurePreserving (fun xi : EpochSeed T => xi (k J)) (epochLaw T) uniform01 :=
    fun J => measurePreserving_eval (fun _ : SeedKey T => uniform01) (k J)
  have hcomp_int : ∀ J : Dyad T, Integrable (fun xi : EpochSeed T => min (c / xi (k J)) 1) (epochLaw T) := by
    intro J
    have := (integrable_map_measure (μ := epochLaw T) (g := fun u : ℝ => min (c / u) 1)
      (f := fun xi : EpochSeed T => xi (k J))
      (by rw [(hmp J).map_eq]; exact (L46_g_meas c).aestronglyMeasurable)
      (hmp J).measurable.aemeasurable).mp (by rw [(hmp J).map_eq]; exact L46_g_int c hc)
    exact this
  have hcomp_eq : ∀ J : Dyad T,
      ∫ xi, min (c / xi (k J)) 1 ∂epochLaw T = ∫ u, min (c / u) 1 ∂uniform01 := by
    intro J
    conv_rhs => rw [← (hmp J).map_eq]
    rw [integral_map (hmp J).measurable.aemeasurable]
    rw [(hmp J).map_eq]; exact (L46_g_meas c).aestronglyMeasurable
  have hterm_int : ∀ J ∈ future T tau, Integrable
      (fun xi : EpochSeed T => ((rounds J).card : ℝ) * (alpha T * min (c / xi (k J)) 1)) (epochLaw T) :=
    fun J _ => ((hcomp_int J).const_mul _).const_mul _
  have hfun : Gamma K T j tau = fun xi =>
      ∑ J ∈ future T tau, ((rounds J).card : ℝ) * (alpha T * min (c / xi (k J)) 1) := funext hpt
  have hEm := L46_exp_min_le c (Real.log T) hc hlog1 hcl
  refine ⟨?_, ?_⟩
  · rw [hfun]; exact integrable_finsetSum _ hterm_int
  · rw [hfun, integral_finsetSum _ hterm_int]
    have hstep : ∀ J ∈ future T tau,
        ∫ xi, ((rounds J).card : ℝ) * (alpha T * min (c / xi (k J)) 1) ∂epochLaw T ≤
          ((rounds J).card : ℝ) * (alpha T * (3 / 2 * c * Real.log T)) := by
      intro J _
      rw [integral_const_mul, integral_const_mul, hcomp_eq J]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hEm halpha.le
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [← Finset.sum_mul]
    have hsub : ∑ J ∈ future T tau, ((rounds J).card : ℝ) ≤ (T : ℝ) * ((Nat.log 2 T : ℝ) + 1) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => by positivity)).trans hsum
    have hlogT : 0 < Real.log T := by linarith
    have hA : 0 ≤ alpha T * (3 / 2 * c * Real.log T) := by positivity
    have h1 : (∑ J ∈ future T tau, ((rounds J).card : ℝ)) * (alpha T * (3 / 2 * c * Real.log T)) ≤
        ((T : ℝ) * (5 / 2 * Real.log T)) * (alpha T * (3 / 2 * c * Real.log T)) := by
      apply mul_le_mul_of_nonneg_right _ hA
      refine hsub.trans ?_
      apply mul_le_mul_of_nonneg_left _ hTpos.le
      linarith
    refine h1.trans ?_
    have hal : alpha T * (Real.log T) ^ 2 ≤ 1 / 64 := by
      unfold alpha
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      nlinarith
    have hP : 0 ≤ (K : ℝ) * T * eta K T j := mul_nonneg (mul_nonneg hKpos.le hTpos.le) (heta_pos j).le
    calc ((T : ℝ) * (5 / 2 * Real.log T)) * (alpha T * (3 / 2 * c * Real.log T))
        = 15 / 4 * ((K : ℝ) * T * eta K T j) * (alpha T * (Real.log T) ^ 2) := by
          rw [hc_def]; ring
      _ ≤ 15 / 4 * ((K : ℝ) * T * eta K T j) * (1 / 64) := by
          exact mul_le_mul_of_nonneg_left hal (mul_nonneg (by norm_num) hP)
      _ ≤ (K : ℝ) * T * eta K T j / 16 := by nlinarith
