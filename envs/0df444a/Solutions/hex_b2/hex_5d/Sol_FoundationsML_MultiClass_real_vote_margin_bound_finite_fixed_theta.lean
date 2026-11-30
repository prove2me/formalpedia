-- Prove2me | solution 1 for FoundationsML.MultiClass.real_vote_margin_bound_finite_fixed_theta
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:38:58.358714+00:00
-- url     : https://prove2.me/submissions/6a95ffce-f95c-4694-9fd0-05169bbba695

import Mathlib
import Theorems.hex_71.hex_75.Thm_MohriFoML_OnlineToBatch_hoeffding_lemma
import Theorems.hex_5e.hex_48.Thm_FoundationsML_MultiClass_empirical_frequency_lower_tail

open MeasureTheory

namespace SSTAux

theorem hoeff_fin {ι : Type*} (s : Finset ι) (q : ι → ℝ) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hs : ∑ i ∈ s, q i = 1) (Z : ι → ℝ) (lo hi : ℝ) (hlh : lo < hi)
    (hZ : ∀ i ∈ s, lo ≤ Z i ∧ Z i ≤ hi) (hmean : ∑ i ∈ s, q i * Z i = 0) (t : ℝ) (ht : 0 < t) :
    ∑ i ∈ s, q i * Real.exp (t * Z i) ≤ Real.exp (t ^ 2 * (hi - lo) ^ 2 / 8) := by
  classical
  let _ : MeasurableSpace s := ⊤
  have hsum : ∑ i : s, ENNReal.ofReal (q i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun (i : s) _ => hq i i.2)]
    rw [Finset.sum_coe_sort s (fun i => q i), hs, ENNReal.ofReal_one]
  let μ : Measure s := (PMF.ofFintype (fun i : s => ENNReal.ofReal (q i)) hsum).toMeasure
  have hint : ∀ g : ι → ℝ, ∫ i, g (i : ι) ∂μ = ∑ i ∈ s, q i * g i := by
    intro g
    rw [integral_fintype]
    swap; · exact Integrable.of_finite
    rw [← Finset.sum_coe_sort s (fun i => q i * g i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul]
    congr 1
    simp only [μ, Measure.real]
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSpace.measurableSet_top),
      PMF.ofFintype_apply, ENNReal.toReal_ofReal (hq i i.2)]
  have hH := MohriFoML.OnlineToBatch.hoeffding_lemma (μ := μ) (fun i : s => Z i) lo hi
    (measurable_from_top) (by rw [hint Z]; simpa using hmean) hlh (fun i => hZ i i.2) t ht
  rw [hint (fun i => Real.exp (t * Z i))] at hH
  exact hH


lemma sum_prod_pow {J : Type*} [Fintype J] (N : ℕ) (φ : J → ℝ) :
    ∑ g : Fin N → J, ∏ k, φ (g k) = (∑ j, φ j) ^ N := by
  rw [Finset.sum_pow', Fintype.piFinset_univ]

/-- one-sided Hoeffding tail for an average of `N` i.i.d. draws from a finite distribution -/
lemma tail {J : Type*} [Fintype J] (N : ℕ) (α : J → ℝ) (hα0 : ∀ j, 0 ≤ α j)
    (hα1 : ∑ j, α j = 1) (Z : J → ℝ) (lo : ℝ) (hZ : ∀ j, lo ≤ Z j ∧ Z j ≤ lo + 2)
    (hmean : ∑ j, α j * Z j = 0) (ε : ℝ) (hε : 0 < ε) :
    ∑ g : Fin N → J, (∏ k, α (g k)) * (if N * ε < ∑ k, Z (g k) then (1 : ℝ) else 0) ≤
      Real.exp (-(N * ε ^ 2 / 2)) := by
  have hH := hoeff_fin (Finset.univ : Finset J) α (fun j _ => hα0 j) hα1 Z lo (lo + 2)
    (by linarith) (fun j _ => hZ j) hmean ε hε
  have hH' : ∑ j, α j * Real.exp (ε * Z j) ≤ Real.exp (ε ^ 2 / 2) := by
    convert hH using 2; ring
  have hind : ∀ g : Fin N → J, (if N * ε < ∑ k, Z (g k) then (1 : ℝ) else 0) ≤
      Real.exp (ε * (∑ k, Z (g k) - N * ε)) := by
    intro g
    split_ifs with h
    · rw [← Real.exp_zero]; apply Real.exp_le_exp.2
      exact mul_nonneg hε.le (by linarith)
    · exact (Real.exp_pos _).le
  calc ∑ g : Fin N → J, (∏ k, α (g k)) * (if N * ε < ∑ k, Z (g k) then (1 : ℝ) else 0)
      ≤ ∑ g : Fin N → J, (∏ k, α (g k)) * Real.exp (ε * (∑ k, Z (g k) - N * ε)) :=
        Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hind g)
          (Finset.prod_nonneg fun k _ => hα0 _)
    _ = Real.exp (-(N * ε ^ 2)) * ∑ g : Fin N → J, ∏ k, (α (g k) * Real.exp (ε * Z (g k))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.prod_mul_distrib, ← Real.exp_sum]
        rw [show ε * (∑ k, Z (g k) - N * ε) = ∑ k, ε * Z (g k) + -(N * ε ^ 2) by
          rw [← Finset.mul_sum]; ring, Real.exp_add]
        ring
    _ = Real.exp (-(N * ε ^ 2)) * (∑ j, α j * Real.exp (ε * Z j)) ^ N := by
        rw [sum_prod_pow N (fun j => α j * Real.exp (ε * Z j))]
    _ ≤ Real.exp (-(N * ε ^ 2)) * Real.exp (ε ^ 2 / 2) ^ N := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun j _ =>
          mul_nonneg (hα0 j) (Real.exp_pos _).le) hH' N
    _ = Real.exp (-(N * ε ^ 2 / 2)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

end SSTAux


namespace SSTAux

open Finset in
/-- two one-sided Chernoff bounds for an average of `N` draws of a `[-1,1]`-valued quantity -/
lemma samp {J : Type*} [Fintype J] (N : ℕ) (hN : 0 < N) (a : J → ℝ) (ha0 : ∀ j, 0 ≤ a j)
    (ha1 : ∑ j, a j = 1) (u : J → ℝ) (hu : ∀ j, -1 ≤ u j ∧ u j ≤ 1) (t : ℝ) (ht : 0 < t) :
    (∑ v : Fin N → J, (∏ k, a (v k)) *
        (if (∑ j, a j * u j) + t < (1 / (N : ℝ)) * ∑ k, u (v k) then (1 : ℝ) else 0) ≤
      Real.exp (-(N * t ^ 2 / 2))) ∧
    (∑ v : Fin N → J, (∏ k, a (v k)) *
        (if (1 / (N : ℝ)) * ∑ k, u (v k) < (∑ j, a j * u j) - t then (1 : ℝ) else 0) ≤
      Real.exp (-(N * t ^ 2 / 2))) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  set fb := ∑ j, a j * u j with hfb
  set Z : J → ℝ := fun j => u j - fb with hZ
  have hmean : ∑ j, a j * Z j = 0 := by
    simp only [hZ, mul_sub, sum_sub_distrib, ← sum_mul, ha1, one_mul, hfb]; ring
  have hmean' : ∑ j, a j * (-Z j) = 0 := by
    simp only [mul_neg, sum_neg_distrib, hmean, neg_zero]
  have hZr : ∀ j, (-1 - fb) ≤ Z j ∧ Z j ≤ (-1 - fb) + 2 := by
    intro j; have := hu j; simp only [hZ]; constructor <;> linarith
  have hZr' : ∀ j, (fb - 1) ≤ -Z j ∧ -Z j ≤ (fb - 1) + 2 := by
    intro j; have := hu j; simp only [hZ]; constructor <;> linarith
  have hsZ : ∀ v : Fin N → J, ∑ k, Z (v k) = ∑ k, u (v k) - N * fb := by
    intro v
    simp only [hZ, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hiff1 : ∀ v : Fin N → J, (fb + t < (1 / (N : ℝ)) * ∑ k, u (v k)) ↔
      (N * t < ∑ k, Z (v k)) := by
    intro v
    rw [hsZ v, ← sub_pos, ← sub_pos (b := (N : ℝ) * t)]
    constructor
    · intro h
      have := mul_pos hNR h
      have e : (N : ℝ) * ((1 / (N : ℝ)) * ∑ k, u (v k) - (fb + t)) =
          ∑ k, u (v k) - N * fb - N * t := by field_simp; ring
      linarith
    · intro h
      have e : (1 / (N : ℝ)) * ∑ k, u (v k) - (fb + t) =
          (1 / (N : ℝ)) * (∑ k, u (v k) - N * fb - N * t) := by field_simp; ring
      rw [e]; positivity
  have hiff2 : ∀ v : Fin N → J, ((1 / (N : ℝ)) * ∑ k, u (v k) < fb - t) ↔
      (N * t < ∑ k, (fun j => -Z j) (v k)) := by
    intro v
    simp only [sum_neg_distrib]
    rw [hsZ v, ← sub_pos, ← sub_pos (b := (N : ℝ) * t)]
    constructor
    · intro h
      have := mul_pos hNR h
      have e : (N : ℝ) * (fb - t - (1 / (N : ℝ)) * ∑ k, u (v k)) =
          -(∑ k, u (v k) - N * fb) - N * t := by field_simp; ring
      linarith
    · intro h
      have e : fb - t - (1 / (N : ℝ)) * ∑ k, u (v k) =
          (1 / (N : ℝ)) * (-(∑ k, u (v k) - N * fb) - N * t) := by field_simp; ring
      rw [e]; positivity
  constructor
  · refine le_trans (le_of_eq ?_) (tail N a ha0 ha1 Z (-1 - fb) hZr hmean t ht)
    refine sum_congr rfl fun v _ => ?_
    rw [if_congr (hiff1 v) rfl rfl]
  · refine le_trans (le_of_eq ?_) (tail N a ha0 ha1 (fun j => -Z j) (fb - 1) hZr' hmean' t ht)
    refine sum_congr rfl fun v _ => ?_
    rw [if_congr (hiff2 v) rfl rfl]

end SSTAux

open Classical MeasureTheory Finset in
theorem solution {X J : Type*} [MeasurableSpace X] [Fintype J] [Nonempty J]
    (D : Measure (X × Bool)) [IsProbabilityMeasure D]
    (h : J → X → ℝ) (hb : ∀ j x, -1 ≤ h j x ∧ h j x ≤ 1) (hmeas : ∀ j, Measurable (h j))
    (m N : ℕ) (hm : 0 < m) (hN : 0 < N) (θ : ℝ) (hθ : 0 < θ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ E : Set (Fin m → X × Bool), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin m => D).real E ∧
      ∀ S ∈ E, ∀ a : J → ℝ, (∀ j, 0 ≤ a j) → ∑ j, a j = 1 →
        D.real {z | (if z.2 then (1 : ℝ) else -1) * ∑ j, a j * h j z.1 ≤ 0} ≤
          (1 / (m : ℝ)) * ((univ.filter fun i =>
            (if (S i).2 then (1 : ℝ) else -1) * ∑ j, a j * h j (S i).1 ≤ θ).card : ℝ) +
          2 * Real.exp (-(N * θ ^ 2 / 8)) +
          Real.sqrt (Real.log (Fintype.card J ^ N / δ) / (2 * m)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  set sg : Bool → ℝ := fun b => if b then (1 : ℝ) else -1 with hsg
  have hsg1 : ∀ b, sg b = 1 ∨ sg b = -1 := fun b => by cases b <;> simp [hsg]
  set mar : (X → ℝ) → X × Bool → ℝ := fun F z => sg z.2 * F z.1 with hmar
  have mar_meas : ∀ F : X → ℝ, Measurable F → Measurable (mar F) := by
    intro F hF
    apply measurable_from_prod_countable_left
    intro b
    show Measurable fun x => sg b * F x
    exact hF.const_mul _
  set g : (Fin N → J) → X → ℝ := fun v x => (1 / (N : ℝ)) * ∑ k, h (v k) x with hg
  have g_meas : ∀ v, Measurable (g v) := fun v =>
    (Finset.measurable_sum _ fun k _ => hmeas (v k)).const_mul _
  set B : (Fin N → J) → Set (X × Bool) := fun v => {z | mar (g v) z ≤ θ / 2} with hB
  have hBm : ∀ v, MeasurableSet (B v) := fun v =>
    measurableSet_le (mar_meas _ (g_meas v)) measurable_const
  set K : ℝ := Fintype.card J ^ N with hK
  have hK1 : 1 ≤ K := one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
  set ε : ℝ := Real.sqrt (Real.log (K / δ) / (2 * m)) with hε
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
  set μ := Measure.pi fun _ : Fin m => D with hμ
  set Bad : (Fin N → J) → Set (Fin m → X × Bool) := fun v =>
    {S | (1 / (m : ℝ)) * ((univ.filter fun i => S i ∈ B v).card : ℝ) + ε ≤
      D.real (B v)} with hBad
  have hBadm : ∀ v, MeasurableSet (Bad v) := by
    intro v
    have e : (fun S : Fin m → X × Bool =>
        (1 / (m : ℝ)) * ((univ.filter fun i => S i ∈ B v).card : ℝ) + ε) =
        fun S => (1 / (m : ℝ)) * ∑ i, (B v).indicator (fun _ => (1 : ℝ)) (S i) + ε := by
      funext S
      rw [natCast_card_filter]
      congr 2
    have hf : Measurable fun S : Fin m → X × Bool =>
        (1 / (m : ℝ)) * ((univ.filter fun i => S i ∈ B v).card : ℝ) + ε := by
      rw [e]
      exact ((Finset.measurable_sum _ fun i _ =>
        (measurable_const.indicator (hBm v)).comp (measurable_pi_apply i)).const_mul _).add
          measurable_const
    exact measurableSet_le hf measurable_const
  refine ⟨(⋃ v, Bad v)ᶜ, (MeasurableSet.iUnion hBadm).compl, ?_, ?_⟩
  · rw [measureReal_compl (MeasurableSet.iUnion hBadm), probReal_univ]
    have hU : μ.real (⋃ v, Bad v) ≤ K * Real.exp (-2 * m * ε ^ 2) := by
      refine (measureReal_iUnion_fintype_le _).trans ?_
      have hp : ∀ v, μ.real (Bad v) ≤ Real.exp (-2 * m * ε ^ 2) := fun v =>
        FoundationsML.MultiClass.empirical_frequency_lower_tail D (B v) (hBm v) m hm ε hε0
      refine (sum_le_sum fun v _ => hp v).trans (le_of_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, hK]
      push_cast; ring
    rcases le_or_gt δ K with hδK | hδK
    · have hlog : 0 ≤ Real.log (K / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
      have hε2 : ε ^ 2 = Real.log (K / δ) / (2 * m) := by
        rw [hε, Real.sq_sqrt (by positivity)]
      have hexp : K * Real.exp (-2 * m * ε ^ 2) = δ := by
        rw [hε2, show -2 * (m : ℝ) * (Real.log (K / δ) / (2 * m)) = -Real.log (K / δ) by
          field_simp, Real.exp_neg, Real.exp_log (by positivity)]
        field_simp
      linarith
    · have : 0 ≤ μ.real (⋃ v, Bad v) := measureReal_nonneg
      have : μ.real (⋃ v, Bad v) ≤ 1 := measureReal_le_one
      linarith
  · intro S hS a ha0 ha1
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hS
    set e := Real.exp (-(N * θ ^ 2 / 8)) with he
    have he0 : 0 ≤ e := (Real.exp_pos _).le
    have hθ2 : (0 : ℝ) < θ / 2 := by positivity
    have he' : Real.exp (-(N * (θ / 2) ^ 2 / 2)) = e := by rw [he]; congr 1; ring
    set fa : X → ℝ := fun x => ∑ j, a j * h j x with hfa
    have fa_meas : Measurable fa := Finset.measurable_sum _ fun j _ => (hmeas j).const_mul _
    set w : (Fin N → J) → ℝ := fun v => ∏ k, a (v k) with hw
    have hw0 : ∀ v, 0 ≤ w v := fun v => prod_nonneg fun k _ => ha0 _
    have hw1 : ∑ v, w v = 1 := by
      have hp : ∑ v : Fin N → J, ∏ k, a (v k) = (∑ j, a j) ^ N := by
        rw [Finset.sum_pow', Fintype.piFinset_univ]
      rw [hw, hp, ha1, one_pow]
    -- margins of sampled votes in terms of `u j = y h_j(x)`
    have hmarg : ∀ v z, mar (g v) z = (1 / (N : ℝ)) * ∑ k, sg z.2 * h (v k) z.1 := by
      intro v z; simp only [hmar, hg, ← mul_sum]; ring
    have hmarf : ∀ z : X × Bool, mar fa z = ∑ j, a j * (sg z.2 * h j z.1) := by
      intro z; simp only [hmar, hfa, mul_sum]; exact sum_congr rfl fun j _ => by ring
    have hu : ∀ (z : X × Bool) (j : J), -1 ≤ sg z.2 * h j z.1 ∧ sg z.2 * h j z.1 ≤ 1 := by
      intro z j; have := hb j z.1
      rcases hsg1 z.2 with e1 | e1 <;> rw [e1] <;> constructor <;> linarith
    have hgood : ∀ v, D.real (B v) ≤
        (1 / (m : ℝ)) * ((univ.filter fun i => S i ∈ B v).card : ℝ) + ε := by
      intro v
      have hnb := hS v
      simp only [hBad, Set.mem_ofPred_eq, not_le] at hnb
      exact hnb.le
    -- step 1
    have hA0m : MeasurableSet {z | mar fa z ≤ 0} :=
      measurableSet_le (mar_meas _ fa_meas) measurable_const
    have hpt1 : ∀ z, {z | mar fa z ≤ 0}.indicator (fun _ => (1 : ℝ)) z ≤
        ∑ v, w v * (B v).indicator (fun _ => (1 : ℝ)) z + e := by
      intro z
      by_cases hz : mar fa z ≤ 0
      · have h6 := (SSTAux.samp N hN a ha0 ha1 (fun j => sg z.2 * h j z.1) (hu z) (θ / 2) hθ2).1
        rw [he'] at h6
        have hsplit : ∀ v, w v * (B v).indicator (fun _ => (1 : ℝ)) z ≥
            w v - w v * (if (∑ j, a j * (sg z.2 * h j z.1)) + θ / 2 <
              (1 / (N : ℝ)) * ∑ k, sg z.2 * h (v k) z.1 then (1 : ℝ) else 0) := by
          intro v
          by_cases hA : z ∈ B v
          · rw [Set.indicator_of_mem hA]
            have : 0 ≤ w v * (if (∑ j, a j * (sg z.2 * h j z.1)) + θ / 2 <
                (1 / (N : ℝ)) * ∑ k, sg z.2 * h (v k) z.1 then (1 : ℝ) else 0) :=
              mul_nonneg (hw0 v) (by split_ifs <;> norm_num)
            linarith
          · rw [Set.indicator_of_notMem hA]
            have hA' : θ / 2 < mar (g v) z := lt_of_not_ge hA
            rw [hmarg] at hA'
            have hz' := hz
            rw [hmarf] at hz'
            rw [if_pos (by linarith)]
            linarith
        rw [Set.indicator_of_mem (show z ∈ {z | mar fa z ≤ 0} from hz)]
        have := sum_le_sum fun v (_ : v ∈ (univ : Finset (Fin N → J))) => hsplit v
        simp only [sum_sub_distrib, hw1] at this
        simp only [hw] at this h6 ⊢
        linarith
      · rw [Set.indicator_of_notMem (show z ∉ {z | mar fa z ≤ 0} from hz)]
        exact add_nonneg (sum_nonneg fun v _ => mul_nonneg (hw0 v)
          (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) he0
    have hstep1 : D.real {z | mar fa z ≤ 0} ≤ ∑ v, w v * D.real (B v) + e := by
      have hi : ∀ (A : Set (X × Bool)), MeasurableSet A →
          Integrable (A.indicator (1 : X × Bool → ℝ)) D := fun A hA =>
        (integrable_const (1 : ℝ)).indicator hA
      have hsumi : Integrable (fun z => ∑ v, w v * (B v).indicator (1 : X × Bool → ℝ) z) D :=
        integrable_finsetSum _ fun v _ => (hi _ (hBm v)).const_mul (w v)
      have h1 : ∫ z, {z | mar fa z ≤ 0}.indicator (1 : X × Bool → ℝ) z ∂D ≤
          ∫ z, (∑ v, w v * (B v).indicator (1 : X × Bool → ℝ) z + e) ∂D :=
        integral_mono (hi _ hA0m) (hsumi.add (integrable_const e)) (fun z => hpt1 z)
      rw [integral_indicator_one hA0m, integral_add hsumi (integrable_const e),
        integral_finsetSum _ (fun v _ => (hi _ (hBm v)).const_mul (w v)), integral_const,
        probReal_univ, one_smul] at h1
      simp only [integral_const_mul, integral_indicator_one (hBm _)] at h1
      exact h1
    -- step 3
    have hpt3 : ∀ z, ∑ v, w v * (if z ∈ B v then (1 : ℝ) else 0) ≤
        (if mar fa z ≤ θ then (1 : ℝ) else 0) + e := by
      intro z
      by_cases hz : mar fa z ≤ θ
      · rw [if_pos hz]
        have : ∑ v, w v * (if z ∈ B v then (1 : ℝ) else 0) ≤ ∑ v, w v :=
          sum_le_sum fun v _ => by
            split_ifs
            · rw [mul_one]
            · rw [mul_zero]; exact hw0 v
        rw [hw1] at this
        linarith
      · rw [if_neg hz, zero_add]
        push Not at hz
        have h7 := (SSTAux.samp N hN a ha0 ha1 (fun j => sg z.2 * h j z.1) (hu z) (θ / 2) hθ2).2
        rw [he'] at h7
        refine le_trans (sum_le_sum fun v _ => ?_) h7
        apply mul_le_mul_of_nonneg_left _ (hw0 v)
        by_cases hA : z ∈ B v
        · rw [if_pos hA]
          have hA' : mar (g v) z ≤ θ / 2 := hA
          rw [hmarg] at hA'
          rw [hmarf] at hz
          rw [if_pos (by linarith)]
        · rw [if_neg hA]; split_ifs <;> norm_num
    have hstep3 : ∑ v, w v * ((1 / (m : ℝ)) * ((univ.filter fun i => S i ∈ B v).card : ℝ)) ≤
        (1 / (m : ℝ)) * ((univ.filter fun i => mar fa (S i) ≤ θ).card : ℝ) + e := by
      simp only [natCast_card_filter]
      have : ∑ v, w v * ((1 / (m : ℝ)) * ∑ i, (if S i ∈ B v then (1 : ℝ) else 0)) =
          (1 / (m : ℝ)) * ∑ i, ∑ v, w v * (if S i ∈ B v then (1 : ℝ) else 0) := by
        simp only [mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun v _ => by ring
      rw [this]
      have h2 : ∑ i, ∑ v, w v * (if S i ∈ B v then (1 : ℝ) else 0) ≤
          ∑ i : Fin m, ((if mar fa (S i) ≤ θ then (1 : ℝ) else 0) + e) :=
        sum_le_sum fun i _ => hpt3 (S i)
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (one_div_pos.2 hmR).le
      rw [mul_add, ← mul_assoc, one_div_mul_cancel hmR.ne', one_mul] at h3
      exact h3
    have hstep2 : ∑ v, w v * D.real (B v) ≤
        ∑ v, w v * ((1 / (m : ℝ)) * ((univ.filter fun i => S i ∈ B v).card : ℝ)) + ε := by
      calc ∑ v, w v * D.real (B v)
          ≤ ∑ v, w v * ((1 / (m : ℝ)) * ((univ.filter fun i => S i ∈ B v).card : ℝ) + ε) :=
            sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hgood v) (hw0 v)
        _ = _ := by simp only [mul_add, sum_add_distrib, ← sum_mul, hw1, one_mul]
    change D.real {z | mar fa z ≤ 0} ≤
      (1 / (m : ℝ)) * ((univ.filter fun i => mar fa (S i) ≤ θ).card : ℝ) + 2 * e + ε
    linarith
