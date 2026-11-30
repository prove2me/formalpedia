-- Prove2me | solution 1 for RGGThreshold.rb_F_typn
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:14:09.602925+00:00
-- url     : https://prove2.me/submissions/eae6b8c6-f3b2-472f-9533-ecb4b004f127

import Mathlib
import Definitions.hex_c1.hex_3a.Def_RGGThreshold_routeBn
import Theorems.hex_fe.hex_ef.Thm_RGGThreshold_rbc_sph_moments
import Theorems.hex_96.hex_16.Thm_RGGThreshold_rbc_sph_tail

open MeasureTheory ProbabilityTheory Real

namespace RGGThreshold.RBCM

lemma sph_prob (m : ℕ) (hm : 1 ≤ m) : IsProbabilityMeasure (sphMarg m) :=
  (rbc_sph_moments m hm).1

lemma tComp_prob {n d : ℕ} (hd : n < d) (i k : Fin n) : IsProbabilityMeasure (tComp n d i k) := by
  unfold tComp; split_ifs
  · exact sph_prob _ (by have := k.isLt; omega)
  · infer_instance

lemma tComp_lt {n d : ℕ} {i k : Fin n} (h : k < i) : tComp n d i k = sphMarg (d - k.val) := by
  simp [tComp, h]

lemma tLaw_prob {n d : ℕ} (hd : n < d) : IsProbabilityMeasure (tLaw n d) := by
  have : ∀ i k, IsProbabilityMeasure (tComp n d i k) := tComp_prob hd
  unfold tLaw; infer_instance

lemma row_mp {n d : ℕ} (hd : n < d) (i : Fin n) :
    MeasurePreserving (fun t : Fin n → Fin n → ℝ => t i) (tLaw n d)
      (Measure.pi fun k => tComp n d i k) := by
  have : ∀ i k, IsProbabilityMeasure (tComp n d i k) := tComp_prob hd
  exact measurePreserving_eval (fun i => Measure.pi fun k => tComp n d i k) i

lemma entry_mp {n d : ℕ} (hd : n < d) (i k : Fin n) :
    MeasurePreserving (fun t : Fin n → Fin n → ℝ => t i k) (tLaw n d) (tComp n d i k) := by
  have : ∀ i k, IsProbabilityMeasure (tComp n d i k) := tComp_prob hd
  exact (measurePreserving_eval (fun k => tComp n d i k) k).comp (row_mp hd i)

lemma row_integral_prod {n d : ℕ} (hd : n < d) (i : Fin n) (g : Fin n → ℝ → ℝ)
    (hg : ∀ k, Measurable (g k)) :
    ∫ t, ∏ k, g k (t i k) ∂(tLaw n d) = ∏ k, ∫ y, g k y ∂(tComp n d i k) := by
  have : ∀ i k, IsProbabilityMeasure (tComp n d i k) := tComp_prob hd
  rw [← integral_fintype_prod_eq_prod, ← (row_mp hd i).map_eq,
    integral_map (row_mp hd i).measurable.aemeasurable]
  exact (Finset.measurable_prod _ fun k _ => (hg k).comp (measurable_pi_apply k)).aestronglyMeasurable

lemma chernoff_row {n d : ℕ} (hd : n < d) (i : Fin n) (f : Fin n → ℝ → ℝ)
    (hf : ∀ k, Measurable (f k)) (M : ℝ) (hM : ∀ k y, f k y ≤ M) (lam : ℝ) (hl : 0 ≤ lam)
    (c : ℝ) (B : Fin n → ℝ)
    (hB : ∀ k, ∫ y, exp (lam * f k y) ∂(tComp n d i k) ≤ exp (B k)) :
    (tLaw n d).real {t | c ≤ ∑ k, f k (t i k)} ≤ exp (-lam * c + ∑ k, B k) := by
  have := tLaw_prob hd
  have : ∀ i k, IsProbabilityMeasure (tComp n d i k) := tComp_prob hd
  have hX : Measurable fun t : Fin n → Fin n → ℝ => ∑ k, f k (t i k) :=
    Finset.measurable_sum _ fun k _ =>
      (hf k).comp ((measurable_pi_apply k).comp (measurable_pi_apply i))
  have hint : Integrable (fun t : Fin n → Fin n → ℝ => exp (lam * ∑ k, f k (t i k)))
      (tLaw n d) := by
    refine Integrable.of_bound (measurable_exp.comp (hX.const_mul lam)).aestronglyMeasurable
      (exp (lam * (n * M))) (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hl
    calc ∑ k, f k (t i k) ≤ ∑ _k : Fin n, M := Finset.sum_le_sum fun k _ => hM k _
      _ = n * M := by simp
  refine (measure_ge_le_exp_mul_mgf c hl hint).trans ?_
  rw [exp_add]
  gcongr
  unfold mgf
  have : ∀ t : Fin n → Fin n → ℝ,
      exp (lam * ∑ k, f k (t i k)) = ∏ k, exp (lam * f k (t i k)) := by
    intro t; rw [Finset.mul_sum, exp_sum]
  simp_rw [this]
  rw [row_integral_prod hd i (fun k y => exp (lam * f k y))
    (fun k => measurable_exp.comp ((hf k).const_mul lam)), exp_sum]
  exact Finset.prod_le_prod (fun k _ => integral_nonneg fun y => (exp_pos _).le) fun k _ => hB k

/-! ### one-dimensional MGF bounds -/

lemma sph_int {m : ℕ} (hm : 1 ≤ m) (f : ℝ → ℝ) (hf : Continuous f) : Integrable f (sphMarg m) :=
  (rbc_sph_moments m hm).2.2.2.1 f hf

lemma poly_int {m : ℕ} (hm : 1 ≤ m) (c0 c1 c2 : ℝ) :
    ∫ y, (c0 + c1 * y ^ 2 + c2 * y ^ 4) ∂(sphMarg m) =
      c0 + c1 * ∫ y, y ^ 2 ∂(sphMarg m) + c2 * ∫ y, y ^ 4 ∂(sphMarg m) := by
  have := sph_prob m hm
  rw [integral_add (sph_int hm _ (by fun_prop)) (sph_int hm _ (by fun_prop)),
    integral_add (integrable_const _) (sph_int hm _ (by fun_prop)), integral_const,
    integral_const_mul, integral_const_mul]
  simp

lemma mgf_up {m : ℕ} (hm : 1 ≤ m) (x2 lam : ℝ) (hx2 : 1 / (m:ℝ) ≤ x2) (hl : 0 ≤ lam)
    (hlx : lam * x2 ≤ 1) :
    ∫ y, exp (lam * (min (y ^ 2) x2 - 1 / (m:ℝ))) ∂(sphMarg m) ≤
      exp (4 * lam ^ 2 / (m:ℝ) ^ 2) := by
  obtain ⟨hP, -, -, hI, h2, h4⟩ := rbc_sph_moments m hm
  set a := 1 / (m:ℝ) with ha
  have ha0 : 0 ≤ a := by positivity
  have hpt : ∀ y : ℝ, exp (lam * (min (y ^ 2) x2 - a)) ≤
      (1 - lam * a + lam ^ 2 * a ^ 2) + lam * y ^ 2 + lam ^ 2 * y ^ 4 := by
    intro y
    set Y := min (y ^ 2) x2
    have hY0 : 0 ≤ Y := le_min (sq_nonneg _) (ha0.trans hx2)
    have hYx : Y ≤ x2 := min_le_right _ _
    have hYy : Y ≤ y ^ 2 := min_le_left _ _
    have e1 := mul_le_mul_of_nonneg_left hYx hl
    have e2 := mul_le_mul_of_nonneg_left hx2 hl
    have e3 := mul_nonneg hl hY0
    have e4 := mul_nonneg hl ha0
    have hz : |lam * (Y - a)| ≤ 1 := by
      rw [abs_le, mul_sub]; constructor <;> linarith
    have h1' := (abs_le.mp (abs_exp_sub_one_sub_id_le hz)).2
    have hsq : (lam * (Y - a)) ^ 2 ≤ lam ^ 2 * y ^ 4 + lam ^ 2 * a ^ 2 := by
      have : (Y - a) ^ 2 ≤ y ^ 4 + a ^ 2 := by nlinarith
      calc (lam * (Y - a)) ^ 2 = lam ^ 2 * (Y - a) ^ 2 := by ring
        _ ≤ lam ^ 2 * (y ^ 4 + a ^ 2) := mul_le_mul_of_nonneg_left this (sq_nonneg _)
        _ = _ := by ring
    have hz2 : lam * (Y - a) ≤ lam * y ^ 2 - lam * a := by
      rw [mul_sub]; linarith [mul_le_mul_of_nonneg_left hYy hl]
    linarith
  calc ∫ y, exp (lam * (min (y ^ 2) x2 - a)) ∂(sphMarg m)
      ≤ ∫ y, ((1 - lam * a + lam ^ 2 * a ^ 2) + lam * y ^ 2 + lam ^ 2 * y ^ 4) ∂(sphMarg m) :=
        integral_mono (hI _ (by fun_prop)) (hI _ (by fun_prop)) hpt
    _ = (1 - lam * a + lam ^ 2 * a ^ 2) + lam * a + lam ^ 2 * ∫ y, y ^ 4 ∂(sphMarg m) := by
        rw [poly_int hm, h2]
    _ ≤ 1 + 4 * lam ^ 2 / (m:ℝ) ^ 2 := by
        have h4' : lam ^ 2 * ∫ y, y ^ 4 ∂(sphMarg m) ≤ lam ^ 2 * (3 / (m:ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
        have e : 4 * lam ^ 2 / (m:ℝ) ^ 2 = lam ^ 2 * a ^ 2 + lam ^ 2 * (3 / (m:ℝ) ^ 2) := by
          rw [ha]; ring
        linarith
    _ ≤ exp (4 * lam ^ 2 / (m:ℝ) ^ 2) := by linarith [add_one_le_exp (4 * lam ^ 2 / (m:ℝ) ^ 2)]

lemma exp_neg_le_quad {z : ℝ} (hz : 0 ≤ z) : exp (-z) ≤ 1 - z + z ^ 2 / 2 := by
  have h1 := quadratic_le_exp_of_nonneg hz
  have hpos : 0 < 1 - z + z ^ 2 / 2 := by nlinarith [sq_nonneg (z - 1)]
  rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos z)]
  nlinarith [sq_nonneg (z ^ 2), mul_le_mul_of_nonneg_left h1 hpos.le]

lemma mgf_lo {m : ℕ} (hm : 1 ≤ m) (lam : ℝ) (hl : 0 ≤ lam) :
    ∫ y, exp (lam * (1 / (m:ℝ) - y ^ 2)) ∂(sphMarg m) ≤
      exp (3 * lam ^ 2 / (2 * (m:ℝ) ^ 2)) := by
  obtain ⟨hP, -, -, hI, h2, h4⟩ := rbc_sph_moments m hm
  set a := 1 / (m:ℝ) with ha
  set E := exp (lam * a) with hE
  have hE0 : 0 < E := exp_pos _
  have hpt : ∀ y : ℝ, exp (lam * (a - y ^ 2)) ≤
      E + (-(E * lam)) * y ^ 2 + (E * lam ^ 2 / 2) * y ^ 4 := by
    intro y
    have h := exp_neg_le_quad (mul_nonneg hl (sq_nonneg y))
    have e : exp (lam * (a - y ^ 2)) = E * exp (-(lam * y ^ 2)) := by
      rw [hE, ← exp_add]; ring_nf
    rw [e]
    calc E * exp (-(lam * y ^ 2)) ≤ E * (1 - lam * y ^ 2 + (lam * y ^ 2) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left h hE0.le
      _ = _ := by ring
  calc ∫ y, exp (lam * (a - y ^ 2)) ∂(sphMarg m)
      ≤ ∫ y, (E + (-(E * lam)) * y ^ 2 + (E * lam ^ 2 / 2) * y ^ 4) ∂(sphMarg m) :=
        integral_mono (hI _ (by fun_prop)) (hI _ (by fun_prop)) hpt
    _ = E + (-(E * lam)) * a + (E * lam ^ 2 / 2) * ∫ y, y ^ 4 ∂(sphMarg m) := by
        rw [poly_int hm, h2]
    _ ≤ E * (1 + (-(lam * a) + 3 * lam ^ 2 / (2 * (m:ℝ) ^ 2))) := by
        have h4' := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ E * lam ^ 2 / 2)
        have e : E * (1 + (-(lam * a) + 3 * lam ^ 2 / (2 * (m:ℝ) ^ 2))) =
            E + (-(E * lam)) * a + E * lam ^ 2 / 2 * (3 / (m:ℝ) ^ 2) := by ring
        rw [e]; linarith
    _ ≤ E * exp (-(lam * a) + 3 * lam ^ 2 / (2 * (m:ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (by linarith [add_one_le_exp (-(lam * a) + 3 * lam ^ 2 / (2 * (m:ℝ) ^ 2))]) hE0.le
    _ = exp (3 * lam ^ 2 / (2 * (m:ℝ) ^ 2)) := by rw [hE, ← exp_add]; ring_nf

lemma mgf_4 {m : ℕ} (hm : 1 ≤ m) (x4 lam : ℝ) (hx4 : 0 ≤ x4) (hl : 0 ≤ lam)
    (hlx : lam * x4 ≤ 1) :
    ∫ y, exp (lam * min (y ^ 4) x4) ∂(sphMarg m) ≤
      exp ((lam + lam ^ 2 * x4) * (3 / (m:ℝ) ^ 2)) := by
  obtain ⟨hP, -, -, hI, h2, h4⟩ := rbc_sph_moments m hm
  have hpt : ∀ y : ℝ, exp (lam * min (y ^ 4) x4) ≤
      1 + 0 * y ^ 2 + (lam + lam ^ 2 * x4) * y ^ 4 := by
    intro y
    set Y := min (y ^ 4) x4
    have hY0 : 0 ≤ Y := le_min (by positivity) hx4
    have hYx : Y ≤ x4 := min_le_right _ _
    have hYy : Y ≤ y ^ 4 := min_le_left _ _
    have hz0 : 0 ≤ lam * Y := mul_nonneg hl hY0
    have hz1 : lam * Y ≤ 1 := (mul_le_mul_of_nonneg_left hYx hl).trans hlx
    have hz : |lam * Y| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h1 := (abs_le.mp (abs_exp_sub_one_sub_id_le hz)).2
    have hsq : (lam * Y) ^ 2 ≤ lam ^ 2 * x4 * y ^ 4 := by
      have : Y ^ 2 ≤ x4 * y ^ 4 := by
        nlinarith [mul_le_mul_of_nonneg_right hYx hY0, mul_le_mul_of_nonneg_left hYy hx4]
      calc (lam * Y) ^ 2 = lam ^ 2 * Y ^ 2 := by ring
        _ ≤ lam ^ 2 * (x4 * y ^ 4) := mul_le_mul_of_nonneg_left this (sq_nonneg _)
        _ = _ := by ring
    have hly : lam * Y ≤ lam * y ^ 4 := mul_le_mul_of_nonneg_left hYy hl
    have : (lam + lam ^ 2 * x4) * y ^ 4 = lam * y ^ 4 + lam ^ 2 * x4 * y ^ 4 := by ring
    linarith
  calc ∫ y, exp (lam * min (y ^ 4) x4) ∂(sphMarg m)
      ≤ ∫ y, (1 + 0 * y ^ 2 + (lam + lam ^ 2 * x4) * y ^ 4) ∂(sphMarg m) :=
        integral_mono (hI _ (by fun_prop)) (hI _ (by fun_prop)) hpt
    _ = 1 + 0 * (1 / (m:ℝ)) + (lam + lam ^ 2 * x4) * ∫ y, y ^ 4 ∂(sphMarg m) := by
        rw [poly_int hm, h2]
    _ ≤ 1 + (lam + lam ^ 2 * x4) * (3 / (m:ℝ) ^ 2) := by
        have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ lam + lam ^ 2 * x4)
        linarith
    _ ≤ _ := by linarith [add_one_le_exp ((lam + lam ^ 2 * x4) * (3 / (m:ℝ) ^ 2))]


/-! ### sign flips of one row -/

noncomputable def sg (b : Bool) : ℝ := if b then 1 else -1

lemma sg_sq (b : Bool) : sg b ^ 2 = 1 := by cases b <;> simp [sg]

noncomputable def flipR {n : ℕ} (i : Fin n) (ε : Fin n → Bool) (t : Fin n → Fin n → ℝ) :
    Fin n → Fin n → ℝ :=
  fun i' k => if i' = i then sg (ε k) * t i' k else t i' k

lemma flipR_mp {n d : ℕ} (hd : n < d) (i : Fin n) (ε : Fin n → Bool) :
    MeasurePreserving (flipR i ε) (tLaw n d) (tLaw n d) := by
  have : ∀ i k, IsProbabilityMeasure (tComp n d i k) := tComp_prob hd
  have h1 : ∀ i' k : Fin n, MeasurePreserving (fun y : ℝ => if i' = i then sg (ε k) * y else y)
      (tComp n d i' k) (tComp n d i' k) := by
    intro i' k
    by_cases hi : i' = i
    · simp only [hi, if_true]
      cases hε : ε k
      · refine ⟨by fun_prop, ?_⟩
        have hneg : (fun y : ℝ => sg false * y) = fun y => -y := by funext y; simp [sg]
        rw [hneg]
        unfold tComp; split_ifs
        · exact (rbc_sph_moments _ (by have := k.isLt; omega)).2.1
        · rw [Measure.map_dirac' (by fun_prop)]; simp
      · have hid : (fun y : ℝ => sg true * y) = id := by funext y; simp [sg]
        rw [hid]; exact MeasurePreserving.id _
    · simp only [hi, if_false]; exact MeasurePreserving.id _
  have h2 : ∀ i' : Fin n, MeasurePreserving
      (fun (y : Fin n → ℝ) k => (fun y : ℝ => if i' = i then sg (ε k) * y else y) (y k))
      (Measure.pi fun k => tComp n d i' k) (Measure.pi fun k => tComp n d i' k) :=
    fun i' => measurePreserving_pi _ _ (h1 i')
  exact measurePreserving_pi _ _ h2

lemma tW_flipR_self {n : ℕ} (i : Fin n) (ε : Fin n → Bool) (t : Fin n → Fin n → ℝ)
    (k : Fin n) (hk : k < i) : tW (flipR i ε t) i k = sg (ε k) * tW t i k := by
  have h : ∀ l, (sg (ε l) * t i l) ^ 2 = t i l ^ 2 := fun l => by rw [mul_pow, sg_sq, one_mul]
  simp only [tW, flipR, if_true, hk, h]
  ring

lemma tW_flipR_other {n : ℕ} (i j : Fin n) (hij : i ≠ j) (ε : Fin n → Bool)
    (t : Fin n → Fin n → ℝ) (k : Fin n) : tW (flipR i ε t) j k = tW t j k := by
  have : ∀ l, flipR i ε t j l = t j l := fun l => by simp [flipR, hij.symm]
  simp only [tW, this]

lemma tW_cont {n : ℕ} (i k : Fin n) : Continuous fun t : Fin n → Fin n → ℝ => tW t i k := by
  have hp : ∀ k' : Fin n, Continuous fun t : Fin n → Fin n → ℝ =>
      ∏ l : Fin n, (if l < k' then Real.sqrt (1 - t i l ^ 2) else 1) := by
    intro k'
    refine continuous_finsetProd _ fun l _ => ?_
    by_cases hl : l < k'
    · simp only [hl, if_true]; fun_prop
    · simp only [hl, if_false]; fun_prop
  by_cases h1 : k < i
  · simp only [tW, h1, if_true]
    exact Continuous.mul (by fun_prop) (hp k)
  · by_cases h2 : k = i
    · subst h2
      simp only [tW, lt_irrefl, if_false, if_true]
      exact hp k
    · simp only [tW, h1, h2, if_false]; exact continuous_const

noncomputable def bk {n : ℕ} (i j : Fin n) (s : ℕ) (t : Fin n → Fin n → ℝ) (k : Fin n) : ℝ :=
  if k.val < s ∧ k < i then tW t i k * tW t j k else 0

noncomputable def Oval {n : ℕ} (i j : Fin n) (s : ℕ) (t : Fin n → Fin n → ℝ) : ℝ :=
  ∑ k, bk i j s t k

noncomputable def Bval {n : ℕ} (i j : Fin n) (s : ℕ) (t : Fin n → Fin n → ℝ) : ℝ :=
  ∑ k, bk i j s t k ^ 2

lemma bk_cont {n : ℕ} (i j : Fin n) (s : ℕ) (k : Fin n) :
    Continuous fun t : Fin n → Fin n → ℝ => bk i j s t k := by
  by_cases h : k.val < s ∧ k < i
  · simp only [bk, h, and_self, if_true]; exact (tW_cont i k).mul (tW_cont j k)
  · simp only [bk, h, if_false]; exact continuous_const

lemma bk_flipR {n : ℕ} (i j : Fin n) (hij : i ≠ j) (s : ℕ) (ε : Fin n → Bool)
    (t : Fin n → Fin n → ℝ) (k : Fin n) : bk i j s (flipR i ε t) k = sg (ε k) * bk i j s t k := by
  unfold bk
  split_ifs with h
  · rw [tW_flipR_self i ε t k h.2, tW_flipR_other i j hij]; ring
  · ring

lemma flipR_true {n : ℕ} (i : Fin n) (t : Fin n → Fin n → ℝ) : flipR i (fun _ => true) t = t := by
  funext i' k; simp [flipR, sg]

lemma flip_pt {n : ℕ} (i j : Fin n) (hij : i ≠ j) (s : ℕ) (lam : ℝ) (t : Fin n → Fin n → ℝ) :
    ∑ ε : Fin n → Bool, exp (lam * Oval i j s (flipR i ε t) - lam ^ 2 * Bval i j s (flipR i ε t) / 2)
      ≤ 2 ^ n := by
  have hfl : ∀ ε : Fin n → Bool,
      exp (lam * Oval i j s (flipR i ε t) - lam ^ 2 * Bval i j s (flipR i ε t) / 2) =
        ∏ k, exp (lam * sg (ε k) * bk i j s t k - lam ^ 2 * bk i j s t k ^ 2 / 2) := by
    intro ε
    simp only [Oval, Bval, bk_flipR i j hij]
    rw [← exp_sum]; congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, sg_sq]; ring
  simp_rw [hfl]
  have hps := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool))
    (fun k (b : Bool) => exp (lam * sg b * bk i j s t k - lam ^ 2 * bk i j s t k ^ 2 / 2))
  rw [Fintype.piFinset_univ] at hps
  rw [← hps]
  calc ∏ k, ∑ b ∈ (Finset.univ : Finset Bool),
        exp (lam * sg b * bk i j s t k - lam ^ 2 * bk i j s t k ^ 2 / 2)
      ≤ ∏ _k : Fin n, (2:ℝ) := by
        refine Finset.prod_le_prod (fun k _ => Finset.sum_nonneg fun b _ => (exp_pos _).le)
          fun k _ => ?_
        rw [Fintype.sum_bool]
        set x := lam * bk i j s t k
        have e : ∀ c : ℝ, lam * c * bk i j s t k - lam ^ 2 * bk i j s t k ^ 2 / 2 =
            c * x - x ^ 2 / 2 := by intro c; simp only [x]; ring
        rw [e, e]
        have hT : sg true = 1 := by simp [sg]
        have hF : sg false = -1 := by simp [sg]
        rw [hT, hF]
        have hc := cosh_le_exp_half_sq x
        rw [cosh_eq] at hc
        have h1 : exp (1 * x - x ^ 2 / 2) + exp (-1 * x - x ^ 2 / 2) =
            (exp x + exp (-x)) * exp (-(x ^ 2 / 2)) := by
          rw [add_mul, ← exp_add, ← exp_add]; ring_nf
        rw [h1]
        calc (exp x + exp (-x)) * exp (-(x ^ 2 / 2))
            ≤ (2 * exp (x ^ 2 / 2)) * exp (-(x ^ 2 / 2)) :=
              mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
          _ = 2 := by rw [mul_assoc, ← exp_add]; simp
    _ = 2 ^ n := by simp

lemma flip_integrable {n d : ℕ} (hd : n < d) (i j : Fin n) (hij : i ≠ j) (s : ℕ) (lam : ℝ) :
    Integrable (fun t => exp (lam * Oval i j s t - lam ^ 2 * Bval i j s t / 2)) (tLaw n d) := by
  have := tLaw_prob hd
  have hc : Continuous fun t : Fin n → Fin n → ℝ =>
      exp (lam * Oval i j s t - lam ^ 2 * Bval i j s t / 2) := by
    have := fun k => bk_cont i j s k
    unfold Oval Bval; fun_prop
  refine Integrable.of_bound hc.measurable.aestronglyMeasurable (2 ^ n)
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  refine le_trans ?_ (flip_pt i j hij s lam t)
  have := Finset.single_le_sum (f := fun ε : Fin n → Bool =>
      exp (lam * Oval i j s (flipR i ε t) - lam ^ 2 * Bval i j s (flipR i ε t) / 2))
    (fun ε _ => (exp_pos _).le) (Finset.mem_univ (fun _ => true))
  simpa only [flipR_true] using this

lemma flip_bound {n d : ℕ} (hd : n < d) (i j : Fin n) (hij : i ≠ j) (s : ℕ) (lam : ℝ) :
    ∫ t, exp (lam * Oval i j s t - lam ^ 2 * Bval i j s t / 2) ∂(tLaw n d) ≤ 1 := by
  have := tLaw_prob hd
  set h : (Fin n → Fin n → ℝ) → ℝ :=
    fun t => exp (lam * Oval i j s t - lam ^ 2 * Bval i j s t / 2) with hh
  have hc : Continuous h := by
    have := fun k => bk_cont i j s k
    simp only [hh]; unfold Oval Bval; fun_prop
  have hI := flip_integrable hd i j hij s lam
  have heq : ∀ ε : Fin n → Bool, ∫ t, h (flipR i ε t) ∂(tLaw n d) = ∫ t, h t ∂(tLaw n d) := by
    intro ε
    rw [← integral_map (flipR_mp hd i ε).measurable.aemeasurable
      hc.measurable.aestronglyMeasurable, (flipR_mp hd i ε).map_eq]
  have hIε : ∀ ε : Fin n → Bool, Integrable (fun t => h (flipR i ε t)) (tLaw n d) := by
    intro ε
    have := (flipR_mp hd i ε).integrable_comp hc.measurable.aestronglyMeasurable
    exact this.mpr hI
  have h1 : ∫ t, ∑ ε : Fin n → Bool, h (flipR i ε t) ∂(tLaw n d) = 2 ^ n * ∫ t, h t ∂(tLaw n d) := by
    rw [integral_finsetSum _ (fun ε _ => hIε ε)]
    simp_rw [heq]
    simp [Finset.sum_const, Finset.card_univ]
  have h2 : ∫ t, ∑ ε : Fin n → Bool, h (flipR i ε t) ∂(tLaw n d) ≤ 2 ^ n := by
    calc ∫ t, ∑ ε : Fin n → Bool, h (flipR i ε t) ∂(tLaw n d) ≤ ∫ _t, (2:ℝ) ^ n ∂(tLaw n d) :=
          integral_mono (integrable_finsetSum _ fun ε _ => hIε ε) (integrable_const _)
            fun t => flip_pt i j hij s lam t
      _ = 2 ^ n := by simp
  have h2n : (0:ℝ) < 2 ^ n := by positivity
  rw [h1] at h2
  have : 2 ^ n * ∫ t, h t ∂(tLaw n d) ≤ 2 ^ n * 1 := by linarith
  exact le_of_mul_le_mul_left this h2n


/-! ### algebra of the coordinate matrix -/

noncomputable def rowg {n : ℕ} (t : Fin n → Fin n → ℝ) (i : Fin n) (k : ℕ) : ℝ :=
  if h : k < n then t i ⟨k, h⟩ else 0

lemma rowg_val {n : ℕ} (t : Fin n → Fin n → ℝ) (i k : Fin n) : rowg t i k.val = t i k := by
  simp [rowg, k.isLt]

lemma telesc (g : ℕ → ℝ) (s : ℕ) :
    ∑ k ∈ Finset.range s, g k ^ 2 * ∏ l ∈ Finset.range k, (1 - g l ^ 2) =
      1 - ∏ l ∈ Finset.range s, (1 - g l ^ 2) := by
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_range_succ, ih, Finset.prod_range_succ]; ring

lemma bonf (s : ℕ) (a : ℕ → ℝ) (h0 : ∀ k < s, 0 ≤ a k) (h1 : ∀ k < s, a k ≤ 1) :
    1 - ∏ k ∈ Finset.range s, (1 - a k) ≤ ∑ k ∈ Finset.range s, a k ∧
    ∑ k ∈ Finset.range s, a k - (∑ k ∈ Finset.range s, a k) ^ 2 / 2 ≤
      1 - ∏ k ∈ Finset.range s, (1 - a k) := by
  induction s with
  | zero => simp
  | succ s ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun k hk => h0 k (by omega)) (fun k hk => h1 k (by omega))
    have hP0 : 0 ≤ ∏ k ∈ Finset.range s, (1 - a k) :=
      Finset.prod_nonneg fun k hk => by
        have := h1 k (by simp at hk; omega); linarith
    have hP1 : ∏ k ∈ Finset.range s, (1 - a k) ≤ 1 :=
      Finset.prod_le_one (fun k hk => by have := h1 k (by simp at hk; omega); linarith)
        fun k hk => by have := h0 k (by simp at hk; omega); linarith
    have ha0 := h0 s (by omega)
    have ha1 := h1 s (by omega)
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    set S := ∑ k ∈ Finset.range s, a k
    set P := ∏ k ∈ Finset.range s, (1 - a k)
    have e1 := mul_le_mul_of_nonneg_left hP1 ha0
    have e2 := mul_le_mul_of_nonneg_left ih1 ha0
    constructor
    · nlinarith
    · nlinarith [sq_nonneg (a s)]

lemma fin_sum_ite {n : ℕ} (F : ℕ → ℝ) (s : ℕ) (hs : s ≤ n) :
    ∑ k : Fin n, (if k.val < s then F k.val else 0) = ∑ k ∈ Finset.range s, F k := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < s then F k else 0) n, ← Finset.sum_filter]
  congr 1; ext k; simp; omega

lemma fin_prod_ite {n : ℕ} (F : ℕ → ℝ) (s : ℕ) (hs : s ≤ n) :
    ∏ k : Fin n, (if k.val < s then F k.val else 1) = ∏ k ∈ Finset.range s, F k := by
  rw [Fin.prod_univ_eq_prod_range (fun k => if k < s then F k else 1) n, ← Finset.prod_filter]
  congr 1; ext k; simp; omega

lemma prod_sqrt_mem {n : ℕ} (t : Fin n → Fin n → ℝ) (i k : Fin n) :
    0 ≤ ∏ l : Fin n, (if l < k then Real.sqrt (1 - t i l ^ 2) else 1) ∧
    ∏ l : Fin n, (if l < k then Real.sqrt (1 - t i l ^ 2) else 1) ≤ 1 := by
  constructor
  · exact Finset.prod_nonneg fun l _ => by split_ifs <;> positivity
  · refine Finset.prod_le_one (fun l _ => by split_ifs <;> positivity) fun l _ => ?_
    split_ifs
    · calc Real.sqrt (1 - t i l ^ 2) ≤ Real.sqrt 1 :=
            Real.sqrt_le_sqrt (by linarith [sq_nonneg (t i l)])
        _ = 1 := Real.sqrt_one
    · exact le_rfl

lemma abs_tW_le {n : ℕ} (t : Fin n → Fin n → ℝ) (i k : Fin n) (hk : k < i) :
    |tW t i k| ≤ |t i k| := by
  obtain ⟨h0, h1⟩ := prod_sqrt_mem t i k
  have e : tW t i k = t i k * ∏ l : Fin n, (if l < k then Real.sqrt (1 - t i l ^ 2) else 1) := by
    simp [tW, hk]
  rw [e, abs_mul, abs_of_nonneg h0]
  calc |t i k| * _ ≤ |t i k| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = |t i k| := mul_one _

lemma tW_sq {n : ℕ} (t : Fin n → Fin n → ℝ) (i k : Fin n) (hk : k < i)
    (h1 : ∀ l : Fin n, l < i → t i l ^ 2 ≤ 1) :
    tW t i k ^ 2 = rowg t i k.val ^ 2 * ∏ l ∈ Finset.range k.val, (1 - rowg t i l ^ 2) := by
  have hp : ∏ l : Fin n, (if l < k then Real.sqrt (1 - t i l ^ 2) else 1) =
      ∏ l ∈ Finset.range k.val, Real.sqrt (1 - rowg t i l ^ 2) := by
    rw [← fin_prod_ite (fun l => Real.sqrt (1 - rowg t i l ^ 2)) k.val k.isLt.le]
    refine Finset.prod_congr rfl fun l _ => ?_
    simp only [Fin.lt_def, rowg_val]
  have e : tW t i k = t i k * ∏ l : Fin n, (if l < k then Real.sqrt (1 - t i l ^ 2) else 1) := by
    simp [tW, hk]
  rw [e, hp, mul_pow, ← Finset.prod_pow, rowg_val]
  congr 1
  refine Finset.prod_congr rfl fun l hl => ?_
  have hl' : l < n := by simp at hl; omega
  have hli : (⟨l, hl'⟩ : Fin n) < i := by
    rw [Fin.lt_def]; simp at hl; rw [Fin.lt_def] at hk; simp; omega
  have := h1 ⟨l, hl'⟩ hli
  rw [Real.sq_sqrt]
  simp only [rowg, hl', dif_pos]; linarith

lemma diag_eq {n : ℕ} (t : Fin n → Fin n → ℝ) (i : Fin n) (s : ℕ) (hs : s ≤ i.val)
    (h1 : ∀ l : Fin n, l < i → t i l ^ 2 ≤ 1) :
    ipUpTo s (tW t) i i = 1 - ∏ l ∈ Finset.range s, (1 - rowg t i l ^ 2) := by
  rw [← telesc (rowg t i) s, ← fin_sum_ite (n := n) (fun k => rowg t i k ^ 2 *
    ∏ l ∈ Finset.range k, (1 - rowg t i l ^ 2)) s (by have := i.isLt; omega)]
  unfold ipUpTo
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · rw [← tW_sq t i k (by rw [Fin.lt_def]; omega) h1]; ring
  · rfl

lemma Msum {n d : ℕ} (hd10 : 10 * (n:ℝ) ≤ d) (hn : 0 < n) (s : ℕ) (hs : s ≤ n) :
    0 ≤ ∑ k ∈ Finset.range s, 1 / ((d - k : ℕ) : ℝ) - (s:ℝ) / d ∧
    ∑ k ∈ Finset.range s, 1 / ((d - k : ℕ) : ℝ) - (s:ℝ) / d ≤ 2 * (n:ℝ) ^ 2 / (d:ℝ) ^ 2 := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hdpos : (0:ℝ) < d := by linarith
  have hsd : (s:ℝ) / d = ∑ k ∈ Finset.range s, 1 / (d:ℝ) := by
    simp [Finset.sum_const, Finset.card_range]; ring
  rw [hsd, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range s, 0 ≤ 1 / ((d - k : ℕ) : ℝ) - 1 / (d:ℝ) ∧
      1 / ((d - k : ℕ) : ℝ) - 1 / (d:ℝ) ≤ 2 * n / (d:ℝ) ^ 2 := by
    intro k hk
    have hks : k < s := by simpa using hk
    have hkn : (k:ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hks hs)
    have hkd : k ≤ d := by
      have : (k:ℝ) ≤ d := by linarith
      exact_mod_cast this
    rw [Nat.cast_sub hkd]
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have hdk : (d:ℝ) / 2 ≤ d - k := by linarith
    have hdkpos : (0:ℝ) < d - k := by linarith
    constructor
    · rw [sub_nonneg]; exact one_div_le_one_div_of_le hdkpos (by linarith)
    · rw [div_sub_div _ _ hdkpos.ne' hdpos.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hdk hnpos.le, mul_le_mul_of_nonneg_right hkn.le hdpos.le]
  constructor
  · exact Finset.sum_nonneg fun k hk => (hterm k hk).1
  · calc ∑ k ∈ Finset.range s, (1 / ((d - k : ℕ) : ℝ) - 1 / (d:ℝ))
        ≤ ∑ _k ∈ Finset.range s, 2 * (n:ℝ) / (d:ℝ) ^ 2 := Finset.sum_le_sum fun k hk => (hterm k hk).2
      _ = s * (2 * n / (d:ℝ) ^ 2) := by simp
      _ ≤ n * (2 * n / (d:ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
      _ = 2 * (n:ℝ) ^ 2 / (d:ℝ) ^ 2 := by ring

lemma diag_num (S M P sd u thr e1 e2 : ℝ) (hb1 : 1 - P ≤ S) (hb2 : S - S ^ 2 / 2 ≤ 1 - P)
    (hSM : S - M < u) (hMS : M - S < u) (hM1 : 0 ≤ M - sd) (hM2 : M - sd ≤ e1) (hS0 : 0 ≤ S)
    (hSx : S ≤ e2) (h1 : u + e1 ≤ thr) (h2 : u + e2 ^ 2 / 2 ≤ thr) : |1 - P - sd| ≤ thr := by
  have hS2 : S ^ 2 ≤ e2 ^ 2 := pow_le_pow_left₀ hS0 hSx 2
  rw [abs_le]; constructor <;> nlinarith

/-! ### bad events and their probabilities -/

noncomputable def fU {n : ℕ} (d : ℕ) (x2 : ℝ) (i : Fin n) (s : ℕ) (k : Fin n) (y : ℝ) : ℝ :=
  if k.val < s ∧ k < i then min (y ^ 2) x2 - 1 / ((d - k.val : ℕ) : ℝ) else 0

noncomputable def fL {n : ℕ} (d : ℕ) (i : Fin n) (s : ℕ) (k : Fin n) (y : ℝ) : ℝ :=
  if k.val < s ∧ k < i then 1 / ((d - k.val : ℕ) : ℝ) - y ^ 2 else 0

noncomputable def f4 {n : ℕ} (x4 : ℝ) (i : Fin n) (k : Fin n) (y : ℝ) : ℝ :=
  if k < i then min (y ^ 4) x4 else 0

def Tb (n : ℕ) (x : ℝ) : Set (Fin n → Fin n → ℝ) :=
  ⋃ p : Fin n × Fin n, {t | p.2 < p.1 ∧ x ≤ |t p.1 p.2|}

def Ub (n d : ℕ) (x2 u : ℝ) : Set (Fin n → Fin n → ℝ) :=
  ⋃ p : Fin n × Fin (n + 1), {t | u ≤ ∑ k, fU d x2 p.1 p.2.val k (t p.1 k)}

def Lb (n d : ℕ) (u : ℝ) : Set (Fin n → Fin n → ℝ) :=
  ⋃ p : Fin n × Fin (n + 1), {t | u ≤ ∑ k, fL d p.1 p.2.val k (t p.1 k)}

def Db (n : ℕ) (x4 c4 : ℝ) : Set (Fin n → Fin n → ℝ) :=
  ⋃ i : Fin n, {t | c4 ≤ ∑ k, f4 x4 i k (t i k)}

def Ob (n : ℕ) (uO c4 lO : ℝ) : Set (Fin n → Fin n → ℝ) :=
  ⋃ q : Fin n × Fin n × Fin (n + 1) × Bool, {t | q.1 ≠ q.2.1 ∧
    lO * uO - lO ^ 2 * c4 / 2 ≤ (sg q.2.2.2 * lO) * Oval q.1 q.2.1 q.2.2.1.val t -
      (sg q.2.2.2 * lO) ^ 2 * Bval q.1 q.2.1 q.2.2.1.val t / 2}

lemma incl {n d : ℕ} (hn : 0 < n) (hd10 : 10 * (n:ℝ) ≤ d) (x2 u uO c4 lO : ℝ) (hx2 : 0 < x2)
    (hx21 : x2 ≤ 1) (hxlog : Real.sqrt x2 ≤ 10 * Real.sqrt (Real.log d / d))
    (huO : uO = 10 * Real.sqrt (n * Real.log n) / d)
    (hd1 : u + 2 * (n:ℝ) ^ 2 / (d:ℝ) ^ 2 ≤ uO) (hd2 : u + (n * x2) ^ 2 / 2 ≤ uO) (hlO : 0 < lO) :
    (eventFn n d)ᶜ ⊆
      Tb n (Real.sqrt x2) ∪ Ub n d x2 u ∪ Lb n d u ∪ Db n (x2 ^ 2) c4 ∪ Ob n uO c4 lO := by
  intro t ht
  by_contra hno
  apply ht
  simp only [Set.mem_union, not_or] at hno
  obtain ⟨⟨⟨⟨hT, hU⟩, hL⟩, hD⟩, hO⟩ := hno
  simp only [Tb, Ub, Lb, Db, Ob, Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_and, not_le,
    Prod.forall] at hT hU hL hD hO
  have hsq : ∀ i k : Fin n, k < i → t i k ^ 2 < x2 := by
    intro i k hk
    have h := hT i k hk
    calc t i k ^ 2 = |t i k| ^ 2 := (sq_abs _).symm
      _ < Real.sqrt x2 ^ 2 := pow_lt_pow_left₀ h (abs_nonneg _) two_ne_zero
      _ = x2 := Real.sq_sqrt hx2.le
  have h1 : ∀ i l : Fin n, l < i → t i l ^ 2 ≤ 1 := fun i l hl => ((hsq i l hl).trans_le hx21).le
  have h4 : ∀ i k : Fin n, k < i → t i k ^ 4 ≤ x2 ^ 2 := by
    intro i k hk
    have := hsq i k hk
    have h0 := sq_nonneg (t i k)
    calc t i k ^ 4 = (t i k ^ 2) ^ 2 := by ring
      _ ≤ x2 ^ 2 := pow_le_pow_left₀ h0 this.le 2
  have hD' : ∀ i : Fin n, ∑ k, (if k < i then t i k ^ 4 else 0) < c4 := by
    intro i
    have e : ∑ k, (if k < i then t i k ^ 4 else 0) = ∑ k, f4 (x2 ^ 2) i k (t i k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [f4]; split_ifs with hk
      · rw [min_eq_left (h4 i k hk)]
      · rfl
    rw [e]; exact hD i
  intro s hs1 hsn
  refine ⟨?_, ?_, ?_⟩
  · intro i j hj hsi
    have hji : j < i := by rw [Fin.lt_def]; omega
    calc |tW t i j| ≤ |t i j| := abs_tW_le t i j hji
      _ ≤ Real.sqrt x2 := (hT i j hji).le
      _ ≤ _ := hxlog
  · intro i hsi
    have hs : s ≤ i.val := by omega
    have hsn' : s < n + 1 := by omega
    have hin : s ≤ n := by have := i.isLt; omega
    rw [diag_eq t i s hs (h1 i)]
    have hg : ∀ k < s, rowg t i k ^ 2 < x2 := by
      intro k hk
      have hkn : k < n := by omega
      have : rowg t i k = t i ⟨k, hkn⟩ := by simp [rowg, hkn]
      rw [this]; exact hsq i ⟨k, hkn⟩ (by rw [Fin.lt_def]; simp; omega)
    obtain ⟨hb1, hb2⟩ := bonf s (fun k => rowg t i k ^ 2) (fun k _ => sq_nonneg _)
      (fun k hk => ((hg k hk).trans_le hx21).le)
    have hUeq : ∑ k, fU d x2 i s k (t i k) =
        ∑ k ∈ Finset.range s, rowg t i k ^ 2 -
          ∑ k ∈ Finset.range s, 1 / ((d - k : ℕ) : ℝ) := by
      rw [← Finset.sum_sub_distrib, ← fin_sum_ite _ s hin]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [fU]
      by_cases hk : k.val < s
      · have hki : k < i := by rw [Fin.lt_def]; omega
        rw [if_pos ⟨hk, hki⟩, if_pos hk, min_eq_left (hsq i k hki).le, rowg_val]
      · rw [if_neg (fun h => hk h.1), if_neg hk]
    have hLeq : ∑ k, fL d i s k (t i k) =
        ∑ k ∈ Finset.range s, 1 / ((d - k : ℕ) : ℝ) -
          ∑ k ∈ Finset.range s, rowg t i k ^ 2 := by
      rw [← Finset.sum_sub_distrib, ← fin_sum_ite _ s hin]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [fL]
      by_cases hk : k.val < s
      · have hki : k < i := by rw [Fin.lt_def]; omega
        rw [if_pos ⟨hk, hki⟩, if_pos hk, rowg_val]
      · rw [if_neg (fun h => hk h.1), if_neg hk]
    have hSM := hU i ⟨s, hsn'⟩
    have hMS := hL i ⟨s, hsn'⟩
    simp only at hSM hMS
    rw [hUeq] at hSM
    rw [hLeq] at hMS
    obtain ⟨hM1, hM2⟩ := Msum hd10 hn s hin
    have hS0 : 0 ≤ ∑ k ∈ Finset.range s, rowg t i k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
    have hSx : ∑ k ∈ Finset.range s, rowg t i k ^ 2 ≤ n * x2 := by
      calc ∑ k ∈ Finset.range s, rowg t i k ^ 2 ≤ ∑ _k ∈ Finset.range s, x2 :=
            Finset.sum_le_sum fun k hk => (hg k (by simpa using hk)).le
        _ = s * x2 := by simp
        _ ≤ n * x2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hin) hx2.le
    rw [← huO]
    exact diag_num _ _ _ _ u uO _ _ hb1 hb2 hSM hMS hM1 hM2 hS0 hSx hd1 hd2
  · intro i j hsi hij
    have hs : s ≤ i.val := by omega
    have hsn' : s < n + 1 := by omega
    have hOeq : Oval i j s t = ipUpTo s (tW t) i j := by
      unfold Oval ipUpTo bk
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k.val < s
      · rw [if_pos ⟨hk, by rw [Fin.lt_def]; omega⟩, if_pos hk]
      · rw [if_neg (fun h => hk h.1), if_neg hk]
    have hB : Bval i j s t ≤ c4 := by
      have hterm : ∀ k, bk i j s t k ^ 2 ≤
          ((if k < i then t i k ^ 4 else 0) + (if k < j then t j k ^ 4 else 0)) / 2 := by
        intro k
        unfold bk
        by_cases hg : k.val < s ∧ k < i
        · have hkj : k < j := hg.2.trans hij
          rw [if_pos hg, if_pos hg.2, if_pos hkj]
          have ha : tW t i k ^ 2 ≤ t i k ^ 2 := sq_le_sq.mpr (abs_tW_le t i k hg.2)
          have hb : tW t j k ^ 2 ≤ t j k ^ 2 := sq_le_sq.mpr (abs_tW_le t j k hkj)
          calc (tW t i k * tW t j k) ^ 2 = tW t i k ^ 2 * tW t j k ^ 2 := by ring
            _ ≤ t i k ^ 2 * t j k ^ 2 := mul_le_mul ha hb (sq_nonneg _) (sq_nonneg _)
            _ ≤ (t i k ^ 4 + t j k ^ 4) / 2 := by nlinarith [sq_nonneg (t i k ^ 2 - t j k ^ 2)]
        · rw [if_neg hg]
          have e1 : 0 ≤ (if k < i then t i k ^ 4 else 0) := by split_ifs <;> positivity
          have e2 : 0 ≤ (if k < j then t j k ^ 4 else 0) := by split_ifs <;> positivity
          nlinarith
      calc Bval i j s t ≤ ∑ k, ((if k < i then t i k ^ 4 else 0) +
            (if k < j then t j k ^ 4 else 0)) / 2 := Finset.sum_le_sum fun k _ => hterm k
        _ = ((∑ k, (if k < i then t i k ^ 4 else 0)) +
            ∑ k, (if k < j then t j k ^ 4 else 0)) / 2 := by
              rw [← Finset.sum_div, Finset.sum_add_distrib]
        _ ≤ c4 := by linarith [hD' i, hD' j]
    have hp := hO i j ⟨s, hsn'⟩ true (ne_of_lt hij)
    have hm := hO i j ⟨s, hsn'⟩ false (ne_of_lt hij)
    rw [show sg true = 1 by simp [sg]] at hp
    rw [show sg false = -1 by simp [sg]] at hm
    simp only at hp hm
    rw [← hOeq, ← huO, abs_le]
    have hcB := mul_nonneg (sq_nonneg lO) (sub_nonneg.mpr hB)
    constructor
    · have h' : lO * (-Oval i j s t) < lO * uO := by nlinarith
      have := lt_of_mul_lt_mul_left h' hlO.le
      linarith
    · have h' : lO * Oval i j s t < lO * uO := by nlinarith
      exact (lt_of_mul_lt_mul_left h' hlO.le).le

lemma exp_neg_log_eq {n : ℕ} (hn : 0 < n) (k : ℕ) :
    exp (-((k:ℝ) * Real.log n)) = 1 / (n:ℝ) ^ k := by
  rw [exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity), one_div]

lemma basic {n d : ℕ} (hn : 25 ≤ n) (hd : (n:ℝ) ^ 2 ≤ d) :
    n < d ∧ 10 * (n:ℝ) ≤ d ∧ 0 < (d:ℝ) ∧ 25 * (n:ℝ) ≤ d := by
  have hn' : (25:ℝ) ≤ n := by exact_mod_cast hn
  have h25 : 25 * (n:ℝ) ≤ d := by nlinarith
  refine ⟨?_, by linarith, by linarith, h25⟩
  have : (n:ℝ) < d := by linarith
  exact_mod_cast this

lemma mfacts {n d : ℕ} (hd10 : 10 * (n:ℝ) ≤ d) (hn : 1 ≤ n) (k : Fin n) :
    ((d - k.val : ℕ) : ℝ) = d - k.val ∧ 9 / 10 * (d:ℝ) ≤ ((d - k.val : ℕ) : ℝ) ∧
    3 ≤ d - k.val ∧ (d:ℝ) / 2 ≤ ((d - k.val : ℕ) : ℝ) - 1 := by
  have hk : (k.val:ℝ) < n := by exact_mod_cast k.isLt
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hkd : k.val ≤ d := by
    have : (k.val:ℝ) ≤ d := by linarith
    exact_mod_cast this
  have e : ((d - k.val : ℕ) : ℝ) = d - k.val := Nat.cast_sub hkd
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [e]; linarith
  · have h3 : (3:ℝ) ≤ d - k.val := by linarith
    have : ((3:ℕ):ℝ) ≤ ((d - k.val : ℕ) : ℝ) := by rw [e]; simpa using h3
    exact_mod_cast this
  · rw [e]; linarith

lemma cm_le {m d c c' : ℝ} (hd : 0 < d) (hm : 9 / 10 * d ≤ m) (hc' : 0 ≤ c')
    (h : c ≤ 81 / 100 * c') : c / m ^ 2 ≤ c' / d ^ 2 := by
  have hm0 : 0 < m := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : 81 / 100 * d ^ 2 ≤ m ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hc', mul_le_mul_of_nonneg_right h (sq_nonneg d)]

lemma tail_one {n d : ℕ} (hn : 0 < n) (hL1 : 1 ≤ Real.log n) (m : ℕ) (hm3 : 3 ≤ m)
    (hmd : (d:ℝ) / 2 ≤ (m:ℝ) - 1) (hd : 0 < (d:ℝ)) (hx1 : 24 * Real.log n / d < 1) :
    (sphMarg m).real {y | Real.sqrt (24 * Real.log n / d) ≤ |y|} ≤ 1 / (n:ℝ) ^ 6 := by
  have hx2pos : 0 < 24 * Real.log n / d := by positivity
  have hx0 : 0 < Real.sqrt (24 * Real.log n / d) := Real.sqrt_pos.mpr hx2pos
  have hxl : Real.sqrt (24 * Real.log n / d) < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using hx1
  refine (rbc_sph_tail m hm3 _ hx0 hxl).trans ?_
  rw [Real.sq_sqrt hx2pos.le]
  have e : (d:ℝ) / 2 * (24 * Real.log n / d) = 12 * Real.log n := by field_simp; ring
  have hA : 6 * Real.log n ≤ ((m:ℝ) - 1) * (24 * Real.log n / d) / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hmd hx2pos.le]
  have hB : 2 ≤ Real.sqrt ((m:ℝ) - 1) * Real.sqrt (24 * Real.log n / d) := by
    rw [← Real.sqrt_mul (by linarith), Real.le_sqrt' (by norm_num)]
    nlinarith
  calc 2 * exp (-(((m:ℝ) - 1) * (24 * Real.log n / d) / 2)) /
        (Real.sqrt ((m:ℝ) - 1) * Real.sqrt (24 * Real.log n / d))
      ≤ 2 * exp (-(((m:ℝ) - 1) * (24 * Real.log n / d) / 2)) / 2 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hB
    _ = exp (-(((m:ℝ) - 1) * (24 * Real.log n / d) / 2)) := by ring
    _ ≤ exp (-(((6:ℕ):ℝ) * Real.log n)) := exp_le_exp.mpr (by push_cast; linarith)
    _ = 1 / (n:ℝ) ^ 6 := exp_neg_log_eq hn 6

lemma card_le {n : ℕ} (hn : 3 ≤ n) (a b : ℕ) (hab : a + 1 ≤ b) (c : ℝ) (hc : (c:ℝ) ≤ (n:ℝ) ^ a)
    : c * (1 / (n:ℝ) ^ b) ≤ 1 / n := by
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  rw [mul_one_div, div_le_div_iff₀ (by positivity) hn0, one_mul]
  calc c * n ≤ (n:ℝ) ^ a * n := mul_le_mul_of_nonneg_right hc hn0.le
    _ = (n:ℝ) ^ (a + 1) := by ring
    _ ≤ (n:ℝ) ^ b := pow_le_pow_right₀ h1 hab

lemma bound_T {n d : ℕ} (hn : 25 ≤ n) (hd : (n:ℝ) ^ 2 ≤ d) (hL1 : 1 ≤ Real.log n) :
    (tLaw n d).real (Tb n (Real.sqrt (24 * Real.log n / d))) ≤ 1 / n := by
  obtain ⟨hnd, hd10, hdpos, h25⟩ := basic hn hd
  have := tLaw_prob hnd
  have hn0 : 0 < n := by omega
  have hx1 : 24 * Real.log n / d < 1 := by
    rw [div_lt_one hdpos]
    have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < n)
    linarith
  have hp : ∀ p : Fin n × Fin n, (tLaw n d).real {t : Fin n → Fin n → ℝ | p.2 < p.1 ∧
      Real.sqrt (24 * Real.log n / d) ≤ |t p.1 p.2|} ≤ 1 / (n:ℝ) ^ 6 := by
    intro p
    by_cases hk : p.2 < p.1
    · have hsub : {t : Fin n → Fin n → ℝ | p.2 < p.1 ∧
          Real.sqrt (24 * Real.log n / d) ≤ |t p.1 p.2|} ⊆
          (fun t : Fin n → Fin n → ℝ => t p.1 p.2) ⁻¹'
            {y | Real.sqrt (24 * Real.log n / d) ≤ |y|} := fun t ht => ht.2
      refine (measureReal_mono hsub).trans ?_
      rw [(entry_mp hnd p.1 p.2).measureReal_preimage
        (measurableSet_le measurable_const continuous_abs.measurable).nullMeasurableSet,
        tComp_lt hk]
      obtain ⟨-, -, h3, hmd⟩ := mfacts hd10 (by omega) p.2
      exact tail_one hn0 hL1 _ h3 hmd hdpos hx1
    · have : {t : Fin n → Fin n → ℝ | p.2 < p.1 ∧
          Real.sqrt (24 * Real.log n / d) ≤ |t p.1 p.2|} = ∅ := by
        ext t; simp [hk]
      rw [this, measureReal_empty]; positivity
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc ∑ p : Fin n × Fin n, (tLaw n d).real {t : Fin n → Fin n → ℝ | p.2 < p.1 ∧
          Real.sqrt (24 * Real.log n / d) ≤ |t p.1 p.2|}
      ≤ ∑ _p : Fin n × Fin n, 1 / (n:ℝ) ^ 6 := Finset.sum_le_sum fun p _ => hp p
    _ = ((n * n : ℕ) : ℝ) * (1 / (n:ℝ) ^ 6) := by simp [Finset.sum_const, Finset.card_univ]
    _ ≤ 1 / n := card_le (by omega) 2 6 (by norm_num) _ (by push_cast; nlinarith)

lemma sqrt_facts {n : ℕ} (hn : 25 ≤ n) (hL1 : 1 ≤ Real.log n)
    (hsq : 290 * Real.log n ^ 2 ≤ Real.sqrt n) :
    Real.sqrt (n * Real.log n) ^ 2 = n * Real.log n ∧
    Real.sqrt (n * Real.log n) ≤ Real.sqrt n * Real.log n ∧
    Real.sqrt n ≤ Real.sqrt (n * Real.log n) ∧ Real.sqrt n * Real.sqrt n = n ∧
    84100 * Real.log n ^ 4 ≤ n := by
  have hnr : (25:ℝ) ≤ n := by exact_mod_cast hn
  have hL0 : 0 ≤ Real.log n := by linarith
  have hsn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by positivity)
  refine ⟨Real.sq_sqrt (by positivity), ?_, Real.sqrt_le_sqrt (by nlinarith), hsn, ?_⟩
  · calc Real.sqrt (n * Real.log n) ≤ Real.sqrt (n * Real.log n ^ 2) :=
          Real.sqrt_le_sqrt (by
            have hLL : Real.log n ≤ Real.log n ^ 2 := by nlinarith
            nlinarith [mul_le_mul_of_nonneg_left hLL (by positivity : (0:ℝ) ≤ n)])
      _ = Real.sqrt n * Real.log n := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hL0]
  · have h0 : 0 ≤ 290 * Real.log n ^ 2 := by positivity
    nlinarith [mul_le_mul hsq hsq h0 (Real.sqrt_nonneg _)]

lemma bound_U {n d : ℕ} (hn : 25 ≤ n) (hd : (n:ℝ) ^ 2 ≤ d) (hL1 : 1 ≤ Real.log n)
    (hsq : 290 * Real.log n ^ 2 ≤ Real.sqrt n) :
    (tLaw n d).real (Ub n d (24 * Real.log n / d) (9 * Real.sqrt (n * Real.log n) / d)) ≤
      1 / n := by
  obtain ⟨hnd, hd10, hdpos, h25⟩ := basic hn hd
  obtain ⟨hr2, hrle, hrn, hsn, h84⟩ := sqrt_facts hn hL1 hsq
  have hn0 : 0 < n := by omega
  have hnr : (25:ℝ) ≤ n := by exact_mod_cast hn
  have hL0 : 0 ≤ Real.log n := by linarith
  have hr0 : 0 ≤ Real.sqrt (n * Real.log n) := Real.sqrt_nonneg _
  have hx21 : 24 * Real.log n / d ≤ 1 := by
    rw [div_le_one hdpos]
    have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < n)
    linarith
  set L := Real.log n with hL
  set r := Real.sqrt (n * L) with hr
  set lam := 9 * r * d / (10 * n) with hlam
  have hLr : L = r ^ 2 / n := by rw [hr2]; field_simp
  have hlam0 : 0 ≤ lam := by positivity
  have hlx : lam * (24 * L / d) ≤ 1 := by
    have e : lam * (24 * L / d) = 108 * r * L / (5 * n) := by rw [hlam]; field_simp; ring
    rw [e, div_le_one (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hrle hL0
    have h2 := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg (n:ℝ))
    nlinarith
  have h1m : ∀ k : Fin n, 1 / ((d - k.val : ℕ) : ℝ) ≤ 24 * L / d := by
    intro k
    obtain ⟨-, h9, -, -⟩ := mfacts hd10 (by omega) k
    rw [div_le_div_iff₀ (by linarith) hdpos]
    nlinarith
  have hp : ∀ p : Fin n × Fin (n + 1), (tLaw n d).real {t : Fin n → Fin n → ℝ |
      9 * r / d ≤ ∑ k, fU d (24 * L / d) p.1 p.2.val k (t p.1 k)} ≤ 1 / (n:ℝ) ^ 4 := by
    intro p
    have := tComp_prob hnd
    refine (chernoff_row hnd p.1 (fU d (24 * L / d) p.1 p.2.val) ?_ 1 ?_ lam hlam0 (9 * r / d)
      (fun k => if k.val < p.2.val ∧ k < p.1 then 4 * lam ^ 2 / ((d - k.val : ℕ) : ℝ) ^ 2
        else 0) ?_).trans ?_
    · intro k
      by_cases hg : k.val < p.2.val ∧ k < p.1
      · have e : fU d (24 * L / d) p.1 p.2.val k =
            fun y => min (y ^ 2) (24 * L / d) - 1 / ((d - k.val : ℕ) : ℝ) :=
          funext fun y => if_pos hg
        rw [e]; exact (by fun_prop : Continuous _).measurable
      · have e : fU d (24 * L / d) p.1 p.2.val k = fun _ => 0 := funext fun y => if_neg hg
        rw [e]; exact measurable_const
    · intro k y
      unfold fU
      split_ifs
      · have := min_le_right (y ^ 2) (24 * L / d)
        have : 0 ≤ 1 / ((d - k.val : ℕ) : ℝ) := by positivity
        linarith
      · norm_num
    · intro k
      by_cases hg : k.val < p.2.val ∧ k < p.1
      · simp only [fU, if_pos hg]
        rw [tComp_lt hg.2]
        obtain ⟨-, -, h3, -⟩ := mfacts hd10 (by omega) k
        exact mgf_up (by omega) _ lam (h1m k) hlam0 hlx
      · simp only [fU, if_neg hg]; simp
    · have hsumB : ∑ k : Fin n, (if k.val < p.2.val ∧ k < p.1 then
          4 * lam ^ 2 / ((d - k.val : ℕ) : ℝ) ^ 2 else 0) ≤ n * (5 * lam ^ 2 / (d:ℝ) ^ 2) := by
        calc _ ≤ ∑ _k : Fin n, 5 * lam ^ 2 / (d:ℝ) ^ 2 := Finset.sum_le_sum fun k _ => by
              split_ifs
              · obtain ⟨-, h9, -, -⟩ := mfacts hd10 (by omega) k
                exact cm_le hdpos h9 (by positivity) (by nlinarith [sq_nonneg lam])
              · positivity
          _ = _ := by simp
      have e1 : -lam * (9 * r / d) + n * (5 * lam ^ 2 / (d:ℝ) ^ 2) = -(81 / 20 * L) := by
        rw [hlam, hLr]; field_simp; ring
      calc exp (-lam * (9 * r / d) + ∑ k : Fin n, (if k.val < p.2.val ∧ k < p.1 then
            4 * lam ^ 2 / ((d - k.val : ℕ) : ℝ) ^ 2 else 0))
          ≤ exp (-(((4:ℕ):ℝ) * L)) := by
            apply exp_le_exp.mpr; push_cast; linarith
        _ = 1 / (n:ℝ) ^ 4 := exp_neg_log_eq hn0 4
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc ∑ p : Fin n × Fin (n + 1), (tLaw n d).real {t : Fin n → Fin n → ℝ |
          9 * r / d ≤ ∑ k, fU d (24 * L / d) p.1 p.2.val k (t p.1 k)}
      ≤ ∑ _p : Fin n × Fin (n + 1), 1 / (n:ℝ) ^ 4 := Finset.sum_le_sum fun p _ => hp p
    _ = ((n * (n + 1) : ℕ) : ℝ) * (1 / (n:ℝ) ^ 4) := by simp [Finset.sum_const, Finset.card_univ]
    _ ≤ 1 / n := card_le (by omega) 3 4 (by norm_num) _ (by
        push_cast
        have h := (show (n:ℝ) + 1 ≤ (n:ℝ) ^ 2 by nlinarith)
        nlinarith [mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ n)])

lemma bound_L {n d : ℕ} (hn : 25 ≤ n) (hd : (n:ℝ) ^ 2 ≤ d) (hL1 : 1 ≤ Real.log n)
    (hsq : 290 * Real.log n ^ 2 ≤ Real.sqrt n) :
    (tLaw n d).real (Lb n d (9 * Real.sqrt (n * Real.log n) / d)) ≤ 1 / n := by
  obtain ⟨hnd, hd10, hdpos, h25⟩ := basic hn hd
  obtain ⟨hr2, hrle, hrn, hsn, h84⟩ := sqrt_facts hn hL1 hsq
  have hn0 : 0 < n := by omega
  have hnr : (25:ℝ) ≤ n := by exact_mod_cast hn
  have hr0 : 0 ≤ Real.sqrt (n * Real.log n) := Real.sqrt_nonneg _
  set L := Real.log n with hL
  set r := Real.sqrt (n * L) with hr
  set lam := 9 * r * d / (4 * n) with hlam
  have hLr : L = r ^ 2 / n := by rw [hr2]; field_simp
  have hlam0 : 0 ≤ lam := by positivity
  have hp : ∀ p : Fin n × Fin (n + 1), (tLaw n d).real {t : Fin n → Fin n → ℝ |
      9 * r / d ≤ ∑ k, fL d p.1 p.2.val k (t p.1 k)} ≤ 1 / (n:ℝ) ^ 4 := by
    intro p
    have := tComp_prob hnd
    refine (chernoff_row hnd p.1 (fL d p.1 p.2.val) ?_ 1 ?_ lam hlam0 (9 * r / d)
      (fun k => if k.val < p.2.val ∧ k < p.1 then
        3 * lam ^ 2 / (2 * ((d - k.val : ℕ) : ℝ) ^ 2) else 0) ?_).trans ?_
    · intro k
      by_cases hg : k.val < p.2.val ∧ k < p.1
      · have e : fL d p.1 p.2.val k = fun y => 1 / ((d - k.val : ℕ) : ℝ) - y ^ 2 :=
          funext fun y => if_pos hg
        rw [e]; exact (by fun_prop : Continuous _).measurable
      · have e : fL d p.1 p.2.val k = fun _ => 0 := funext fun y => if_neg hg
        rw [e]; exact measurable_const
    · intro k y
      unfold fL
      split_ifs
      · obtain ⟨-, h9, -, -⟩ := mfacts hd10 (by omega) k
        have : 1 / ((d - k.val : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        nlinarith [sq_nonneg y]
      · norm_num
    · intro k
      by_cases hg : k.val < p.2.val ∧ k < p.1
      · simp only [fL, if_pos hg]
        rw [tComp_lt hg.2]
        obtain ⟨-, -, h3, -⟩ := mfacts hd10 (by omega) k
        exact mgf_lo (by omega) lam hlam0
      · simp only [fL, if_neg hg]; simp
    · have hsumB : ∑ k : Fin n, (if k.val < p.2.val ∧ k < p.1 then
          3 * lam ^ 2 / (2 * ((d - k.val : ℕ) : ℝ) ^ 2) else 0) ≤
            n * (2 * lam ^ 2 / (d:ℝ) ^ 2) := by
        calc _ ≤ ∑ _k : Fin n, 2 * lam ^ 2 / (d:ℝ) ^ 2 := Finset.sum_le_sum fun k _ => by
              split_ifs
              · obtain ⟨-, h9, -, -⟩ := mfacts hd10 (by omega) k
                rw [show 3 * lam ^ 2 / (2 * ((d - k.val : ℕ) : ℝ) ^ 2) =
                  (3 * lam ^ 2 / 2) / ((d - k.val : ℕ) : ℝ) ^ 2 by ring]
                exact cm_le hdpos h9 (by positivity) (by nlinarith [sq_nonneg lam])
              · positivity
          _ = _ := by simp
      have e1 : -lam * (9 * r / d) + n * (2 * lam ^ 2 / (d:ℝ) ^ 2) = -(81 / 8 * L) := by
        rw [hlam, hLr]; field_simp; ring
      have hL0 : 0 ≤ L := by linarith
      calc exp (-lam * (9 * r / d) + ∑ k : Fin n, (if k.val < p.2.val ∧ k < p.1 then
            3 * lam ^ 2 / (2 * ((d - k.val : ℕ) : ℝ) ^ 2) else 0))
          ≤ exp (-(((4:ℕ):ℝ) * L)) := by
            apply exp_le_exp.mpr; push_cast; linarith
        _ = 1 / (n:ℝ) ^ 4 := exp_neg_log_eq hn0 4
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc ∑ p : Fin n × Fin (n + 1), (tLaw n d).real {t : Fin n → Fin n → ℝ |
          9 * r / d ≤ ∑ k, fL d p.1 p.2.val k (t p.1 k)}
      ≤ ∑ _p : Fin n × Fin (n + 1), 1 / (n:ℝ) ^ 4 := Finset.sum_le_sum fun p _ => hp p
    _ = ((n * (n + 1) : ℕ) : ℝ) * (1 / (n:ℝ) ^ 4) := by simp [Finset.sum_const, Finset.card_univ]
    _ ≤ 1 / n := card_le (by omega) 3 4 (by norm_num) _ (by
        push_cast
        have h := (show (n:ℝ) + 1 ≤ (n:ℝ) ^ 2 by nlinarith)
        nlinarith [mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ n)])

lemma bound_D {n d : ℕ} (hn : 25 ≤ n) (hd : (n:ℝ) ^ 2 ≤ d) (hL1 : 1 ≤ Real.log n)
    (hsq : 290 * Real.log n ^ 2 ≤ Real.sqrt n) :
    (tLaw n d).real (Db n ((24 * Real.log n / d) ^ 2) (10 * n / (d:ℝ) ^ 2)) ≤ 1 / n := by
  obtain ⟨hnd, hd10, hdpos, h25⟩ := basic hn hd
  obtain ⟨-, -, -, -, h84⟩ := sqrt_facts hn hL1 hsq
  have hn0 : 0 < n := by omega
  have hnr : (25:ℝ) ≤ n := by exact_mod_cast hn
  set L := Real.log n with hL
  have hL0 : 0 < L := by linarith
  set x4 := (24 * L / d) ^ 2 with hx4
  set lam := (d:ℝ) ^ 2 / (576 * L ^ 2) with hlam
  have hx40 : 0 ≤ x4 := by positivity
  have hlam0 : 0 ≤ lam := by positivity
  have hlx : lam * x4 = 1 := by rw [hlam, hx4]; field_simp; ring
  have hp : ∀ i : Fin n, (tLaw n d).real {t : Fin n → Fin n → ℝ |
      10 * n / (d:ℝ) ^ 2 ≤ ∑ k, f4 x4 i k (t i k)} ≤ 1 / (n:ℝ) ^ 2 := by
    intro i
    have := tComp_prob hnd
    refine (chernoff_row hnd i (f4 x4 i) ?_ x4 ?_ lam hlam0 (10 * n / (d:ℝ) ^ 2)
      (fun k => if k < i then (lam + lam ^ 2 * x4) * (3 / ((d - k.val : ℕ) : ℝ) ^ 2) else 0)
      ?_).trans ?_
    · intro k
      by_cases hg : k < i
      · have e : f4 x4 i k = fun y => min (y ^ 4) x4 := funext fun y => if_pos hg
        rw [e]; exact (by fun_prop : Continuous _).measurable
      · have e : f4 x4 i k = fun _ => 0 := funext fun y => if_neg hg
        rw [e]; exact measurable_const
    · intro k y
      unfold f4
      split_ifs
      · exact min_le_right _ _
      · exact hx40
    · intro k
      by_cases hg : k < i
      · simp only [f4, if_pos hg]
        rw [tComp_lt hg]
        obtain ⟨-, -, h3, -⟩ := mfacts hd10 (by omega) k
        exact mgf_4 (by omega) x4 lam hx40 hlam0 hlx.le
      · simp only [f4, if_neg hg]; simp
    · have hsumB : ∑ k : Fin n, (if k < i then
          (lam + lam ^ 2 * x4) * (3 / ((d - k.val : ℕ) : ℝ) ^ 2) else 0) ≤
            n * (15 / 2 * lam / (d:ℝ) ^ 2) := by
        calc _ ≤ ∑ _k : Fin n, 15 / 2 * lam / (d:ℝ) ^ 2 := Finset.sum_le_sum fun k _ => by
              split_ifs
              · obtain ⟨-, h9, -, -⟩ := mfacts hd10 (by omega) k
                have e : lam + lam ^ 2 * x4 = 2 * lam := by
                  have : lam ^ 2 * x4 = lam * (lam * x4) := by ring
                  rw [this, hlx]; ring
                rw [e, show 2 * lam * (3 / ((d - k.val : ℕ) : ℝ) ^ 2) =
                  (6 * lam) / ((d - k.val : ℕ) : ℝ) ^ 2 by ring]
                exact cm_le hdpos h9 (by positivity) (by nlinarith)
              · positivity
          _ = _ := by simp
      have e1 : -lam * (10 * n / (d:ℝ) ^ 2) + n * (15 / 2 * lam / (d:ℝ) ^ 2) =
          -(5 * n / (1152 * L ^ 2)) := by
        rw [hlam]; field_simp; ring
      have h2 : -(5 * (n:ℝ) / (1152 * L ^ 2)) ≤ -(((2:ℕ):ℝ) * L) := by
        rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]
        push_cast
        nlinarith [pow_le_pow_right₀ hL1 (show 3 ≤ 4 by norm_num)]
      calc exp (-lam * (10 * n / (d:ℝ) ^ 2) + ∑ k : Fin n, (if k < i then
            (lam + lam ^ 2 * x4) * (3 / ((d - k.val : ℕ) : ℝ) ^ 2) else 0))
          ≤ exp (-(((2:ℕ):ℝ) * L)) := by
            apply exp_le_exp.mpr; linarith
        _ = 1 / (n:ℝ) ^ 2 := exp_neg_log_eq hn0 2
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc ∑ i : Fin n, (tLaw n d).real {t : Fin n → Fin n → ℝ |
          10 * n / (d:ℝ) ^ 2 ≤ ∑ k, f4 x4 i k (t i k)}
      ≤ ∑ _i : Fin n, 1 / (n:ℝ) ^ 2 := Finset.sum_le_sum fun i _ => hp i
    _ = ((n : ℕ) : ℝ) * (1 / (n:ℝ) ^ 2) := by simp [Finset.sum_const, Finset.card_univ]
    _ ≤ 1 / n := card_le (by omega) 1 2 (by norm_num) _ (by simp)

lemma bound_O {n d : ℕ} (hn : 25 ≤ n) (hd : (n:ℝ) ^ 2 ≤ d) (hL1 : 1 ≤ Real.log n)
    (hsq : 290 * Real.log n ^ 2 ≤ Real.sqrt n) :
    (tLaw n d).real (Ob n (10 * Real.sqrt (n * Real.log n) / d) (10 * n / (d:ℝ) ^ 2)
      ((10 * Real.sqrt (n * Real.log n) / d) / (10 * n / (d:ℝ) ^ 2))) ≤ 1 / n := by
  obtain ⟨hnd, hd10, hdpos, h25⟩ := basic hn hd
  obtain ⟨hr2, -, -, -, -⟩ := sqrt_facts hn hL1 hsq
  have hn0 : 0 < n := by omega
  have hnr : (25:ℝ) ≤ n := by exact_mod_cast hn
  have := tLaw_prob hnd
  set L := Real.log n with hL
  set r := Real.sqrt (n * L) with hr
  set lO := (10 * r / d) / (10 * n / (d:ℝ) ^ 2) with hlO
  have hLr : L = r ^ 2 / n := by rw [hr2]; field_simp
  have he0 : lO * (10 * r / d) - lO ^ 2 * (10 * n / (d:ℝ) ^ 2) / 2 = ((5:ℕ):ℝ) * L := by
    rw [hlO, hLr]; push_cast; field_simp; ring
  have hp : ∀ q : Fin n × Fin n × Fin (n + 1) × Bool, (tLaw n d).real {t : Fin n → Fin n → ℝ |
      q.1 ≠ q.2.1 ∧ lO * (10 * r / d) - lO ^ 2 * (10 * n / (d:ℝ) ^ 2) / 2 ≤
        (sg q.2.2.2 * lO) * Oval q.1 q.2.1 q.2.2.1.val t -
          (sg q.2.2.2 * lO) ^ 2 * Bval q.1 q.2.1 q.2.2.1.val t / 2} ≤ 1 / (n:ℝ) ^ 5 := by
    intro q
    by_cases hij : q.1 = q.2.1
    · have : {t : Fin n → Fin n → ℝ | q.1 ≠ q.2.1 ∧
          lO * (10 * r / d) - lO ^ 2 * (10 * n / (d:ℝ) ^ 2) / 2 ≤
            (sg q.2.2.2 * lO) * Oval q.1 q.2.1 q.2.2.1.val t -
              (sg q.2.2.2 * lO) ^ 2 * Bval q.1 q.2.1 q.2.2.1.val t / 2} = ∅ := by
        ext t; simp [hij]
      rw [this, measureReal_empty]; positivity
    · set lam := sg q.2.2.2 * lO
      have hsub : {t : Fin n → Fin n → ℝ | q.1 ≠ q.2.1 ∧
          lO * (10 * r / d) - lO ^ 2 * (10 * n / (d:ℝ) ^ 2) / 2 ≤
            lam * Oval q.1 q.2.1 q.2.2.1.val t - lam ^ 2 * Bval q.1 q.2.1 q.2.2.1.val t / 2} ⊆
          {t | lO * (10 * r / d) - lO ^ 2 * (10 * n / (d:ℝ) ^ 2) / 2 ≤
            lam * Oval q.1 q.2.1 q.2.2.1.val t - lam ^ 2 * Bval q.1 q.2.1 q.2.2.1.val t / 2} :=
        fun t ht => ht.2
      refine (measureReal_mono hsub).trans ?_
      have hint : Integrable (fun t => exp (1 * (lam * Oval q.1 q.2.1 q.2.2.1.val t -
          lam ^ 2 * Bval q.1 q.2.1 q.2.2.1.val t / 2))) (tLaw n d) := by
        simp only [one_mul]; exact flip_integrable hnd _ _ hij _ lam
      refine (measure_ge_le_exp_mul_mgf _ zero_le_one hint).trans ?_
      have hm : mgf (fun t => lam * Oval q.1 q.2.1 q.2.2.1.val t -
          lam ^ 2 * Bval q.1 q.2.1 q.2.2.1.val t / 2) (tLaw n d) 1 ≤ 1 := by
        unfold mgf; simp only [one_mul]; exact flip_bound hnd _ _ hij _ lam
      rw [he0]
      calc exp (-1 * (((5:ℕ):ℝ) * L)) * mgf _ (tLaw n d) 1
          ≤ exp (-1 * (((5:ℕ):ℝ) * L)) * 1 :=
            mul_le_mul_of_nonneg_left hm (exp_pos _).le
        _ = 1 / (n:ℝ) ^ 5 := by rw [mul_one, neg_one_mul]; exact exp_neg_log_eq hn0 5
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc ∑ q : Fin n × Fin n × Fin (n + 1) × Bool, (tLaw n d).real {t : Fin n → Fin n → ℝ |
          q.1 ≠ q.2.1 ∧ lO * (10 * r / d) - lO ^ 2 * (10 * n / (d:ℝ) ^ 2) / 2 ≤
            (sg q.2.2.2 * lO) * Oval q.1 q.2.1 q.2.2.1.val t -
              (sg q.2.2.2 * lO) ^ 2 * Bval q.1 q.2.1 q.2.2.1.val t / 2}
      ≤ ∑ _q : Fin n × Fin n × Fin (n + 1) × Bool, 1 / (n:ℝ) ^ 5 :=
        Finset.sum_le_sum fun q _ => hp q
    _ = ((n * (n * ((n + 1) * 2)) : ℕ) : ℝ) * (1 / (n:ℝ) ^ 5) := by
        simp [Finset.sum_const, Finset.card_univ]
    _ ≤ 1 / n := card_le (by omega) 4 5 (by norm_num) _ (by
        push_cast
        have h := (show 2 * ((n:ℝ) + 1) ≤ (n:ℝ) ^ 2 by nlinarith)
        nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (n:ℝ))])

lemma main_bound {n d : ℕ} (hn : 25 ≤ n) (hd : (n:ℝ) ^ 2 ≤ d) (hL1 : 1 ≤ Real.log n)
    (hsq : 290 * Real.log n ^ 2 ≤ Real.sqrt n) : (tLaw n d).real (eventFn n d)ᶜ ≤ 5 / n := by
  obtain ⟨hnd, hd10, hdpos, h25⟩ := basic hn hd
  obtain ⟨hr2, hrle, hrn, hsn, h84⟩ := sqrt_facts hn hL1 hsq
  have hnr : (25:ℝ) ≤ n := by exact_mod_cast hn
  have hL0 : 0 ≤ Real.log n := by linarith
  have hr0 : 0 ≤ Real.sqrt (n * Real.log n) := Real.sqrt_nonneg _
  have hsn0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have h290 : 290 * Real.log n ^ 2 ≤ Real.sqrt (n * Real.log n) := hsq.trans hrn
  have hx2 : 0 < 24 * Real.log n / d := by positivity
  have hx21 : 24 * Real.log n / d ≤ 1 := by
    rw [div_le_one hdpos]
    have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < n)
    linarith
  have hxlog : Real.sqrt (24 * Real.log n / d) ≤ 10 * Real.sqrt (Real.log d / d) := by
    have hld : Real.log n ≤ Real.log d := Real.log_le_log (by positivity) (by linarith)
    have e : (10:ℝ) * Real.sqrt (Real.log d / d) = Real.sqrt (100 * (Real.log d / d)) := by
      rw [Real.sqrt_mul (by norm_num), show (100:ℝ) = 10 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [e]
    apply Real.sqrt_le_sqrt
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith) hdpos.le
  have hd1 : 9 * Real.sqrt (n * Real.log n) / d + 2 * (n:ℝ) ^ 2 / (d:ℝ) ^ 2 ≤
      10 * Real.sqrt (n * Real.log n) / d := by
    have : 2 * (n:ℝ) ^ 2 / (d:ℝ) ^ 2 ≤ Real.sqrt (n * Real.log n) / d := by
      rw [div_le_div_iff₀ (by positivity) hdpos]
      have hr2' : 2 ≤ Real.sqrt (n * Real.log n) := by nlinarith
      have : 2 * (n:ℝ) ^ 2 ≤ Real.sqrt (n * Real.log n) * d := by nlinarith
      nlinarith
    have e : 10 * Real.sqrt (n * Real.log n) / d =
        9 * Real.sqrt (n * Real.log n) / d + Real.sqrt (n * Real.log n) / d := by ring
    linarith
  have hd2 : 9 * Real.sqrt (n * Real.log n) / d + (n * (24 * Real.log n / d)) ^ 2 / 2 ≤
      10 * Real.sqrt (n * Real.log n) / d := by
    have : (n * (24 * Real.log n / d)) ^ 2 / 2 ≤ Real.sqrt (n * Real.log n) / d := by
      rw [show (n * (24 * Real.log n / d)) ^ 2 / 2 = 288 * (n:ℝ) ^ 2 * Real.log n ^ 2 / (d:ℝ) ^ 2
        by field_simp; ring]
      rw [div_le_div_iff₀ (by positivity) hdpos]
      have h1 : 288 * (n:ℝ) ^ 2 * Real.log n ^ 2 ≤ Real.sqrt (n * Real.log n) * (n:ℝ) ^ 2 := by
        nlinarith [sq_nonneg (n:ℝ)]
      have h2 : Real.sqrt (n * Real.log n) * (n:ℝ) ^ 2 ≤ Real.sqrt (n * Real.log n) * d :=
        mul_le_mul_of_nonneg_left hd hr0
      nlinarith
    have e : 10 * Real.sqrt (n * Real.log n) / d =
        9 * Real.sqrt (n * Real.log n) / d + Real.sqrt (n * Real.log n) / d := by ring
    linarith
  have hinc := incl (by omega) hd10 (24 * Real.log n / d) (9 * Real.sqrt (n * Real.log n) / d)
    (10 * Real.sqrt (n * Real.log n) / d) (10 * n / (d:ℝ) ^ 2)
    ((10 * Real.sqrt (n * Real.log n) / d) / (10 * n / (d:ℝ) ^ 2)) hx2 hx21 hxlog rfl hd1 hd2
    (by have : 0 < Real.sqrt (n * Real.log n) := by nlinarith
        positivity)
  have := tLaw_prob hnd
  refine (measureReal_mono hinc).trans ?_
  have hA := bound_T hn hd hL1
  have hB := bound_U hn hd hL1 hsq
  have hC := bound_L hn hd hL1 hsq
  have hD := bound_D hn hd hL1 hsq
  have hE := bound_O hn hd hL1 hsq
  have u1 := measureReal_union_le (μ := tLaw n d) (Tb n (Real.sqrt (24 * Real.log n / d)) ∪
    Ub n d (24 * Real.log n / d) (9 * Real.sqrt (n * Real.log n) / d) ∪
    Lb n d (9 * Real.sqrt (n * Real.log n) / d) ∪
    Db n ((24 * Real.log n / d) ^ 2) (10 * n / (d:ℝ) ^ 2))
    (Ob n (10 * Real.sqrt (n * Real.log n) / d) (10 * n / (d:ℝ) ^ 2)
      ((10 * Real.sqrt (n * Real.log n) / d) / (10 * n / (d:ℝ) ^ 2)))
  have u2 := measureReal_union_le (μ := tLaw n d) (Tb n (Real.sqrt (24 * Real.log n / d)) ∪
    Ub n d (24 * Real.log n / d) (9 * Real.sqrt (n * Real.log n) / d) ∪
    Lb n d (9 * Real.sqrt (n * Real.log n) / d))
    (Db n ((24 * Real.log n / d) ^ 2) (10 * n / (d:ℝ) ^ 2))
  have u3 := measureReal_union_le (μ := tLaw n d) (Tb n (Real.sqrt (24 * Real.log n / d)) ∪
    Ub n d (24 * Real.log n / d) (9 * Real.sqrt (n * Real.log n) / d))
    (Lb n d (9 * Real.sqrt (n * Real.log n) / d))
  have u4 := measureReal_union_le (μ := tLaw n d) (Tb n (Real.sqrt (24 * Real.log n / d)))
    (Ub n d (24 * Real.log n / d) (9 * Real.sqrt (n * Real.log n) / d))
  have e : (5:ℝ) / n = 1 / n + 1 / n + 1 / n + 1 / n + 1 / n := by ring
  rw [e]
  linarith

end RGGThreshold.RBCM

open RGGThreshold RBCM in
theorem solution : ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ d : ℕ, (n : ℝ) ^ (12 / 5 : ℝ) ≤ d → (tLaw n d).real (eventFn n d)ᶜ ≤ η := by
  intro η hη
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ^ 4 ≤ (1 / 84100) * x := by
    have := (Real.isLittleO_pow_log_id_atTop (n := 4)).bound (by norm_num : (0:ℝ) < 1 / 84100)
    filter_upwards [this, Filter.eventually_ge_atTop (1:ℝ)] with x hx hx1
    simp only [id, Real.norm_eq_abs] at hx
    rwa [abs_of_nonneg (by positivity), abs_of_nonneg (by linarith)] at hx
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually h1)
  obtain ⟨N2, hN2⟩ := exists_nat_gt (5 / η)
  refine ⟨max (max N1 N2) 25, fun n hn d hd => ?_⟩
  have hn25 : 25 ≤ n := le_of_max_le_right hn
  have hnN1 : N1 ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
  have hnN2 : N2 ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
  have hnr : (25:ℝ) ≤ n := by exact_mod_cast hn25
  have hd2 : (n:ℝ) ^ 2 ≤ d := by
    refine le_trans ?_ hd
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hL1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  have hlog := hN1 n hnN1
  have hsq : 290 * Real.log n ^ 2 ≤ Real.sqrt n := by
    rw [Real.le_sqrt' (by positivity)]
    nlinarith
  refine (main_bound hn25 hd2 hL1 hsq).trans ?_
  have hN2r : (5 / η) < n := lt_of_lt_of_le hN2 (by exact_mod_cast hnN2)
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hη] at hN2r
  linarith
