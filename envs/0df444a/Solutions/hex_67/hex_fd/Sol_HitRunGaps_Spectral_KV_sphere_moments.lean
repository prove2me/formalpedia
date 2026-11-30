-- Prove2me | solution 1 for HitRunGaps.Spectral.KV.sphere_moments
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:13:36.809411+00:00
-- url     : https://prove2.me/submissions/a2981b79-03de-4d89-8271-3259dbbefdd7

import Definitions.hex_21.hex_ab.Def_HitRunGaps_Spectral_KV_Cert

open MeasureTheory Pointwise
noncomputable section

namespace KVAux_sphere_moments

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def ν (n : ℕ) : Measure (E n) := ((volume : Measure (E n)).toSphere).map Subtype.val

lemma ν_apply {n : ℕ} {B : Set (E n)} (hB : MeasurableSet B) :
    ν n B = (n : ENNReal) * volume (Set.Ioo (0:ℝ) 1 • (B ∩ Metric.sphere (0 : E n) 1)) := by
  rw [ν, Measure.map_apply measurable_subtype_coe hB,
    Measure.toSphere_apply' _ (measurable_subtype_coe hB), finrank_euclideanSpace_fin]
  congr 3
  ext x; simp [and_comm]

lemma ν_univ {n : ℕ} (hn : 1 ≤ n) : ν n Set.univ ≠ 0 ∧ ν n Set.univ ≠ ⊤ := by
  rw [ν, Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ,
    Measure.toSphere_apply_univ, finrank_euclideanSpace_fin]
  have h1 : volume (Metric.ball (0 : E n) 1) ≠ 0 := (Metric.measure_ball_pos _ _ one_pos).ne'
  have h2 : volume (Metric.ball (0 : E n) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have h3 : (n : ENNReal) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  exact ⟨mul_ne_zero h3 h1, ENNReal.mul_ne_top (by simp) h2⟩

lemma su_eq (n : ℕ) : SmithHitAndRun.RandomDir.sphereUniform n = (ν n Set.univ)⁻¹ • ν n := rfl

lemma isProb {n : ℕ} (hn : 1 ≤ n) : IsProbabilityMeasure (SmithHitAndRun.RandomDir.sphereUniform n) := by
  constructor
  rw [su_eq, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ν_univ hn).1 (ν_univ hn).2

lemma ae_norm {n : ℕ} : ∀ᵐ θ ∂SmithHitAndRun.RandomDir.sphereUniform n, ‖θ‖ = 1 := by
  rw [su_eq]
  refine Measure.ae_smul_measure ?_ _
  rw [ν, ae_map_iff measurable_subtype_coe.aemeasurable (measurableSet_eq_fun measurable_norm measurable_const)]
  exact Filter.Eventually.of_forall (fun x => by simp)

lemma ν_map {n : ℕ} (e : E n ≃ₗᵢ[ℝ] E n) : (ν n).map e = ν n := by
  ext A hA
  rw [Measure.map_apply e.continuous.measurable hA, ν_apply hA, ν_apply (e.continuous.measurable hA)]
  congr 1
  have hset : Set.Ioo (0:ℝ) 1 • (e ⁻¹' A ∩ Metric.sphere (0 : E n) 1) =
      e ⁻¹' (Set.Ioo (0:ℝ) 1 • (A ∩ Metric.sphere (0 : E n) 1)) := by
    ext x
    simp only [Set.mem_smul, Set.mem_preimage, Set.mem_inter_iff, mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨r, hr, y, ⟨hyA, hy⟩, rfl⟩
      exact ⟨r, hr, e y, ⟨hyA, by simpa using hy⟩, by simp⟩
    · rintro ⟨r, hr, y, ⟨hyA, hy⟩, hxy⟩
      refine ⟨r, hr, e.symm y, ⟨by simpa using hyA, by simpa using hy⟩, ?_⟩
      rw [← map_smul, hxy]; simp
  rw [hset]
  exact (e.measurePreserving).measure_preimage_emb e.toHomeomorph.measurableEmbedding _

def H {n : ℕ} (v : E n) : E n ≃ₗᵢ[ℝ] E n :=
  ((ℝ ∙ v).reflection).trans (LinearIsometryEquiv.neg ℝ)

lemma H_apply {n : ℕ} (v x : E n) (k : Fin n) :
    (H v x) k = x k - 2 * (inner ℝ v x / ‖v‖ ^ 2) * v k := by
  simp [H, Submodule.reflection_singleton_apply]
  ring

lemma inner_e {n : ℕ} (m : Fin n) (x : E n) :
    inner ℝ (EuclideanSpace.single m (1:ℝ)) x = x m := by
  simp [EuclideanSpace.inner_single_left]

lemma flip_apply {n : ℕ} (m : Fin n) (x : E n) (k : Fin n) :
    (H (EuclideanSpace.single m (1:ℝ)) x) k = if k = m then - x k else x k := by
  have h1 : ‖(EuclideanSpace.single m (1:ℝ) : E n)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_e]; simp
  rw [H_apply, h1, inner_e]
  by_cases hk : k = m
  · subst hk; simp; ring
  · simp [hk]

lemma swap_apply {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (x : E n) (k : Fin n) :
    (H (EuclideanSpace.single p (1:ℝ) - EuclideanSpace.single q (1:ℝ)) x) k =
      if k = p then x q else if k = q then x p else x k := by
  have hi : ∀ y : E n, inner ℝ (EuclideanSpace.single p (1:ℝ) - EuclideanSpace.single q (1:ℝ)) y
      = y p - y q := by
    intro y; rw [inner_sub_left, inner_e, inner_e]
  have h1 : ‖(EuclideanSpace.single p (1:ℝ) - EuclideanSpace.single q (1:ℝ) : E n)‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, hi]; simp [hpq, hpq.symm]; norm_num
  rw [H_apply, h1, hi]
  by_cases hk : k = p
  · subst hk; simp [hpq]; ring
  · by_cases hq : k = q
    · subst hq; simp [hk]; ring
    · simp [hk, hq]

lemma rot_apply {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (x : E n) :
    (H (EuclideanSpace.single p (1:ℝ) + (2:ℝ) • EuclideanSpace.single q (1:ℝ)) x) p =
      (3 * x p - 4 * x q) / 5 := by
  have hi : ∀ y : E n, inner ℝ (EuclideanSpace.single p (1:ℝ) + (2:ℝ) • EuclideanSpace.single q (1:ℝ)) y
      = y p + 2 * y q := by
    intro y; rw [inner_add_left, inner_smul_left, inner_e, inner_e]; simp
  have h1 : ‖(EuclideanSpace.single p (1:ℝ) + (2:ℝ) • EuclideanSpace.single q (1:ℝ) : E n)‖ ^ 2 = 5 := by
    rw [← real_inner_self_eq_norm_sq, hi]; simp [hpq, hpq.symm]; norm_num
  rw [H_apply, h1, hi]
  simp [hpq]; ring


abbrev μs (n : ℕ) : Measure (E n) := SmithHitAndRun.RandomDir.sphereUniform n

lemma su_map {n : ℕ} (e : E n ≃ₗᵢ[ℝ] E n) : (μs n).map e = μs n := by
  rw [μs, su_eq, Measure.map_smul, ν_map]

lemma integral_inv {n : ℕ} (e : E n ≃ₗᵢ[ℝ] E n) (f : E n → ℝ) :
    ∫ θ, f (e θ) ∂μs n = ∫ θ, f θ ∂μs n := by
  have h := integral_map_equiv (μ := μs n) e.toHomeomorph.toMeasurableEquiv f
  have h2 : Measure.map (⇑e.toHomeomorph.toMeasurableEquiv) (μs n) = μs n := su_map e
  rw [h2] at h
  rw [h]; rfl

lemma coord_le {n : ℕ} (θ : E n) (i : Fin n) : |θ i| ≤ ‖θ‖ := by
  have := PiLp.norm_apply_le θ i
  simpa using this

lemma integrable_of_bdd {n : ℕ} (hn : 1 ≤ n) (f : E n → ℝ) (hf : Continuous f) (C : ℝ)
    (hC : ∀ θ : E n, ‖θ‖ = 1 → |f θ| ≤ C) : Integrable f (μs n) := by
  have := isProb hn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_norm] with θ hθ
  simpa [Real.norm_eq_abs] using hC θ hθ

lemma integrable_mono4 {n : ℕ} (hn : 1 ≤ n) (i j k l : Fin n) :
    Integrable (fun θ : E n => θ i * θ j * θ k * θ l) (μs n) := by
  refine integrable_of_bdd hn _ (by fun_prop) 1 ?_
  intro θ hθ
  have hi := coord_le θ i; have hj := coord_le θ j; have hk := coord_le θ k; have hl := coord_le θ l
  rw [hθ] at hi hj hk hl
  rw [abs_mul, abs_mul, abs_mul]
  have h1 := mul_le_mul hi hj (abs_nonneg _) zero_le_one
  rw [one_mul] at h1
  have h2 := mul_le_mul h1 hk (abs_nonneg _) zero_le_one
  rw [one_mul] at h2
  have h3 := mul_le_mul h2 hl (abs_nonneg _) zero_le_one
  rw [one_mul] at h3
  exact h3

lemma integrable_mono2 {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) :
    Integrable (fun θ : E n => θ i * θ j) (μs n) := by
  refine integrable_of_bdd hn _ (by fun_prop) 1 ?_
  intro θ hθ
  have hi := coord_le θ i; have hj := coord_le θ j
  rw [hθ] at hi hj
  rw [abs_mul]
  have := mul_le_mul hi hj (abs_nonneg _) zero_le_one
  simpa using this

def m4 (n : ℕ) (i j k l : Fin n) : ℝ := ∫ θ, θ i * θ j * θ k * θ l ∂μs n
def m2 (n : ℕ) (i j : Fin n) : ℝ := ∫ θ, θ i * θ j ∂μs n

lemma m4_odd {n : ℕ} {i j k l : Fin n} (hj : j ≠ i) (hk : k ≠ i) (hl : l ≠ i) : m4 n i j k l = 0 := by
  have h := integral_inv (H (EuclideanSpace.single i (1:ℝ))) (fun θ => θ i * θ j * θ k * θ l)
  simp only [flip_apply, hj, hk, hl, if_true, if_false] at h
  have h2 : (fun θ : E n => -θ i * θ j * θ k * θ l) = fun θ => -(θ i * θ j * θ k * θ l) := by
    funext θ; ring
  rw [h2, integral_neg] at h
  unfold m4; linarith

lemma m2_odd {n : ℕ} {i j : Fin n} (hj : j ≠ i) : m2 n i j = 0 := by
  have h := integral_inv (H (EuclideanSpace.single i (1:ℝ))) (fun θ => θ i * θ j)
  simp only [flip_apply, hj, if_true, if_false] at h
  have h2 : (fun θ : E n => -θ i * θ j) = fun θ => -(θ i * θ j) := by
    funext θ; ring
  rw [h2, integral_neg] at h
  unfold m2; linarith

lemma m4_swap {n : ℕ} (p q : Fin n) : m4 n p p p p = m4 n q q q q := by
  by_cases hpq : p = q
  · rw [hpq]
  have h := integral_inv (H (EuclideanSpace.single p (1:ℝ) - EuclideanSpace.single q (1:ℝ)))
    (fun θ => θ p * θ p * θ p * θ p)
  simp only [swap_apply p q hpq, if_true] at h
  unfold m4; linarith

lemma m2_swap {n : ℕ} (p q : Fin n) : m2 n p p = m2 n q q := by
  by_cases hpq : p = q
  · rw [hpq]
  have h := integral_inv (H (EuclideanSpace.single p (1:ℝ) - EuclideanSpace.single q (1:ℝ)))
    (fun θ => θ p * θ p)
  simp only [swap_apply p q hpq, if_true] at h
  unfold m2; linarith

lemma m4_rot {n : ℕ} (hn : 1 ≤ n) {p q : Fin n} (hpq : p ≠ q) : m4 n p p q q = m4 n p p p p / 3 := by
  have h := integral_inv (H (EuclideanSpace.single p (1:ℝ) + (2:ℝ) • EuclideanSpace.single q (1:ℝ)))
    (fun θ => θ p * θ p * θ p * θ p)
  simp only [rot_apply p q hpq] at h
  have hf : (fun θ : E n => (3 * θ p - 4 * θ q) / 5 * ((3 * θ p - 4 * θ q) / 5) *
      ((3 * θ p - 4 * θ q) / 5) * ((3 * θ p - 4 * θ q) / 5)) = fun θ =>
      (81/625) * (θ p * θ p * θ p * θ p) - (432/625) * (θ p * θ p * θ p * θ q)
      + (864/625) * (θ p * θ p * θ q * θ q) - (768/625) * (θ p * θ q * θ q * θ q)
      + (256/625) * (θ q * θ q * θ q * θ q) := by
    funext θ; ring
  rw [hf] at h
  have I := fun a b c d => integrable_mono4 hn (n := n) a b c d
  rw [integral_add, integral_sub, integral_add, integral_sub, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul] at h
  · have e1 : m4 n p p p q = 0 := by
      have : m4 n p p p q = m4 n q p p p := by unfold m4; congr 1; funext θ; ring
      rw [this]; exact m4_odd hpq hpq hpq
    have e2 : m4 n p q q q = 0 := m4_odd (Ne.symm hpq) (Ne.symm hpq) (Ne.symm hpq)
    have e3 := m4_swap (n := n) p q
    unfold m4 at e1 e2 e3 ⊢
    linarith
  all_goals first
    | exact (I _ _ _ _).const_mul _
    | exact ((I _ _ _ _).const_mul _).sub ((I _ _ _ _).const_mul _)
    | exact (((I _ _ _ _).const_mul _).sub ((I _ _ _ _).const_mul _)).add ((I _ _ _ _).const_mul _)
    | exact ((((I _ _ _ _).const_mul _).sub ((I _ _ _ _).const_mul _)).add ((I _ _ _ _).const_mul _)).sub ((I _ _ _ _).const_mul _)


lemma sum_sq_ae {n : ℕ} : ∀ᵐ θ ∂μs n, ∑ k, θ k * θ k = 1 := by
  filter_upwards [ae_norm] with θ hθ
  have h := EuclideanSpace.norm_sq_eq θ
  rw [hθ] at h
  simp only [Real.norm_eq_abs, sq_abs, one_pow] at h
  rw [h]; congr 1; funext k; ring

lemma m2_diag {n : ℕ} (hn : 1 ≤ n) (i : Fin n) : m2 n i i = 1 / n := by
  have hprob := isProb hn
  have hsum : ∑ k, m2 n k k = 1 := by
    unfold m2
    rw [← integral_finsetSum _ (fun k _ => integrable_mono2 hn k k)]
    rw [integral_congr_ae (sum_sq_ae (n := n))]
    simp
  have hc : ∑ k, m2 n k k = n * m2 n i i := by
    rw [Finset.sum_congr rfl (fun k _ => m2_swap (n := n) k i)]
    simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp
  linarith

lemma m4_norm {n : ℕ} (hn : 1 ≤ n) (i : Fin n) : ∑ k, m4 n i i k k = m2 n i i := by
  unfold m4 m2
  rw [← integral_finsetSum _ (fun k _ => integrable_mono4 hn i i k k)]
  refine integral_congr_ae ?_
  filter_upwards [sum_sq_ae (n := n)] with θ hθ
  have : ∑ k, θ i * θ i * θ k * θ k = θ i * θ i * ∑ k, θ k * θ k := by
    rw [Finset.mul_sum]; congr 1; funext k; ring
  rw [this, hθ, mul_one]

lemma m4_diag {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    m4 n i i i i = 3 * (1 / ((n : ℝ) * (n + 2))) := by
  have h1 := m4_norm hn i
  rw [m2_diag hn i] at h1
  have h2 : ∀ k, m4 n i i k k = m4 n i i i i / 3 + if k = i then 2 * m4 n i i i i / 3 else 0 := by
    intro k
    by_cases hk : k = i
    · subst hk; simp; ring
    · simp [hk, m4_rot hn (Ne.symm hk)]
  rw [Finset.sum_congr rfl (fun k _ => h2 k), Finset.sum_add_distrib] at h1
  simp at h1
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  field_simp at h1
  linarith

lemma m4_pair {n : ℕ} (hn : 1 ≤ n) {i k : Fin n} (hik : i ≠ k) :
    m4 n i i k k = 1 / ((n : ℝ) * (n + 2)) := by
  rw [m4_rot hn hik, m4_diag hn]; ring

lemma m4_formula {n : ℕ} (hn : 1 ≤ n) (i j k l : Fin n) :
    m4 n i j k l = 1 / ((n : ℝ) * (n + 2)) *
      ((if i = j then 1 else 0) * (if k = l then 1 else 0) +
       (if i = k then 1 else 0) * (if j = l then 1 else 0) +
       (if i = l then 1 else 0) * (if j = k then 1 else 0)) := by
  have s1 : ∀ a b c d : Fin n, m4 n a b c d = m4 n b a c d := by
    intro a b c d; unfold m4; congr 1; funext θ; ring
  have s2 : ∀ a b c d : Fin n, m4 n a b c d = m4 n c b a d := by
    intro a b c d; unfold m4; congr 1; funext θ; ring
  have s3 : ∀ a b c d : Fin n, m4 n a b c d = m4 n d b c a := by
    intro a b c d; unfold m4; congr 1; funext θ; ring
  have s4 : ∀ a b c d : Fin n, m4 n a b c d = m4 n a c b d := by
    intro a b c d; unfold m4; congr 1; funext θ; ring
  by_cases hij : i = j
  · subst hij
    by_cases hik : i = k
    · subst hik
      by_cases hil : i = l
      · subst hil; rw [m4_diag hn]; simp; ring
      · rw [s3, m4_odd hil hil hil]; simp [hil]
    · by_cases hkl : k = l
      · subst hkl; rw [m4_pair hn hik]; simp [hik]
      · rw [s2, m4_odd hik hik (Ne.symm hkl)]; simp [hik, hkl]
  · by_cases hik : i = k
    · subst hik
      by_cases hjl : j = l
      · subst hjl; rw [s4, m4_pair hn hij]; simp [hij]
      · rw [s1, m4_odd hij hij (Ne.symm hjl)]; simp [hij, hjl, Ne.symm hij]
    · by_cases hil : i = l
      · subst hil
        by_cases hjk : j = k
        · subst hjk; rw [s1, s4, m4_pair hn (Ne.symm hij)]; simp [hij, Ne.symm hij]
        · rw [s1, m4_odd hij (Ne.symm hjk) hij]; simp [hij, hik, hjk]
      · rw [m4_odd (Ne.symm hij) (Ne.symm hik) (Ne.symm hil)]; simp [hij, hik, hil]


lemma expand_sq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : E n) :
    (∑ i, ∑ j, M i j * θ i * θ j) ^ 2 =
      ∑ i, ∑ k, ∑ j, ∑ l, M i j * M k l * (θ i * θ j * θ k * θ l) := by
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => ?_))
  ring

lemma integral_sum4 {n : ℕ} (hn : 1 ≤ n) (c : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∫ θ, (∑ i, ∑ k, ∑ j, ∑ l, c i k j l * (θ i * θ j * θ k * θ l)) ∂μs n =
      ∑ i, ∑ k, ∑ j, ∑ l, c i k j l * m4 n i j k l := by
  have I : ∀ i k j l : Fin n, Integrable (fun θ : E n => c i k j l * (θ i * θ j * θ k * θ l)) (μs n) :=
    fun i k j l => (integrable_mono4 hn i j k l).const_mul _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ =>
    integrable_finsetSum _ (fun j _ => integrable_finsetSum _ (fun l _ => I i k j l))))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finsetSum _ (fun k _ =>
    integrable_finsetSum _ (fun j _ => integrable_finsetSum _ (fun l _ => I i k j l)))]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun l _ => I i k j l))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [integral_finsetSum _ (fun l _ => I i k j l)]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [integral_const_mul]; rfl

lemma integral_quad {n : ℕ} (hn : 1 ≤ n) (M : Fin n → Fin n → ℝ) :
    ∫ θ, (∑ i, ∑ j, M i j * θ i * θ j) ^ 2 ∂μs n =
      ∑ i, ∑ k, ∑ j, ∑ l, M i j * M k l * m4 n i j k l := by
  have h : (fun θ : E n => (∑ i, ∑ j, M i j * θ i * θ j) ^ 2) =
      fun θ => ∑ i, ∑ k, ∑ j, ∑ l, M i j * M k l * (θ i * θ j * θ k * θ l) := by
    funext θ
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => ?_))
    ring
  rw [h]
  exact integral_sum4 hn (fun i k j l => M i j * M k l)

lemma T1 {n : ℕ} (M : Fin n → Fin n → ℝ) :
    ∑ i, ∑ k, ∑ j, ∑ l, M i j * M k l *
      ((if i = j then (1:ℝ) else 0) * (if k = l then 1 else 0)) = (∑ i, M i i) ^ 2 := by
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [sq, Finset.sum_mul_sum]

lemma T2 {n : ℕ} (M : Fin n → Fin n → ℝ) :
    ∑ i, ∑ k, ∑ j, ∑ l, M i j * M k l *
      ((if i = k then (1:ℝ) else 0) * (if j = l then 1 else 0)) = ∑ i, ∑ j, (M i j) ^ 2 := by
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_comm]
  simp [sq]

lemma T3 {n : ℕ} (M : Fin n → Fin n → ℝ) :
    ∑ i, ∑ k, ∑ j, ∑ l, M i j * M k l *
      ((if i = l then (1:ℝ) else 0) * (if j = k then 1 else 0)) = ∑ i, ∑ j, M i j * M j i := by
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp

lemma sum_T {n : ℕ} (M : Fin n → Fin n → ℝ) :
    ∑ i, ∑ k, ∑ j, ∑ l, M i j * M k l *
      ((if i = j then (1:ℝ) else 0) * (if k = l then 1 else 0) +
       (if i = k then 1 else 0) * (if j = l then 1 else 0) +
       (if i = l then 1 else 0) * (if j = k then 1 else 0)) =
    (∑ i, M i i) ^ 2 + ∑ i, ∑ j, (M i j) ^ 2 + ∑ i, ∑ j, M i j * M j i := by
  rw [← T1, ← T2, ← T3]
  simp only [mul_add, Finset.sum_add_distrib]

lemma quad_eq {n : ℕ} (hn : 1 ≤ n) (M : Fin n → Fin n → ℝ) :
    ∫ θ, (∑ i, ∑ j, M i j * θ i * θ j) ^ 2 ∂μs n =
      1 / ((n : ℝ) * (n + 2)) * ((∑ i, M i i) ^ 2 + ∑ i, ∑ j, (M i j) ^ 2 + ∑ i, ∑ j, M i j * M j i) := by
  rw [integral_quad hn, ← sum_T, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [m4_formula hn]; ring

lemma cross_le {n : ℕ} (M : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, M i j * M j i ≤ ∑ i, ∑ j, (M i j) ^ 2 := by
  have h0 : 0 ≤ ∑ i, ∑ j, (M i j - M j i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have h1 : ∑ i, ∑ j, (M i j - M j i) ^ 2 =
      ∑ i, ∑ j, (M i j) ^ 2 - 2 * ∑ i, ∑ j, M i j * M j i + ∑ i, ∑ j, (M j i) ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; congr 1
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_)); ring
  have h2 : ∑ i, ∑ j, (M j i) ^ 2 = ∑ i, ∑ j, (M i j) ^ 2 := Finset.sum_comm
  linarith

end KVAux_sphere_moments

open HitRunGaps.Spectral HitRunGaps.Spectral.KV

theorem solution {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (SmithHitAndRun.RandomDir.sphereUniform n) ∧
    (∀ᵐ θ ∂SmithHitAndRun.RandomDir.sphereUniform n, ‖θ‖ = 1) ∧
    (∀ i j : Fin n, ∫ θ, θ i * θ j ∂SmithHitAndRun.RandomDir.sphereUniform n =
      if i = j then 1 / (n : ℝ) else 0) ∧
    (∀ M : Matrix (Fin n) (Fin n) ℝ,
      ∫ θ, (∑ i, ∑ j, M i j * θ i * θ j) ^ 2 ∂SmithHitAndRun.RandomDir.sphereUniform n ≤
        ((∑ i, M i i) ^ 2 + 2 * ∑ i, ∑ j, (M i j) ^ 2) / ((n : ℝ) * ((n : ℝ) + 2))) := by
  refine ⟨KVAux_sphere_moments.isProb hn, KVAux_sphere_moments.ae_norm, ?_, ?_⟩
  · intro i j
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl]; exact KVAux_sphere_moments.m2_diag hn i
    · rw [if_neg hij]; exact KVAux_sphere_moments.m2_odd (Ne.symm hij)
  · intro M
    have h := KVAux_sphere_moments.quad_eq hn (fun i j => M i j)
    have hc := KVAux_sphere_moments.cross_le M
    have hpos : 0 ≤ 1 / ((n : ℝ) * (n + 2)) := by positivity
    calc ∫ θ, (∑ i, ∑ j, M i j * θ i * θ j) ^ 2 ∂SmithHitAndRun.RandomDir.sphereUniform n
        = 1 / ((n : ℝ) * (n + 2)) * ((∑ i, M i i) ^ 2 + ∑ i, ∑ j, (M i j) ^ 2 +
            ∑ i, ∑ j, M i j * M j i) := h
      _ ≤ 1 / ((n : ℝ) * (n + 2)) * ((∑ i, M i i) ^ 2 + 2 * ∑ i, ∑ j, (M i j) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hpos
      _ = ((∑ i, M i i) ^ 2 + 2 * ∑ i, ∑ j, (M i j) ^ 2) / ((n : ℝ) * ((n : ℝ) + 2)) := by ring
