-- Prove2me | solution 1 for AMPLowDeg.RankOne.core_L2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:10:17.682269+00:00
-- url     : https://prove2.me/submissions/5c56b344-eb54-4d96-a3f4-85891d296ce2

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib
import Theorems.hex_20.hex_7c.Thm_AMPLowDeg_RankOne_post_regular
import Theorems.hex_03.hex_cd.Thm_AMPLowDeg_RankOne_bayes_chan
import Theorems.hex_9d.hex_10.Thm_AMPLowDeg_RankOne_fcum_hasDerivAt
import Theorems.hex_a3.hex_9d.Thm_AMPLowDeg_RankOne_core_expansion

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLD_F63
open AMPLowDeg.RankOne

theorem card_finpartition_le {α : Type*} [DecidableEq α] (I : Finset α) :
    Fintype.card (Finpartition I) ≤ I.card ^ I.card := by
  let rep : Finpartition I → I → I := fun Q o =>
    ⟨@Classical.epsilon α ⟨o.1⟩ (· ∈ Q.part o.1),
      Q.part_subset _ (@Classical.epsilon_spec α (· ∈ Q.part o.1) ⟨o.1, Q.mem_part o.2⟩)⟩
  have hrep : ∀ Q (o : I), (rep Q o : α) ∈ Q.part o.1 := fun Q o =>
    @Classical.epsilon_spec α (· ∈ Q.part o.1) ⟨o.1, Q.mem_part o.2⟩
  have key : ∀ Q (a b : I), (rep Q b : α) = rep Q a → Q.part b.1 = Q.part a.1 := by
    intro Q a b h
    have h1 := hrep Q b
    have h2 := hrep Q a
    rw [h] at h1
    have e1 : Q.part (rep Q a : α) = Q.part b.1 := Q.part_eq_of_mem (Q.part_mem.2 b.2) h1
    have e2 : Q.part (rep Q a : α) = Q.part a.1 := Q.part_eq_of_mem (Q.part_mem.2 a.2) h2
    rw [← e1, e2]
  have hinj : Function.Injective rep := by
    intro Q Q' h
    have hpart : ∀ a : I, Q.part a.1 = Q'.part a.1 := by
      intro a
      ext b
      constructor
      · intro hb
        have hbI : b ∈ I := Q.part_subset _ hb
        have e : Q.part b = Q.part a.1 := Q.part_eq_of_mem (Q.part_mem.2 a.2) hb
        have hr : rep Q ⟨b, hbI⟩ = rep Q a := by
          apply Subtype.ext
          change @Classical.epsilon α ⟨b⟩ (· ∈ Q.part b) = @Classical.epsilon α ⟨a.1⟩ (· ∈ Q.part a.1)
          rw [e]
        rw [h] at hr
        have := key Q' a ⟨b, hbI⟩ (congrArg Subtype.val hr)
        rw [← this]; exact Q'.mem_part hbI
      · intro hb
        have hbI : b ∈ I := Q'.part_subset _ hb
        have e : Q'.part b = Q'.part a.1 := Q'.part_eq_of_mem (Q'.part_mem.2 a.2) hb
        have hr : rep Q' ⟨b, hbI⟩ = rep Q' a := by
          apply Subtype.ext
          change @Classical.epsilon α ⟨b⟩ (· ∈ Q'.part b) = @Classical.epsilon α ⟨a.1⟩ (· ∈ Q'.part a.1)
          rw [e]
        rw [← h] at hr
        have := key Q a ⟨b, hbI⟩ (congrArg Subtype.val hr)
        rw [← this]; exact Q.mem_part hbI
    apply Finpartition.ext
    ext A
    constructor
    · intro hA
      obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts hA
      have hxI : x ∈ I := Q.le hA hx
      rw [← Q.part_eq_of_mem hA hx, hpart ⟨x, hxI⟩]
      exact Q'.part_mem.2 hxI
    · intro hA
      obtain ⟨x, hx⟩ := Q'.nonempty_of_mem_parts hA
      have hxI : x ∈ I := Q'.le hA hx
      rw [← Q'.part_eq_of_mem hA hx, ← hpart ⟨x, hxI⟩]
      exact Q.part_mem.2 hxI
  have := Fintype.card_le_of_injective rep hinj
  simpa [Fintype.card_fun, Fintype.card_coe] using this

theorem fcum_singleton {ι : Type*} [DecidableEq ι] (m : Finset ι → ℝ) (a : ι) :
    fcum m {a} = m {a} := by
  have hP : ∀ P : Finpartition ({a} : Finset ι), P.parts = {{a}} := by
    intro P
    ext A
    constructor
    · intro hA
      have hne := P.nonempty_of_mem_parts hA
      have hsub : A ⊆ {a} := P.le hA
      rcases Finset.subset_singleton_iff.1 hsub with h | h
      · exact absurd h hne.ne_empty
      · simp [h]
    · intro hA
      rw [Finset.mem_singleton] at hA
      subst hA
      have h1 : P.part a ∈ P.parts := P.part_mem.2 (Finset.mem_singleton_self a)
      have h2 : P.part a ⊆ {a} := P.part_subset a
      rcases Finset.subset_singleton_iff.1 h2 with h | h
      · exact absurd h (P.part_nonempty.2 (Finset.mem_singleton_self a)).ne_empty
      · rwa [h] at h1
  have hcard : Fintype.card (Finpartition ({a} : Finset ι)) = 1 :=
    Fintype.card_eq_one_iff.2 ⟨Classical.arbitrary _, fun y =>
      Finpartition.ext (by rw [hP, hP])⟩
  unfold fcum
  rw [Finset.sum_congr rfl (fun P _ => by rw [hP P]), Finset.sum_const, Finset.card_univ, hcard]
  simp [cumCoeff]

theorem iter_eta (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (j : ℕ) :
    iteratedDeriv j (eta π s) =
      fun x => fcum (fun A : Finset ℕ => muPost π s A.card x) (Finset.range (j + 1)) := by
  have hreg := post_regular π s hs
  induction j with
  | zero =>
    funext x
    rw [iteratedDeriv_zero, Finset.range_one, fcum_singleton, hreg.2.2.2.2.1]
    simp
  | succ j ih =>
    funext x
    rw [iteratedDeriv_succ, ih]
    apply HasDerivAt.deriv
    have hd : ∀ A ⊆ Finset.range (j + 1), HasDerivAt (fun t => muPost π s A.card t)
        (muPost π s (insert (j + 1) A).card x - muPost π s ({j + 1} : Finset ℕ).card x *
          muPost π s A.card x) x := by
      intro A hA
      have hnot : j + 1 ∉ A := fun h => by simpa using hA h
      rw [Finset.card_insert_of_notMem hnot, Finset.card_singleton]
      exact hreg.2.2.1 A.card x
    have := fcum_hasDerivAt (fun t (A : Finset ℕ) => muPost π s A.card t) x (j + 1)
      (Finset.range (j + 1)) Finset.notMem_range_self Finset.nonempty_range_add_one hd
    rw [Finset.range_add_one (n := j + 1)]
    exact this

theorem cheb (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hint : ∀ j : ℕ, Integrable (fun x => |x| ^ j) ν) (a b : ℕ) :
    (∫ x, |x| ^ a ∂ν) * (∫ x, |x| ^ b ∂ν) ≤ ∫ x, |x| ^ (a + b) ∂ν := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  set c := ∫ x, |x| ^ a ∂ν with hc
  have hc0 : 0 ≤ c := integral_nonneg (fun x => by positivity)
  set u := c ^ ((a : ℝ)⁻¹) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hc0 _
  have hua : u ^ a = c := Real.rpow_inv_natCast_pow hc0 ha.ne'
  have hpt : ∀ x : ℝ, 0 ≤ (|x| ^ a - u ^ a) * (|x| ^ b - u ^ b) := by
    intro x
    rcases le_total |x| u with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (by linarith [pow_le_pow_left₀ (abs_nonneg x) h a])
        (by linarith [pow_le_pow_left₀ (abs_nonneg x) h b])
    · exact mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hu0 h a))
        (sub_nonneg.2 (pow_le_pow_left₀ hu0 h b))
  have hI := integral_nonneg (f := fun x : ℝ => (|x| ^ a - u ^ a) * (|x| ^ b - u ^ b)) (μ := ν) hpt
  have e : ∀ x : ℝ, (|x| ^ a - u ^ a) * (|x| ^ b - u ^ b) =
      |x| ^ (a + b) - u ^ b * |x| ^ a - u ^ a * |x| ^ b + u ^ a * u ^ b := by
    intro x; ring
  simp_rw [e] at hI
  have h0 : Integrable (fun x : ℝ => |x| ^ (a + b) - u ^ b * |x| ^ a) ν :=
    (hint _).sub ((hint a).const_mul _)
  have h1 : Integrable (fun x : ℝ => |x| ^ (a + b) - u ^ b * |x| ^ a - u ^ a * |x| ^ b) ν :=
    h0.sub ((hint b).const_mul _)
  rw [integral_add h1 (integrable_const _), integral_sub h0 ((hint b).const_mul _),
    integral_sub (hint _) ((hint a).const_mul _),
    integral_const_mul, integral_const_mul, integral_const] at hI
  simp only [probReal_univ, one_smul, smul_eq_mul, one_mul] at hI
  rw [hua, ← hc] at hI
  nlinarith

theorem prod_moment_le {β : Type*} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hint : ∀ j : ℕ, Integrable (fun x => |x| ^ j) ν) (q : Finset β) (sz : β → ℕ) :
    ∏ A ∈ q, ∫ x, |x| ^ (sz A) ∂ν ≤ ∫ x, |x| ^ (∑ A ∈ q, sz A) ∂ν := by
  induction q using Finset.induction_on with
  | empty => simp
  | insert A q hA ih =>
    rw [Finset.prod_insert hA, Finset.sum_insert hA]
    calc (∫ x, |x| ^ (sz A) ∂ν) * ∏ B ∈ q, ∫ x, |x| ^ (sz B) ∂ν
        ≤ (∫ x, |x| ^ (sz A) ∂ν) * ∫ x, |x| ^ (∑ B ∈ q, sz B) ∂ν :=
          mul_le_mul_of_nonneg_left ih (integral_nonneg (fun x => by positivity))
      _ ≤ _ := cheb ν hint _ _

theorem fcum_bound (m : Finset ℕ → ℝ) (k : ℕ) (hk : 1 ≤ k) (B : ℝ)
    (hB : ∀ P : Finpartition (Finset.range k), ∏ A ∈ P.parts, |m A| ≤ B) :
    |fcum m (Finset.range k)| ≤ (k : ℝ) ^ (2 * k) * B := by
  have hB0 : 0 ≤ B := le_trans (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
    (hB (Classical.arbitrary _))
  have hcoef : ∀ P : Finpartition (Finset.range k), |cumCoeff P.parts.card| ≤ (k : ℝ) ^ k := by
    intro P
    have hj : P.parts.card ≤ k := by simpa using P.card_parts_le_card
    unfold cumCoeff
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
    have h1 : (P.parts.card - 1).factorial ≤ k ^ k :=
      le_trans (Nat.factorial_le_pow _) (le_trans (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    exact_mod_cast h1
  unfold fcum
  calc |∑ P : Finpartition (Finset.range k), cumCoeff P.parts.card * ∏ A ∈ P.parts, m A|
      ≤ ∑ P : Finpartition (Finset.range k), |cumCoeff P.parts.card * ∏ A ∈ P.parts, m A| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _P : Finpartition (Finset.range k), (k : ℝ) ^ k * B := by
        apply Finset.sum_le_sum
        intro P _
        rw [abs_mul, Finset.abs_prod]
        exact mul_le_mul (hcoef P) (hB P) (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
          (by positivity)
    _ = (Fintype.card (Finpartition (Finset.range k)) : ℝ) * ((k : ℝ) ^ k * B) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (k : ℝ) ^ k * ((k : ℝ) ^ k * B) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have := card_finpartition_le (Finset.range k)
        rw [Finset.card_range] at this
        exact_mod_cast this
    _ = (k : ℝ) ^ (2 * k) * B := by ring

theorem chan_fact (π : Measure ℝ) [IsProbabilityMeasure π] (n : ℕ) (G : Fin n → ℝ × ℝ → ℝ) :
    ∫ w, ∏ i, G i (w.1 i, w.2 i) ∂(chanLaw π n) =
      ∏ i, ∫ p, G i p ∂(π.prod (gaussianReal 0 1)) := by
  have hmp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ => π)
    (fun _ => gaussianReal 0 1)
  unfold chanLaw
  rw [← hmp.integral_comp']
  exact integral_fintype_prod_eq_prod (fun i (p : ℝ × ℝ) => G i p)
    (μ := fun _ => π.prod (gaussianReal 0 1))

theorem chan_fact_int (π : Measure ℝ) [IsProbabilityMeasure π] (n : ℕ) (G : Fin n → ℝ × ℝ → ℝ)
    (hG : ∀ i, Integrable (G i) (π.prod (gaussianReal 0 1))) :
    Integrable (fun w : (Fin n → ℝ) × (Fin n → ℝ) => ∏ i, G i (w.1 i, w.2 i)) (chanLaw π n) := by
  have hmp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ => π)
    (fun _ => gaussianReal 0 1)
  unfold chanLaw
  rw [← hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  exact Integrable.fintype_prod (μ := fun _ => π.prod (gaussianReal 0 1)) hG

theorem gauss_mom (j : ℕ) : Integrable (fun x : ℝ => |x| ^ j) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) (j : ENNReal) (by simp)).integrable_norm_pow'
  simpa [Real.norm_eq_abs] using h

theorem integ_poly_lin (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hm : ∀ j : ℕ, Integrable (fun x : ℝ => |x| ^ j) μ) (c : ℝ) (L : ℕ) :
    Integrable (fun x : ℝ => (1 + c * |x|) ^ L) μ := by
  have e : (fun x : ℝ => (1 + c * |x|) ^ L) =
      fun x => ∑ j ∈ Finset.range (L + 1), (c ^ j * (L.choose j : ℝ)) * |x| ^ j := by
    funext x
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [one_pow, mul_pow]; ring
  rw [e]
  exact integrable_finsetSum _ (fun j _ => (hm j).const_mul _)

theorem integ_H (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π)
    (s : ℝ) (hs : 0 < s) (f : ℝ → ℝ) (hf : Continuous f) (C : ℝ) (L : ℕ)
    (hb : ∀ x, |f x| ≤ C * (1 + |x|) ^ L) :
    Integrable (fun p : ℝ × ℝ => f (s * p.1 + Real.sqrt s * p.2)) (π.prod (gaussianReal 0 1)) := by
  have hC : 0 ≤ C := by
    have h0 := hb 0
    have : 0 < (1 + |(0:ℝ)|) ^ L := by positivity
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg this
    linarith [abs_nonneg (f 0)]
  have hg : Integrable (fun p : ℝ × ℝ => C * ((1 + s * |p.1|) ^ L * (1 + Real.sqrt s * |p.2|) ^ L))
      (π.prod (gaussianReal 0 1)) :=
    ((integ_poly_lin π hmom s L).mul_prod (integ_poly_lin _ gauss_mom (Real.sqrt s) L)).const_mul C
  refine hg.mono' ((hf.comp (by fun_prop)).aestronglyMeasurable) (ae_of_all _ (fun p => ?_))
  rw [Real.norm_eq_abs]
  refine le_trans (hb _) (mul_le_mul_of_nonneg_left ?_ hC)
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hsq := Real.sqrt_nonneg s
  have h1 : |s * p.1 + Real.sqrt s * p.2| ≤ s * |p.1| + Real.sqrt s * |p.2| := by
    calc _ ≤ |s * p.1| + |Real.sqrt s * p.2| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_pos hs, abs_of_nonneg hsq]
  nlinarith [mul_nonneg (mul_nonneg hs.le (abs_nonneg p.1)) (mul_nonneg hsq (abs_nonneg p.2))]

theorem bayes1 (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π)
    (s : ℝ) (hs : 0 < s) (k : ℕ) :
    ∫ p, muPost π s k (s * p.1 + Real.sqrt s * p.2) ∂(π.prod (gaussianReal 0 1)) =
      ∫ x, x ^ k ∂π := by
  have hreg := post_regular π s hs
  have hb := bayes_chan π hmom 1 s hs (fun θ => θ 0 ^ k) (fun _ => 1)
    (by fun_prop) measurable_const
    ⟨1, k, fun θ => by
      rw [abs_pow, one_mul]
      exact pow_le_pow_left₀ (abs_nonneg _) (by
        have := norm_le_pi_norm θ 0
        rw [Real.norm_eq_abs] at this
        linarith) k⟩
    ⟨1, 0, fun h => by simp⟩
  have hin : ∀ w : (Fin 1 → ℝ) × (Fin 1 → ℝ),
      ∫ θ, θ 0 ^ k ∂(Measure.pi fun i => post π s (Hfield s w i)) =
        muPost π s k (Hfield s w 0) := by
    intro w
    have := hreg.2.2.2.2.2 1 (fun _ => k) (Hfield s w)
    simpa using this
  simp only [mul_one, hin] at hb
  have hL := chan_fact π 1 (fun _ p => p.1 ^ k)
  have hR := chan_fact π 1 (fun _ p => muPost π s k (s * p.1 + Real.sqrt s * p.2))
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton] at hL hR
  rw [← hR]
  unfold Hfield at hb
  have hf := integral_fun_fst (μ := π) (ν := gaussianReal 0 1) (fun x : ℝ => x ^ k)
  simp only [probReal_univ, one_smul] at hf
  rw [← hb, hL, hf]

theorem mom_le_MD (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π)
    (D d : ℕ) (hd : d ≤ 2 * D + 1) : ∫ x, x ^ (2 * d) ∂π ≤ MD π D ^ (2 * d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · simp
  have hmem : ∀ q : ℕ, q ≠ 0 → MemLp (fun x : ℝ => x) (q : ENNReal) π := by
    intro q hq
    refine (integrable_norm_rpow_iff (f := fun x : ℝ => x) (p := (q : ENNReal))
      aestronglyMeasurable_id (by exact_mod_cast hq) (ENNReal.natCast_ne_top q)).1 ?_
    simpa [Real.norm_eq_abs, Real.rpow_natCast] using hmom q
  have hpP : ((2 * d : ℕ) : ENNReal) ≤ ((4 * D + 2 : ℕ) : ENNReal) := by
    exact_mod_cast (by omega : 2 * d ≤ 4 * D + 2)
  have hle := eLpNorm_le_eLpNorm_of_exponent_le hpP (μ := π) (f := fun x : ℝ => x)
    aestronglyMeasurable_id
  have heq := (hmem (2 * d) (by omega)).eLpNorm_eq_integral_rpow_norm
    (by exact_mod_cast (show 2 * d ≠ 0 by omega)) (ENNReal.natCast_ne_top _)
  have hint : ∫ x, ‖x‖ ^ ((2 * d : ℕ) : ENNReal).toReal ∂π = ∫ x, x ^ (2 * d) ∂π := by
    congr 1; funext x
    rw [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs,
      Even.pow_abs ⟨d, by ring⟩]
  set I := ∫ x, x ^ (2 * d) ∂π with hI
  have hI0 : 0 ≤ I := integral_nonneg (fun x => by rw [pow_mul]; positivity)
  have htr : (eLpNorm (fun x : ℝ => x) ((2 * d : ℕ) : ENNReal) π).toReal =
      I ^ (((2 * d : ℕ) : ℝ)⁻¹) := by
    rw [heq, hint, ENNReal.toReal_ofReal (Real.rpow_nonneg hI0 _), ENNReal.toReal_natCast]
  have hfin : eLpNorm (fun x : ℝ => x) ((4 * D + 2 : ℕ) : ENNReal) π ≠ ⊤ :=
    (hmem _ (by omega)).eLpNorm_ne_top
  have h2 : (eLpNorm (fun x : ℝ => x) ((2 * d : ℕ) : ENNReal) π).toReal ≤ MD π D :=
    le_trans (ENNReal.toReal_mono hfin hle) (le_max_right _ _)
  rw [htr] at h2
  calc I = (I ^ (((2 * d : ℕ) : ℝ)⁻¹)) ^ (2 * d) :=
        (Real.rpow_inv_natCast_pow hI0 (by omega)).symm
    _ ≤ MD π D ^ (2 * d) := pow_le_pow_left₀ (Real.rpow_nonneg hI0 _) h2 _

noncomputable def fq (π : Measure ℝ) (s : ℝ) {T : Type*} (q : Finset (Finset T)) (x : ℝ) : ℝ :=
  ∏ A ∈ q, iteratedDeriv (A.card - 1) (eta π s) x

noncomputable def cc (k : ℕ) : ℝ := (k : ℝ) ^ (2 * k)

noncomputable def bq (M : ℝ) (d : ℕ) {T : Type*} (q : Finset (Finset T)) : ℝ :=
  if d = 2 ∧ q.card = 1 then 1 else (∏ A ∈ q, cc A.card) * M ^ d

theorem cc_nonneg (k : ℕ) : 0 ≤ cc k := by unfold cc; positivity

theorem post_int (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (x : ℝ) (j : ℕ) :
    Integrable (fun θ : ℝ => |θ| ^ j) (post π s x) := by
  have := ((post_regular π s hs).2.1 j x).abs
  simpa [abs_pow] using this

theorem block_bound (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (k : ℕ)
    (hk : 1 ≤ k) (x : ℝ) :
    |iteratedDeriv (k - 1) (eta π s) x| ≤ cc k * ∫ θ, |θ| ^ k ∂(post π s x) := by
  have hreg := post_regular π s hs
  haveI := hreg.1 x
  rw [iter_eta π s hs (k - 1)]
  simp only
  rw [Nat.sub_add_cancel hk]
  apply fcum_bound _ k hk
  intro P
  calc ∏ A ∈ P.parts, |muPost π s A.card x|
      ≤ ∏ A ∈ P.parts, ∫ θ, |θ| ^ A.card ∂(post π s x) := by
        apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
        intro A _
        unfold muPost
        refine le_of_le_of_eq abs_integral_le_integral_abs ?_
        congr 1; funext θ; exact abs_pow θ _
    _ ≤ ∫ θ, |θ| ^ (∑ A ∈ P.parts, A.card) ∂(post π s x) :=
        prod_moment_le _ (post_int π s hs x) P.parts Finset.card
    _ = ∫ θ, |θ| ^ k ∂(post π s x) := by rw [P.sum_card_parts, Finset.card_range]

theorem fq_sq_le (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) {T : Type*}
    (q : Finset (Finset T)) (hq : ∀ A ∈ q, A.Nonempty) (x : ℝ) :
    fq π s q x ^ 2 ≤ (∏ A ∈ q, cc A.card) ^ 2 * muPost π s (2 * ∑ A ∈ q, A.card) x := by
  have hreg := post_regular π s hs
  haveI := hreg.1 x
  have hint := post_int π s hs x
  set d := ∑ A ∈ q, A.card with hd
  have h1 : |fq π s q x| ≤ (∏ A ∈ q, cc A.card) * ∫ θ, |θ| ^ d ∂(post π s x) := by
    unfold fq
    rw [Finset.abs_prod]
    calc ∏ A ∈ q, |iteratedDeriv (A.card - 1) (eta π s) x|
        ≤ ∏ A ∈ q, (cc A.card * ∫ θ, |θ| ^ A.card ∂(post π s x)) :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _)
            (fun A hA => block_bound π s hs A.card (Finset.card_pos.2 (hq A hA)) x)
      _ = (∏ A ∈ q, cc A.card) * ∏ A ∈ q, ∫ θ, |θ| ^ A.card ∂(post π s x) :=
          Finset.prod_mul_distrib
      _ ≤ (∏ A ∈ q, cc A.card) * ∫ θ, |θ| ^ d ∂(post π s x) :=
          mul_le_mul_of_nonneg_left (prod_moment_le _ hint q Finset.card)
            (Finset.prod_nonneg (fun _ _ => cc_nonneg _))
  have h2 : (∫ θ, |θ| ^ d ∂(post π s x)) ^ 2 ≤ muPost π s (2 * d) x := by
    have := cheb (post π s x) hint d d
    rw [sq]
    refine this.trans_eq ?_
    unfold muPost
    congr 1; funext θ
    rw [← two_mul, Even.pow_abs ⟨d, by ring⟩]
  calc fq π s q x ^ 2 = |fq π s q x| ^ 2 := (sq_abs _).symm
    _ ≤ ((∏ A ∈ q, cc A.card) * ∫ θ, |θ| ^ d ∂(post π s x)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = (∏ A ∈ q, cc A.card) ^ 2 * (∫ θ, |θ| ^ d ∂(post π s x)) ^ 2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

theorem vertex_bound (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π)
    (s : ℝ) (hs : 0 < s)
    (hstab : ∫ p, (deriv (eta π s) (s * p.1 + Real.sqrt s * p.2)) ^ 2
      ∂(π.prod (gaussianReal 0 1)) ≤ 1)
    (D d : ℕ) {T : Type*} (q : Finset (Finset T)) (hq : ∀ A ∈ q, A.Nonempty)
    (hsum : ∑ A ∈ q, A.card = d) (hd : d ≤ 2 * D + 1) :
    Integrable (fun p : ℝ × ℝ => fq π s q (s * p.1 + Real.sqrt s * p.2) ^ 2)
        (π.prod (gaussianReal 0 1)) ∧
      ∫ p, fq π s q (s * p.1 + Real.sqrt s * p.2) ^ 2 ∂(π.prod (gaussianReal 0 1)) ≤
        bq (MD π D) d q ^ 2 := by
  have hreg := post_regular π s hs
  have hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (eta π s) := by
    rw [hreg.2.2.2.2.1]; exact (hreg.2.2.2.1 1).1
  have hfqc : Continuous (fq π s q) := by
    unfold fq
    exact continuous_finsetProd _ (fun A _ => hη.continuous_iteratedDeriv _ (WithTop.coe_le_coe.2 (le_top : ((A.card - 1 : ℕ) : ℕ∞) ≤ ⊤)))
  obtain ⟨C, L, hCL⟩ := (hreg.2.2.2.1 (2 * d)).2 0
  have hmu_int : Integrable (fun p : ℝ × ℝ => muPost π s (2 * d) (s * p.1 + Real.sqrt s * p.2))
      (π.prod (gaussianReal 0 1)) :=
    integ_H π hmom s hs _ ((hreg.2.2.2.1 (2 * d)).1.continuous) C L
      (fun x => by simpa using hCL x)
  have hpt : ∀ p : ℝ × ℝ, fq π s q (s * p.1 + Real.sqrt s * p.2) ^ 2 ≤
      (∏ A ∈ q, cc A.card) ^ 2 * muPost π s (2 * d) (s * p.1 + Real.sqrt s * p.2) := by
    intro p; rw [← hsum]; exact fq_sq_le π s hs q hq _
  have hInt : Integrable (fun p : ℝ × ℝ => fq π s q (s * p.1 + Real.sqrt s * p.2) ^ 2)
      (π.prod (gaussianReal 0 1)) :=
    (hmu_int.const_mul ((∏ A ∈ q, cc A.card) ^ 2)).mono'
      ((hfqc.comp (by fun_prop)).pow 2).aestronglyMeasurable
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt p)
  refine ⟨hInt, ?_⟩
  unfold bq
  split_ifs with hc
  · obtain ⟨A, rfl⟩ := Finset.card_eq_one.1 hc.2
    have hA : A.card = 2 := by simpa [hc.1] using hsum
    simp only [fq, Finset.prod_singleton, hA]
    simp only [show 2 - 1 = 1 from rfl, iteratedDeriv_one, one_pow]
    exact hstab
  · calc ∫ p, fq π s q (s * p.1 + Real.sqrt s * p.2) ^ 2 ∂(π.prod (gaussianReal 0 1))
        ≤ ∫ p, (∏ A ∈ q, cc A.card) ^ 2 * muPost π s (2 * d) (s * p.1 + Real.sqrt s * p.2)
            ∂(π.prod (gaussianReal 0 1)) :=
          integral_mono hInt (hmu_int.const_mul _) hpt
      _ = (∏ A ∈ q, cc A.card) ^ 2 * ∫ x, x ^ (2 * d) ∂π := by
          rw [integral_const_mul, bayes1 π hmom s hs]
      _ ≤ (∏ A ∈ q, cc A.card) ^ 2 * MD π D ^ (2 * d) :=
          mul_le_mul_of_nonneg_left (mom_le_MD π hmom D d hd) (sq_nonneg _)
      _ = ((∏ A ∈ q, cc A.card) * MD π D ^ d) ^ 2 := by ring

theorem part_card_le {n : ℕ} {γ : Edge n → ℕ} (P : Finpartition (Finset.univ : Finset (Tag γ)))
    (hc : IsPartConnected P) : P.parts.card ≤ absIdx γ + 1 := by
  let V' := {A // A ∈ P.parts}
  let blk : Tag γ → V' := fun o => ⟨P.part o, P.part_mem.2 (Finset.mem_univ o)⟩
  let tg : (Σ e : Edge n, Fin (γ e)) → Bool → Tag γ := fun c b => some ⟨c.1, c.2, b⟩
  let G : SimpleGraph V' :=
    SimpleGraph.fromRel (fun A B => ∃ c, blk (tg c false) = A ∧ blk (tg c true) = B)
  have hblk_mem : ∀ A : V', ∀ o ∈ A.1, blk o = A := fun A o ho =>
    Subtype.ext (P.part_eq_of_mem A.2 ho)
  have key : ∀ (c : Σ e : Edge n, Fin (γ e)) (x : Tag γ), tagCopy x = some c →
      x = tg c false ∨ x = tg c true := by
    intro c x h
    rcases x with _ | ⟨e, k, b⟩
    · simp [tagCopy] at h
    · simp only [tagCopy, Option.some.injEq] at h
      subst h
      cases b
      · left; rfl
      · right; rfl
  have hadj : ∀ c b1 b2, G.Reachable (blk (tg c b1)) (blk (tg c b2)) := by
    intro c b1 b2
    by_cases heq : blk (tg c b1) = blk (tg c b2)
    · rw [heq]
    apply SimpleGraph.Adj.reachable
    rw [SimpleGraph.fromRel_adj]
    refine ⟨heq, ?_⟩
    cases b1 <;> cases b2
    · exact absurd rfl heq
    · exact Or.inl ⟨c, rfl, rfl⟩
    · exact Or.inr ⟨c, rfl, rfl⟩
    · exact absurd rfl heq
  have hreach : ∀ o, G.Reachable (blk none) (blk o) := by
    intro o
    induction hc o with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hbc ih =>
      refine ih.trans ?_
      rcases hbc with ⟨A, hA, ha, hb⟩ | ⟨c, hca, hcb⟩
      · rw [hblk_mem ⟨A, hA⟩ _ ha, hblk_mem ⟨A, hA⟩ _ hb]
      · rcases key c _ hca with h1 | h1 <;> rcases key c _ hcb with h2 | h2 <;>
          (subst h1; subst h2; exact hadj _ _ _)
  haveI : Nonempty V' := ⟨blk none⟩
  have hconn : G.Connected := by
    rw [SimpleGraph.connected_iff]
    refine ⟨fun A B => ?_, inferInstance⟩
    obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts A.2
    obtain ⟨b, hb⟩ := P.nonempty_of_mem_parts B.2
    rw [← hblk_mem A a ha, ← hblk_mem B b hb]
    exact (hreach a).symm.trans (hreach b)
  have h1 := hconn.card_vert_le_card_edgeSet_add_one
  let f : {c : Σ e : Edge n, Fin (γ e) // blk (tg c false) ≠ blk (tg c true)} → G.edgeSet :=
    fun c => ⟨s(blk (tg c.1 false), blk (tg c.1 true)), by
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj]
      exact ⟨c.2, Or.inl ⟨c.1, rfl, rfl⟩⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h A B =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj] at he
      obtain ⟨hne, ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩⟩ := he
      · refine ⟨⟨c, by rw [h1, h2]; exact hne⟩, ?_⟩
        apply Subtype.ext
        simp only [f, h1, h2]
      · refine ⟨⟨c, by rw [h1, h2]; exact Ne.symm hne⟩, ?_⟩
        apply Subtype.ext
        simp only [f, h1, h2]
        exact Sym2.eq_swap
  have h2 := Nat.card_le_card_of_surjective f hf
  have h3 : Nat.card {c : Σ e : Edge n, Fin (γ e) // blk (tg c false) ≠ blk (tg c true)} ≤
      absIdx γ := by
    refine le_trans (Finite.card_subtype_le _) ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp [absIdx]
  have h4 : Nat.card V' = P.parts.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  omega

theorem tag_card {n : ℕ} (r : Fin n) (γ : Edge n → ℕ) (i : Fin n) :
    (tagSet r γ i).card = (if r = i then 1 else 0) + deg γ i := by
  unfold tagSet deg
  rw [Finset.card_filter, Fintype.sum_option]
  congr 1
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_const_nat (m := incid e i) (fun x _ => ?_)).trans ?_
  · simp only [Fintype.sum_bool, tagVertex, incid]
    by_cases h1 : e.1.1 = i <;> by_cases h2 : e.1.2 = i <;> simp [h1, h2]
  · simp

theorem sum_tag_card {n : ℕ} (r : Fin n) (γ : Edge n → ℕ) :
    ∑ i, (tagSet r γ i).card = 2 * absIdx γ + 1 := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Tag γ)))
    (t := Finset.univ) (f := tagVertex r) (fun _ _ => Finset.mem_univ _)
  unfold tagSet
  rw [← h, Finset.card_univ]
  simp [Fintype.card_option, Fintype.card_sigma, Fintype.card_prod, absIdx, Finset.mul_sum]
  ring

theorem tag_empty {n : ℕ} (r : Fin n) (γ : Edge n → ℕ) (hr : r ∈ vertexSet γ) (i : Fin n)
    (hi : i ∉ vertexSet γ) : (tagSet r γ i).card = 0 := by
  rw [tag_card]
  have hri : r ≠ i := fun h => hi (h ▸ hr)
  have hdeg : deg γ i = 0 := by
    unfold deg
    apply Finset.sum_eq_zero
    intro e _
    rcases Nat.eq_zero_or_pos (γ e) with h | h
    · simp [h]
    · have : ¬ (e.1.1 = i ∨ e.1.2 = i) := fun h' => hi (by
        unfold vertexSet; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨e, h, h'⟩)
      push Not at this
      simp [incid, this.1, this.2]
  simp [hri, hdeg]

theorem tag_two {n : ℕ} (r : Fin n) (γ : Edge n → ℕ) (hγ : IsRootedCore r γ) (i : Fin n)
    (hi : i ∈ vertexSet γ) : 2 ≤ (tagSet r γ i).card := by
  rw [tag_card]
  by_cases hri : r = i
  · subst hri
    have := hγ.2.1
    unfold vertexSet at this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    obtain ⟨e, he, hre⟩ := this
    have h1 : 1 ≤ γ e * incid e r := by
      have : 1 ≤ incid e r := by
        unfold incid; rcases hre with h | h <;> simp [h]
      exact le_trans this (Nat.le_mul_of_pos_left _ he)
    have h2 : γ e * incid e r ≤ deg γ r := by
      unfold deg
      exact Finset.single_le_sum (f := fun e => γ e * incid e r) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ e)
    simp only [if_true]
    omega
  · have := hγ.2.2 i hi (Ne.symm hri)
    simp [hri]; omega

/-- The blocks of `P` lying inside `ℐᵢ`. -/
noncomputable def phi {n : ℕ} (r : Fin n) {γ : Edge n → ℕ}
    (P : Finpartition (Finset.univ : Finset (Tag γ))) (i : Fin n) : Finset (Finset (Tag γ)) :=
  P.parts.filter (fun A => A ⊆ tagSet r γ i)

theorem phi_exists {n : ℕ} (r : Fin n) {γ : Edge n → ℕ}
    (P : Finpartition (Finset.univ : Finset (Tag γ))) (hP : IsVertexHomog r P) (i : Fin n) :
    ∃ Q : Finpartition (tagSet r γ i), Q.parts = phi r P i := by
  have hsup : (phi r P i).sup id = tagSet r γ i := by
    apply le_antisymm
    · exact Finset.sup_le (fun A hA => (Finset.mem_filter.1 hA).2)
    · intro o ho
      rw [Finset.mem_sup]
      refine ⟨P.part o, ?_, P.mem_part (Finset.mem_univ o)⟩
      refine Finset.mem_filter.2 ⟨P.part_mem.2 (Finset.mem_univ o), ?_⟩
      intro o' ho'
      have h1 := hP _ (P.part_mem.2 (Finset.mem_univ o)) o' ho' o (P.mem_part (Finset.mem_univ o))
      unfold tagSet at ho ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
      rw [h1, ho]
  exact ⟨P.ofSubset (Finset.filter_subset _ _) hsup, rfl⟩

theorem parts_eq_biUnion {n : ℕ} (r : Fin n) {γ : Edge n → ℕ}
    (P : Finpartition (Finset.univ : Finset (Tag γ))) (hP : IsVertexHomog r P) :
    P.parts = Finset.univ.biUnion (phi r P) := by
  ext A
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, phi, Finset.mem_filter]
  constructor
  · intro hA
    obtain ⟨o, ho⟩ := P.nonempty_of_mem_parts hA
    refine ⟨tagVertex r o, hA, fun o' ho' => ?_⟩
    unfold tagSet
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hP A hA o' ho' o ho
  · rintro ⟨_, hA, _⟩; exact hA

theorem sum_phi_card {n : ℕ} (r : Fin n) {γ : Edge n → ℕ}
    (P : Finpartition (Finset.univ : Finset (Tag γ))) (hP : IsVertexHomog r P) :
    ∑ i, (phi r P i).card = P.parts.card := by
  conv_rhs => rw [parts_eq_biUnion r P hP]
  rw [Finset.card_biUnion]
  intro i _ j _ hij
  show Disjoint (phi r P i) (phi r P j)
  rw [Finset.disjoint_left]
  intro A hAi hAj
  obtain ⟨o, ho⟩ := P.nonempty_of_mem_parts (Finset.mem_filter.1 hAi).1
  have h1 := (Finset.mem_filter.1 hAi).2 ho
  have h2 := (Finset.mem_filter.1 hAj).2 ho
  unfold tagSet at h1 h2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact hij (h1.symm.trans h2)

theorem bq_nonneg (M : ℝ) (hM : 1 ≤ M) (d : ℕ) {T : Type*} (q : Finset (Finset T)) :
    0 ≤ bq M d q := by
  unfold bq
  split_ifs
  · exact zero_le_one
  · exact mul_nonneg (Finset.prod_nonneg (fun _ _ => cc_nonneg _)) (by positivity)

theorem bq_pos (M : ℝ) (hM : 1 ≤ M) (d : ℕ) {T : Type*} (q : Finset (Finset T)) :
    0 < bq M d q := by
  unfold bq
  split_ifs
  · exact zero_lt_one
  · refine mul_pos (Finset.prod_pos (fun A _ => ?_)) (by positivity)
    unfold cc
    rcases Nat.eq_zero_or_pos A.card with h | h
    · simp [h]
    · positivity

theorem vsum {T : Type*} [DecidableEq T] [DecidableEq (Finset (Finset T))] (I : Finset T) (M : ℝ) (hM : 1 ≤ M) (D : ℕ)
    (hd : I.card ≤ 2 * D + 1) :
    ∑ q ∈ (Finset.univ : Finset (Finpartition I)).image (fun Q => Q.parts),
        ((4 * M ^ 2 * ((D : ℝ) + 1))⁻¹) ^ (q.card - 1) * bq M I.card q ≤
      if I.card = 2 then 1 + 1 / ((D : ℝ) + 1) else ((2 * (D : ℝ) + 1) ^ 3 * M) ^ I.card := by
  set t : ℝ := 4 * M ^ 2 * ((D : ℝ) + 1) with ht
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hD1 : (1 : ℝ) ≤ (D : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) D; linarith
  have ht1 : 1 ≤ t := by
    rw [ht]; nlinarith
  have ht0 : 0 < t := by linarith
  have hti0 : 0 ≤ t⁻¹ := inv_nonneg.2 ht0.le
  have hti1 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
  set 𝒬 := (Finset.univ : Finset (Finpartition I)).image (fun Q => Q.parts) with hQdef
  set d := I.card with hddef
  have hmemQ : ∀ q ∈ 𝒬, ∃ Q : Finpartition I, Q.parts = q := by
    intro q hq
    simpa [𝒬] using hq
  have hcardQ : (𝒬.card : ℝ) ≤ (d : ℝ) ^ d := by
    have h1 : 𝒬.card ≤ d ^ d := le_trans Finset.card_image_le
      (by rw [Finset.card_univ]; exact card_finpartition_le I)
    exact_mod_cast h1
  have hω0 : ∀ q : Finset (Finset T), 0 ≤ t⁻¹ ^ (q.card - 1) * bq M d q :=
    fun q => mul_nonneg (pow_nonneg hti0 _) (bq_nonneg M hM d q)
  have hgen : ∀ q ∈ 𝒬, (∏ A ∈ q, cc A.card) ≤ (d : ℝ) ^ (2 * d) := by
    intro q hq
    obtain ⟨Q, rfl⟩ := hmemQ q hq
    calc ∏ A ∈ Q.parts, cc A.card ≤ ∏ A ∈ Q.parts, (d : ℝ) ^ (2 * A.card) := by
          apply Finset.prod_le_prod (fun _ _ => cc_nonneg _)
          intro A hA
          unfold cc
          apply pow_le_pow_left₀ (Nat.cast_nonneg _)
          exact_mod_cast Finset.card_le_card (Q.le hA)
      _ = (d : ℝ) ^ (∑ A ∈ Q.parts, 2 * A.card) := Finset.prod_pow_eq_pow_sum _ _ _
      _ = (d : ℝ) ^ (2 * d) := by rw [← Finset.mul_sum, Q.sum_card_parts]
  split_ifs with h2
  · rw [← Finset.sum_filter_add_sum_filter_not 𝒬 (fun q => q.card = 1)]
    have hA : ∑ q ∈ 𝒬.filter (fun q => q.card = 1), t⁻¹ ^ (q.card - 1) * bq M d q ≤ 1 := by
      have heach : ∀ q ∈ 𝒬.filter (fun q => q.card = 1), t⁻¹ ^ (q.card - 1) * bq M d q = 1 := by
        intro q hq
        have hc := (Finset.mem_filter.1 hq).2
        simp [bq, hc, h2]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsub : 𝒬.filter (fun q => q.card = 1) ⊆ {{I}} := by
        intro q hq
        obtain ⟨hq1, hc⟩ := Finset.mem_filter.1 hq
        obtain ⟨Q, rfl⟩ := hmemQ q hq1
        obtain ⟨A, hA⟩ := Finset.card_eq_one.1 hc
        have hs := Q.sup_parts
        rw [hA, Finset.sup_singleton, id] at hs
        rw [Finset.mem_singleton, hA, hs]
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      exact_mod_cast this
    have hB : ∑ q ∈ 𝒬.filter (fun q => ¬ q.card = 1), t⁻¹ ^ (q.card - 1) * bq M d q ≤
        1 / ((D : ℝ) + 1) := by
      have heach : ∀ q ∈ 𝒬.filter (fun q => ¬ q.card = 1),
          t⁻¹ ^ (q.card - 1) * bq M d q ≤ t⁻¹ * M ^ 2 := by
        intro q hq
        obtain ⟨hq1, hc⟩ := Finset.mem_filter.1 hq
        obtain ⟨Q, rfl⟩ := hmemQ q hq1
        have hIne : I ≠ ∅ := by
          intro h; rw [h] at hddef; simp at hddef; omega
        have hpos : Q.parts.card ≠ 0 := by
          intro h0
          exact hIne (Q.parts_eq_empty_iff.1 (Finset.card_eq_zero.1 h0))
        have hge : 2 ≤ Q.parts.card := by omega
        have hprod : ∏ A ∈ Q.parts, cc A.card = 1 := by
          apply Finset.prod_eq_one
          intro A hA
          have hsum := Q.sum_card_parts
          rw [← hddef] at hsum
          rw [← Finset.add_sum_erase _ _ hA] at hsum
          have h3 := Finset.card_nsmul_le_sum (Q.parts.erase A) Finset.card 1
            (fun B hB => Finset.card_pos.2 (Q.nonempty_of_mem_parts (Finset.mem_of_mem_erase hB)))
          rw [Finset.card_erase_of_mem hA, smul_eq_mul, mul_one] at h3
          have h3' : Q.parts.card - 1 ≤ ∑ B ∈ Q.parts.erase A, B.card := h3
          have h4 := Finset.card_pos.2 (Q.nonempty_of_mem_parts hA)
          have h5 : A.card = 1 := by omega
          simp [cc, h5]
        have hbq : bq M d Q.parts = M ^ 2 := by
          simp [bq, hc, hprod, h2]
        rw [hbq]
        exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hti0 hti1 (by omega)) (by positivity)
      calc ∑ q ∈ 𝒬.filter (fun q => ¬ q.card = 1), t⁻¹ ^ (q.card - 1) * bq M d q
          ≤ ∑ _q ∈ 𝒬.filter (fun q => ¬ q.card = 1), t⁻¹ * M ^ 2 := Finset.sum_le_sum heach
        _ = ((𝒬.filter (fun q => ¬ q.card = 1)).card : ℝ) * (t⁻¹ * M ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 4 * (t⁻¹ * M ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have := Finset.card_le_card (Finset.filter_subset (fun q => ¬ q.card = 1) 𝒬)
          have h' : ((𝒬.filter (fun q => ¬ q.card = 1)).card : ℝ) ≤ 𝒬.card := by exact_mod_cast this
          rw [h2] at hcardQ
          have h4 : (𝒬.card : ℝ) ≤ 4 := by norm_num at hcardQ; exact_mod_cast hcardQ
          linarith
        _ = 1 / ((D : ℝ) + 1) := by
          rw [ht]; field_simp
    linarith
  · calc ∑ q ∈ 𝒬, t⁻¹ ^ (q.card - 1) * bq M d q
        ≤ ∑ _q ∈ 𝒬, (d : ℝ) ^ (2 * d) * M ^ d := by
          apply Finset.sum_le_sum
          intro q hq
          have hb : bq M d q = (∏ A ∈ q, cc A.card) * M ^ d := by simp [bq, h2]
          rw [hb]
          calc t⁻¹ ^ (q.card - 1) * ((∏ A ∈ q, cc A.card) * M ^ d)
              ≤ 1 * ((∏ A ∈ q, cc A.card) * M ^ d) :=
                mul_le_mul_of_nonneg_right (pow_le_one₀ hti0 hti1)
                  (mul_nonneg (Finset.prod_nonneg (fun _ _ => cc_nonneg _)) (by positivity))
            _ ≤ (d : ℝ) ^ (2 * d) * M ^ d := by
                rw [one_mul]
                exact mul_le_mul_of_nonneg_right (hgen q hq) (by positivity)
      _ = (𝒬.card : ℝ) * ((d : ℝ) ^ (2 * d) * M ^ d) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) ^ d * ((d : ℝ) ^ (2 * d) * M ^ d) :=
          mul_le_mul_of_nonneg_right hcardQ (by positivity)
      _ = ((d : ℝ) ^ 3 * M) ^ d := by ring
      _ ≤ ((2 * (D : ℝ) + 1) ^ 3 * M) ^ d := by
          apply pow_le_pow_left₀ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply pow_le_pow_left₀ (Nat.cast_nonneg _)
          exact_mod_cast hd

theorem sum_ite_mem_card {n : ℕ} (V : Finset (Fin n)) :
    ∑ i, (if i ∈ V then 1 else 0 : ℕ) = V.card := by
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem deg_facts {n : ℕ} (r : Fin n) (γ : Edge n → ℕ) (D g : ℕ)
    (hγ : IsRootedCore r γ) (hD : absIdx γ ≤ D) (hg : excess γ = g) :
    (vertexSet γ).card + g = absIdx γ + 1 ∧ 1 ≤ g ∧ (vertexSet γ).card ≤ D + 1 := by
  have hVg : (vertexSet γ).card + g = absIdx γ + 1 := by unfold excess at hg; omega
  have hsumd := sum_tag_card r γ
  have h1 : ∑ i, 2 * (if i ∈ vertexSet γ then 1 else 0 : ℕ) ≤ ∑ i, (tagSet r γ i).card := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i ∈ vertexSet γ
    · rw [if_pos hi]; have := tag_two r γ hγ i hi; omega
    · rw [if_neg hi]; omega
  rw [← Finset.mul_sum, sum_ite_mem_card] at h1
  refine ⟨hVg, by omega, by omega⟩

theorem phi_card_sum_le {n : ℕ} (r : Fin n) (γ : Edge n → ℕ) (D g : ℕ)
    (hγ : IsRootedCore r γ) (hD : absIdx γ ≤ D) (hg : excess γ = g)
    (P : Finpartition (Finset.univ : Finset (Tag γ))) (hhom : IsVertexHomog r P)
    (hcon : IsPartConnected P) : ∑ i, ((phi r P i).card - 1) ≤ g := by
  obtain ⟨hVg, -, -⟩ := deg_facts r γ D g hγ hD hg
  have hc := part_card_le P hcon
  have hs := sum_phi_card r P hhom
  have hper : ∀ i, ((phi r P i).card - 1) + (if i ∈ vertexSet γ then 1 else 0) =
      (phi r P i).card := by
    intro i
    obtain ⟨Q, hQ⟩ := phi_exists r P hhom i
    by_cases hi : i ∈ vertexSet γ
    · have hne : (phi r P i).card ≠ 0 := by
        rw [← hQ]; intro h0
        have h3 := Q.parts_eq_empty_iff.1 (Finset.card_eq_zero.1 h0)
        have h2 := tag_two r γ hγ i hi
        rw [h3] at h2
        simp at h2
      rw [if_pos hi]; omega
    · have h0 : (phi r P i).card = 0 := by
        rw [← hQ, Finset.card_eq_zero]
        exact Q.parts_eq_empty_iff.2 (Finset.card_eq_zero.1 (tag_empty r γ hγ.2.1 i hi))
      rw [if_neg hi, h0]
  have hh := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hper i)
  rw [Finset.sum_add_distrib, sum_ite_mem_card, hs] at hh
  omega

theorem stepA_lemma {n : ℕ} (r : Fin n) (γ : Edge n → ℕ) (M : ℝ) (hM : 1 ≤ M) (g : ℕ)
    (t : ℝ) (ht1 : 1 ≤ t) (P : Finpartition (Finset.univ : Finset (Tag γ)))
    (hsumle : ∑ i, ((phi r P i).card - 1) ≤ g) :
    ∏ i, bq M (tagSet r γ i).card (phi r P i) ≤
      t ^ g * ∏ i, ((t⁻¹) ^ ((phi r P i).card - 1) * bq M (tagSet r γ i).card (phi r P i)) := by
  have ht0 : 0 < t := by linarith
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hk : 1 ≤ t ^ g * (t⁻¹) ^ (∑ i, ((phi r P i).card - 1)) := by
    rw [inv_pow, le_mul_inv_iff₀ (pow_pos ht0 _), one_mul]
    exact pow_le_pow_right₀ ht1 hsumle
  have hb0 : 0 ≤ ∏ i, bq M (tagSet r γ i).card (phi r P i) :=
    Finset.prod_nonneg (fun i _ => bq_nonneg M hM _ _)
  calc ∏ i, bq M (tagSet r γ i).card (phi r P i)
      = 1 * ∏ i, bq M (tagSet r γ i).card (phi r P i) := (one_mul _).symm
    _ ≤ (t ^ g * (t⁻¹) ^ (∑ i, ((phi r P i).card - 1))) *
          ∏ i, bq M (tagSet r γ i).card (phi r P i) := mul_le_mul_of_nonneg_right hk hb0
    _ = _ := by ring

theorem exp_bound (D k : ℕ) (hk : k ≤ D + 1) : (1 + 1 / ((D : ℝ) + 1)) ^ k ≤ 4 := by
  have hD1 : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  have hbase : 1 ≤ 1 + 1 / ((D : ℝ) + 1) := by
    have : 0 ≤ 1 / ((D : ℝ) + 1) := by positivity
    linarith
  calc (1 + 1 / ((D : ℝ) + 1)) ^ k ≤ (1 + 1 / ((D : ℝ) + 1)) ^ (D + 1) :=
        pow_le_pow_right₀ hbase hk
    _ ≤ (Real.exp (1 / ((D : ℝ) + 1))) ^ (D + 1) := by
        apply pow_le_pow_left₀ (by linarith)
        have := Real.add_one_le_exp (1 / ((D : ℝ) + 1))
        linarith
    _ = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        field_simp
    _ ≤ 4 := by
        have := Real.exp_one_lt_d9
        linarith

theorem sigma_lemma {n : ℕ} (r : Fin n) (γ : Edge n → ℕ) (M : ℝ) (hM : 1 ≤ M) (D g : ℕ)
    (hγ : IsRootedCore r γ) (hD : absIdx γ ≤ D) (hg : excess γ = g) :
    ∏ i, (if (tagSet r γ i).card = 2 then 1 + 1 / ((D : ℝ) + 1)
      else ((2 * (D : ℝ) + 1) ^ 3 * M) ^ (tagSet r γ i).card) ≤
      4 ^ g * ((2 * (D : ℝ) + 1) ^ 3 * M) ^ (6 * g) := by
  obtain ⟨hVg, hg1, hVD⟩ := deg_facts r γ D g hγ hD hg
  have hsumd := sum_tag_card r γ
  have hX1 : 1 ≤ (2 * (D : ℝ) + 1) ^ 3 * M := by
    have : (1 : ℝ) ≤ (2 * (D : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) D])
    nlinarith
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
  have hS2 : (Finset.univ.filter (fun i => (tagSet r γ i).card = 2)).card ≤ D + 1 := by
    refine le_trans (Finset.card_le_card ?_) hVD
    intro i hi
    rw [Finset.mem_filter] at hi
    by_contra hni
    have := tag_empty r γ hγ.2.1 i hni
    omega
  have hSn : ∑ i ∈ Finset.univ.filter (fun i => ¬ (tagSet r γ i).card = 2), (tagSet r γ i).card
      ≤ 6 * g := by
    rw [Finset.sum_filter]
    have hper : ∀ i, (if ¬ (tagSet r γ i).card = 2 then (tagSet r γ i).card else 0) +
        6 * (if i ∈ vertexSet γ then 1 else 0) ≤ 3 * (tagSet r γ i).card := by
      intro i
      by_cases hi : i ∈ vertexSet γ
      · have := tag_two r γ hγ i hi
        rw [if_pos hi]
        by_cases h2 : (tagSet r γ i).card = 2
        · rw [if_neg (not_not.2 h2)]; omega
        · rw [if_pos h2]; omega
      · have := tag_empty r γ hγ.2.1 i hi
        rw [if_neg hi]
        split_ifs <;> omega
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hper i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_ite_mem_card, ← Finset.mul_sum, hsumd] at hh
    omega
  have hb1 := exp_bound D _ hS2
  have hb1' : (1 + 1 / ((D : ℝ) + 1)) ^ (Finset.univ.filter
      (fun i => (tagSet r γ i).card = 2)).card ≤ 4 ^ g :=
    le_trans hb1 (by
      calc (4 : ℝ) = 4 ^ 1 := (pow_one _).symm
        _ ≤ 4 ^ g := pow_le_pow_right₀ (by norm_num) hg1)
  have hb2 := pow_le_pow_right₀ hX1 hSn
  exact mul_le_mul hb1' hb2 (by positivity) (by positivity)

theorem comb_main {n : ℕ} (r : Fin n) (γ : Edge n → ℕ) (M : ℝ) (hM : 1 ≤ M) (D g : ℕ)
    (hγ : IsRootedCore r γ) (hD : absIdx γ ≤ D) (hg : excess γ = g) :
    ∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Tag γ)))).filter
        (fun P => IsVertexHomog r P ∧ IsPartConnected P),
      ∏ i, bq M (tagSet r γ i).card (phi r P i) ≤
      16 ^ g * ((D : ℝ) + 1) ^ g * (2 * (D : ℝ) + 1) ^ (18 * g) * M ^ (8 * g) := by
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hD1 : (1 : ℝ) ≤ (D : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) D; linarith
  have ht1 : (1 : ℝ) ≤ 4 * M ^ 2 * ((D : ℝ) + 1) := by nlinarith
  have ht0 : (0 : ℝ) < 4 * M ^ 2 * ((D : ℝ) + 1) := by linarith
  have hti0 : (0 : ℝ) ≤ (4 * M ^ 2 * ((D : ℝ) + 1))⁻¹ := inv_nonneg.2 ht0.le
  have hω0 : ∀ (i : Fin n) (q : Finset (Finset (Tag γ))),
      0 ≤ ((4 * M ^ 2 * ((D : ℝ) + 1))⁻¹) ^ (q.card - 1) * bq M (tagSet r γ i).card q :=
    fun i q => mul_nonneg (pow_nonneg hti0 _) (bq_nonneg M hM _ q)
  have hinj : Set.InjOn (fun P : Finpartition (Finset.univ : Finset (Tag γ)) => fun i => phi r P i)
      (((Finset.univ : Finset (Finpartition (Finset.univ : Finset (Tag γ)))).filter
        (fun P => IsVertexHomog r P ∧ IsPartConnected P) : Finset _) : Set _) := by
    intro P hP P' hP' h
    have hP1 := (Finset.mem_filter.1 hP).2.1
    have hP2 := (Finset.mem_filter.1 hP').2.1
    have h' : phi r P = phi r P' := h
    apply Finpartition.ext
    rw [parts_eq_biUnion r P hP1, parts_eq_biUnion r P' hP2, h']
  have hsub : ((Finset.univ : Finset (Finpartition (Finset.univ : Finset (Tag γ)))).filter
        (fun P => IsVertexHomog r P ∧ IsPartConnected P)).image
        (fun P : Finpartition (Finset.univ : Finset (Tag γ)) => fun i => phi r P i) ⊆
      Fintype.piFinset (fun i => (Finset.univ : Finset (Finpartition (tagSet r γ i))).image
        (fun Q => Q.parts)) := by
    intro Y hY
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hY
    rw [Fintype.mem_piFinset]
    intro i
    obtain ⟨Q, hQ⟩ := phi_exists r P (Finset.mem_filter.1 hP).2.1 i
    exact Finset.mem_image.2 ⟨Q, Finset.mem_univ _, hQ⟩
  have hdle : ∀ i, (tagSet r γ i).card ≤ 2 * D + 1 := by
    intro i
    have := Finset.single_le_sum (f := fun j => (tagSet r γ j).card) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ i)
    have h := sum_tag_card r γ
    omega
  calc ∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Tag γ)))).filter
        (fun P => IsVertexHomog r P ∧ IsPartConnected P),
        ∏ i, bq M (tagSet r γ i).card (phi r P i)
      ≤ ∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Tag γ)))).filter
        (fun P => IsVertexHomog r P ∧ IsPartConnected P),
        (4 * M ^ 2 * ((D : ℝ) + 1)) ^ g * ∏ i, (((4 * M ^ 2 * ((D : ℝ) + 1))⁻¹) ^
          ((phi r P i).card - 1) * bq M (tagSet r γ i).card (phi r P i)) := by
        apply Finset.sum_le_sum
        intro P hP
        exact stepA_lemma r γ M hM g _ ht1 P (phi_card_sum_le r γ D g hγ hD hg P
          (Finset.mem_filter.1 hP).2.1 (Finset.mem_filter.1 hP).2.2)
    _ = (4 * M ^ 2 * ((D : ℝ) + 1)) ^ g *
        ∑ Y ∈ ((Finset.univ : Finset (Finpartition (Finset.univ : Finset (Tag γ)))).filter
          (fun P => IsVertexHomog r P ∧ IsPartConnected P)).image
          (fun P : Finpartition (Finset.univ : Finset (Tag γ)) => fun i => phi r P i),
          ∏ i, (((4 * M ^ 2 * ((D : ℝ) + 1))⁻¹) ^ ((Y i).card - 1) *
            bq M (tagSet r γ i).card (Y i)) := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ (4 * M ^ 2 * ((D : ℝ) + 1)) ^ g *
        ∑ Y ∈ Fintype.piFinset (fun i => (Finset.univ : Finset (Finpartition (tagSet r γ i))).image
          (fun Q => Q.parts)),
          ∏ i, (((4 * M ^ 2 * ((D : ℝ) + 1))⁻¹) ^ ((Y i).card - 1) *
            bq M (tagSet r γ i).card (Y i)) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht0.le _)
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun Y _ _ => Finset.prod_nonneg (fun i _ => hω0 i _))
    _ = (4 * M ^ 2 * ((D : ℝ) + 1)) ^ g *
        ∏ i, ∑ q ∈ (Finset.univ : Finset (Finpartition (tagSet r γ i))).image (fun Q => Q.parts),
          (((4 * M ^ 2 * ((D : ℝ) + 1))⁻¹) ^ (q.card - 1) * bq M (tagSet r γ i).card q) := by
        rw [Finset.prod_univ_sum]
    _ ≤ (4 * M ^ 2 * ((D : ℝ) + 1)) ^ g *
        ∏ i, (if (tagSet r γ i).card = 2 then 1 + 1 / ((D : ℝ) + 1)
          else ((2 * (D : ℝ) + 1) ^ 3 * M) ^ (tagSet r γ i).card) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht0.le _)
        exact Finset.prod_le_prod (fun i _ => Finset.sum_nonneg (fun q _ => hω0 i q))
          (fun i _ => vsum (tagSet r γ i) M hM D (hdle i))
    _ ≤ (4 * M ^ 2 * ((D : ℝ) + 1)) ^ g * (4 ^ g * ((2 * (D : ℝ) + 1) ^ 3 * M) ^ (6 * g)) :=
        mul_le_mul_of_nonneg_left (sigma_lemma r γ M hM D g hγ hD hg) (pow_nonneg ht0.le _)
    _ = 16 ^ g * ((D : ℝ) + 1) ^ g * (2 * (D : ℝ) + 1) ^ (18 * g) * M ^ (8 * g) := by
        rw [show (16 : ℝ) ^ g = 4 ^ g * 4 ^ g by rw [← mul_pow]; norm_num]
        generalize (2 * (D : ℝ) + 1) = A
        generalize ((D : ℝ) + 1) = B
        ring

theorem tag_card_le {n : ℕ} (r : Fin n) (γ : Edge n → ℕ) (i : Fin n) :
    (tagSet r γ i).card ≤ 2 * absIdx γ + 1 := by
  have := Finset.single_le_sum (f := fun j => (tagSet r γ j).card) (fun j _ => Nat.zero_le _)
    (Finset.mem_univ i)
  have h := sum_tag_card r γ
  omega

end AMPLD_F63

open AMPLowDeg.RankOne AMPLD_F63

set_option maxHeartbeats 1000000 in
theorem solution (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π)
    (n D g : ℕ) (r : Fin n) (s : ℝ) (hs : 0 < s)
    (hstab : ∫ p, (deriv (eta π s) (s * p.1 + Real.sqrt s * p.2)) ^ 2
      ∂(π.prod (gaussianReal 0 1)) ≤ 1)
    (γ : Edge n → ℕ) (hγ : IsRootedCore r γ) (hD : absIdx γ ≤ D) (hg : excess γ = g) :
    ∫ w, (Ccum π s r γ (Hfield s w)) ^ 2 ∂(chanLaw π n) ≤
      ((D : ℝ) + 1) ^ (2 * g) * (2 * (D : ℝ) + 1) ^ (36 * g) * (2 : ℝ) ^ (8 * g) *
        MD π D ^ (16 * g) := by
  have hM : 1 ≤ MD π D := le_max_left _ _
  have hexp : ∀ w, Ccum π s r γ (Hfield s w) =
      ∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Tag γ)))).filter
        (fun P => IsVertexHomog r P ∧ IsPartConnected P),
        ∏ i, fq π s (phi r P i) (Hfield s w i) :=
    fun w => core_expansion π n r s hs γ (Hfield s w)
  set F := (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Tag γ)))).filter
        (fun P => IsVertexHomog r P ∧ IsPartConnected P) with hF
  set M := MD π D with hMdef
  let β : Finpartition (Finset.univ : Finset (Tag γ)) → ℝ := fun P =>
    ∏ i, bq M (tagSet r γ i).card (phi r P i)
  have hβ : ∀ P, 0 < β P := fun P => Finset.prod_pos (fun i _ => bq_pos M hM _ _)
  have hvb : ∀ P ∈ F, ∀ i,
      Integrable (fun p : ℝ × ℝ => fq π s (phi r P i) (s * p.1 + Real.sqrt s * p.2) ^ 2)
        (π.prod (gaussianReal 0 1)) ∧
      ∫ p, fq π s (phi r P i) (s * p.1 + Real.sqrt s * p.2) ^ 2 ∂(π.prod (gaussianReal 0 1)) ≤
        bq M (tagSet r γ i).card (phi r P i) ^ 2 := by
    intro P hP i
    obtain ⟨Q, hQ⟩ := phi_exists r P (Finset.mem_filter.1 hP).2.1 i
    refine vertex_bound π hmom s hs hstab D (tagSet r γ i).card (phi r P i) ?_ ?_ ?_
    · intro A hA; rw [← hQ] at hA; exact Q.nonempty_of_mem_parts hA
    · rw [← hQ]; exact Q.sum_card_parts
    · have := tag_card_le r γ i; omega
  let T : Finpartition (Finset.univ : Finset (Tag γ)) → (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
    fun P w => ∏ i, fq π s (phi r P i) (Hfield s w i)
  have hTsq : ∀ P w, T P w ^ 2 =
      ∏ i, (fun i (p : ℝ × ℝ) => fq π s (phi r P i) (s * p.1 + Real.sqrt s * p.2) ^ 2) i
        (w.1 i, w.2 i) := by
    intro P w
    simp only [T]
    rw [← Finset.prod_pow]
    rfl
  have hTint : ∀ P ∈ F, Integrable (fun w => T P w ^ 2) (chanLaw π n) := by
    intro P hP
    have := chan_fact_int π n _ (fun i => (hvb P hP i).1)
    refine this.congr (ae_of_all _ (fun w => ?_))
    simp only
    rw [hTsq]
  have hTbd : ∀ P ∈ F, ∫ w, T P w ^ 2 ∂(chanLaw π n) ≤ β P ^ 2 := by
    intro P hP
    have hcf := chan_fact π n
      (fun i (p : ℝ × ℝ) => fq π s (phi r P i) (s * p.1 + Real.sqrt s * p.2) ^ 2)
    rw [integral_congr_ae (ae_of_all _ (hTsq P)), hcf]
    simp only [β]
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod (fun i _ => integral_nonneg (fun _ => sq_nonneg _))
      (fun i _ => (hvb P hP i).2)
  have hpt : ∀ w, (∑ P ∈ F, T P w) ^ 2 ≤ (∑ P ∈ F, β P) * ∑ P ∈ F, T P w ^ 2 / β P := by
    intro w
    have h := Finset.sum_mul_sq_le_sq_mul_sq F (fun P => Real.sqrt (β P))
      (fun P => T P w / Real.sqrt (β P))
    have e1 : ∀ P ∈ F, Real.sqrt (β P) * (T P w / Real.sqrt (β P)) = T P w := fun P _ =>
      mul_div_cancel₀ _ (Real.sqrt_ne_zero'.2 (hβ P))
    have e2 : ∀ P ∈ F, Real.sqrt (β P) ^ 2 = β P := fun P _ => Real.sq_sqrt (hβ P).le
    have e3 : ∀ P ∈ F, (T P w / Real.sqrt (β P)) ^ 2 = T P w ^ 2 / β P := fun P hP => by
      rw [div_pow, e2 P hP]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at h
    exact h
  have hB := comb_main r γ M hM D g hγ hD hg
  have hsumβ0 : 0 ≤ ∑ P ∈ F, β P := Finset.sum_nonneg (fun P _ => (hβ P).le)
  calc ∫ w, (Ccum π s r γ (Hfield s w)) ^ 2 ∂(chanLaw π n)
      = ∫ w, (∑ P ∈ F, T P w) ^ 2 ∂(chanLaw π n) := by
        refine integral_congr_ae (ae_of_all _ (fun w => ?_))
        show Ccum π s r γ (Hfield s w) ^ 2 = (∑ P ∈ F, T P w) ^ 2
        rw [hexp w]
    _ ≤ ∫ w, (∑ P ∈ F, β P) * ∑ P ∈ F, T P w ^ 2 / β P ∂(chanLaw π n) := by
        apply integral_mono_of_nonneg (ae_of_all _ (fun w => sq_nonneg _))
        · exact (integrable_finsetSum F (fun P hP => (hTint P hP).div_const (β P))).const_mul _
        · exact ae_of_all _ hpt
    _ = (∑ P ∈ F, β P) * ∑ P ∈ F, (∫ w, T P w ^ 2 ∂(chanLaw π n)) / β P := by
        rw [integral_const_mul, integral_finset_sum F (fun P hP => (hTint P hP).div_const (β P))]
        refine congrArg (fun x => (∑ P ∈ F, β P) * x) (Finset.sum_congr rfl (fun P _ => ?_))
        exact integral_div _ _
    _ ≤ (∑ P ∈ F, β P) * ∑ P ∈ F, β P := by
        apply mul_le_mul_of_nonneg_left _ hsumβ0
        apply Finset.sum_le_sum
        intro P hP
        rw [div_le_iff₀ (hβ P)]
        have := hTbd P hP
        nlinarith
    _ = (∑ P ∈ F, β P) ^ 2 := by ring
    _ ≤ (16 ^ g * ((D : ℝ) + 1) ^ g * (2 * (D : ℝ) + 1) ^ (18 * g) * M ^ (8 * g)) ^ 2 :=
        pow_le_pow_left₀ hsumβ0 hB 2
    _ = ((D : ℝ) + 1) ^ (2 * g) * (2 * (D : ℝ) + 1) ^ (36 * g) * (2 : ℝ) ^ (8 * g) *
          M ^ (16 * g) := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul]
        generalize (2 * (D : ℝ) + 1) = A
        generalize ((D : ℝ) + 1) = B
        ring
