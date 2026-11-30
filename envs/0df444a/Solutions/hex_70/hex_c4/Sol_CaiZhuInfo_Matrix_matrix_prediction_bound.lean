-- Prove2me | solution 1 for CaiZhuInfo.Matrix.matrix_prediction_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:04:23.859316+00:00
-- url     : https://prove2.me/submissions/94e627d5-9f94-4238-ae50-a2795b3a413d

import Mathlib
import Definitions.hex_63.hex_b4.Def_CaiZhuInfo_Matrix_matrixProduct
import Theorems.hex_b9.hex_c4.Thm_CaiZhuInfo_Matrix_projected_prediction
import Theorems.hex_a8.hex_18.Thm_CaiZhuInfo_Matrix_frobenius_test_count
import Theorems.hex_04.hex_85.Thm_CaiZhuInfo_Matrix_rank_factorization_fiber
import Theorems.hex_8a.hex_50.Thm_CaiZhuInfo_Matrix_entropy_projection

open MeasureTheory
open scoped Classical ENNReal
open CaiZhuInfo.Matrix

namespace CZ_MAT2

theorem mass_nonneg {A : Type} (p : PMF A) (a : A) : 0 ≤ mass p a := ENNReal.toReal_nonneg

theorem mass_sum {A : Type} [Fintype A] (p : PMF A) : ∑ a, mass p a = 1 := by
  unfold mass
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top p a)]
  have := p.tsum_coe
  rw [tsum_fintype] at this
  rw [this]; simp

theorem ud_nonneg {A : Type} [Fintype A] (p : PMF A) : 0 ≤ uniformDivergence p := by
  have hN : (0 : ℝ) < Fintype.card A := by
    have : Nonempty A := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := mass_sum p
      simp at this
    exact_mod_cast Fintype.card_pos
  unfold uniformDivergence finiteEntropy FuchsVdGraaf.entropy logTwo
  have key : ∀ a, mass p a - 1 / (Fintype.card A : ℝ) ≤
      mass p a * Real.log (mass p a) + mass p a * Real.log (Fintype.card A) := by
    intro a
    rcases (mass_nonneg p a).eq_or_lt with h | h
    · rw [← h]; simp
    · have h1 := Real.log_le_sub_one_of_pos (x := 1 / ((Fintype.card A : ℝ) * mass p a))
        (by positivity)
      rw [one_div, Real.log_inv, Real.log_mul hN.ne' h.ne'] at h1
      have h2 : mass p a * ((Fintype.card A : ℝ) * mass p a)⁻¹ = 1 / (Fintype.card A : ℝ) := by
        field_simp
      nlinarith [mul_le_mul_of_nonneg_left h1 h.le]
  have hs := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => key a)
  rw [Finset.sum_sub_distrib, mass_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_add_distrib, ← Finset.sum_mul, mass_sum] at hs
  have hs' : 0 ≤ ∑ a, mass p a * Real.log (mass p a) + Real.log (Fintype.card A) := by
    have : (Fintype.card A : ℝ) * (1 / Fintype.card A) = 1 := by field_simp
    linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [Real.logb]
  rw [sub_nonneg, neg_le_iff_add_nonneg']
  have : ∑ a, mass p a * (Real.log (mass p a) / Real.log 2) =
      (∑ a, mass p a * Real.log (mass p a)) / Real.log 2 := by
    rw [Finset.sum_div]; congr 1; funext a; ring
  rw [this, ← add_div]
  exact div_nonneg (by linarith) hl2.le

theorem frob_proj {F : Type} [Field F] {d t s m : ℕ} (L : Mat F d t) (R : Mat F d s)
    (X : Mat F t m) (Y : Mat F s m) :
    CaiZhuInfo.Matrix.frobenius (L.transpose * R) (matrixProduct X Y) =
      CaiZhuInfo.Matrix.frobenius (L * X) (R * Y) := by
  unfold CaiZhuInfo.Matrix.frobenius matrixProduct
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  have e1 : ∀ (f : Fin t → Fin s → Fin m → Fin d → F),
      ∑ i, ∑ j, ∑ k, ∑ a, f i j k a = ∑ a, ∑ k, ∑ j, ∑ i, f i j k a := by
    intro f
    calc ∑ i, ∑ j, ∑ k, ∑ a, f i j k a = ∑ i, ∑ j, ∑ a, ∑ k, f i j k a := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          exact Finset.sum_comm
      _ = ∑ i, ∑ a, ∑ j, ∑ k, f i j k a := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact Finset.sum_comm
      _ = ∑ a, ∑ i, ∑ j, ∑ k, f i j k a := Finset.sum_comm
      _ = ∑ a, ∑ i, ∑ k, ∑ j, f i j k a := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
          exact Finset.sum_comm
      _ = ∑ a, ∑ k, ∑ i, ∑ j, f i j k a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          exact Finset.sum_comm
      _ = ∑ a, ∑ k, ∑ j, ∑ i, f i j k a := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
          exact Finset.sum_comm
  rw [e1]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem frob_sub {F : Type} [Field F] {d m : ℕ} (Λ A B : Mat F d m) :
    CaiZhuInfo.Matrix.frobenius Λ A - CaiZhuInfo.Matrix.frobenius Λ B =
      CaiZhuInfo.Matrix.frobenius Λ (A - B) := by
  unfold CaiZhuInfo.Matrix.frobenius
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.sub_apply, mul_sub]

theorem rank_pos_of_ne {F : Type} [Field F] {t s : ℕ} (A : Mat F t s) (hA : A ≠ 0) :
    0 < A.rank := by
  rw [Nat.pos_iff_ne_zero]
  intro h
  apply hA
  unfold Matrix.rank at h
  rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
  ext i j
  have := congrArg (fun f => f (Pi.single j 1) i) h
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using this


theorem mean_sum {A B ι : Type} [Fintype A] [Fintype B] (p : PMF A) (q : PMF B)
    (S : Finset ι) (f : ι → A → B → ℝ) :
    ∑ i ∈ S, mean p (fun X => mean q (fun Y => f i X Y)) =
      mean p (fun X => mean q (fun Y => ∑ i ∈ S, f i X Y)) := by
  unfold mean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  exact Finset.sum_comm

theorem mean_nonneg {A : Type} [Fintype A] (p : PMF A) (f : A → ℝ) (hf : ∀ a, 0 ≤ f a) :
    0 ≤ mean p f :=
  Finset.sum_nonneg fun a _ => mul_nonneg (mass_nonneg p a) (hf a)

theorem mean_mono {A : Type} [Fintype A] (p : PMF A) (f g : A → ℝ) (hf : ∀ a, f a ≤ g a) :
    mean p f ≤ mean p g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hf a) (mass_nonneg p a)

theorem mean_const_mul {A : Type} [Fintype A] (p : PMF A) (f : A → ℝ) (K : ℝ) :
    mean p (fun a => K * f a) = K * mean p f := by
  unfold mean; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_; ring

theorem sum_le_card_mul_of_mean {ι : Type} (S : Finset ι) (f : ι → ℝ) (B : ℝ)
    (h : (∑ i ∈ S, f i) / (S.card : ℝ) ≤ B) : ∑ i ∈ S, f i ≤ S.card * B := by
  rcases Nat.eq_zero_or_pos S.card with h0 | h0
  · rw [Finset.card_eq_zero.1 h0]; simp
  · have hc : (0 : ℝ) < S.card := by exact_mod_cast h0
    rw [div_le_iff₀ hc] at h; linarith
end CZ_MAT2

open CZ_MAT2 in
theorem solution {F : Type} [Field F] [Fintype F]
    (m t s : ℕ) (hm : 0 < m) (ht : 0 < t) (hts : t ≤ s)
    (p : PMF (Mat F t m)) (q : PMF (Mat F s m)) (z : Mat F s m → Mat F t s) :
    let η : ℝ := mean p (fun X => mean q (fun Y => if z Y = matrixProduct X Y then 0 else 1))
    let Q : ℝ := (Fintype.card F : ℝ) ^ (t * s)
    ((m : ℝ) * t * logTwo (Fintype.card F) * (1 - Q / (Q - 1) * η) - c₀ * kappa F t s ≤
      uniformDivergence p + uniformDivergence q) ∧
    (η = 0 → (m : ℝ) * t * logTwo (Fintype.card F) ≤
      uniformDivergence p + uniformDivergence q) := by
  intro η Q
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  set qF : ℝ := (Fintype.card F : ℝ) with hqF
  set c : ℝ := qF / (qF - 1) with hc
  set Lg : ℝ := logTwo qF with hLg
  set Dp := uniformDivergence p with hDp
  set Dq := uniformDivergence q with hDq
  have hDq0 : 0 ≤ Dq := ud_nonneg q
  have hDp0 : 0 ≤ Dp := ud_nonneg p
  have hLg0 : 0 ≤ Lg := Real.logb_nonneg (by norm_num) hq1.le
  have hs : 0 < s := lt_of_lt_of_le ht hts
  let ηΛ : Mat F t s → ℝ := fun Λ => mean p (fun X => mean q (fun Y =>
    if CaiZhuInfo.Matrix.frobenius Λ (z Y) = CaiZhuInfo.Matrix.frobenius Λ (matrixProduct X Y)
    then 0 else 1))
  -- per pair
  have hpair : ∀ d : ℕ, 0 < d → ∀ (L : Mat F d t) (R : Mat F d s),
      ((d : ℝ) * m * Lg * (1 - c * ηΛ (L.transpose * R)) - c₀ ≤
        uniformDivergence (projectedLaw L p) + uniformDivergence (projectedLaw R q)) ∧
      (ηΛ (L.transpose * R) = 0 → (d : ℝ) * m * Lg ≤
        uniformDivergence (projectedLaw L p) + uniformDivergence (projectedLaw R q)) := by
    intro d hd L R
    have h := projected_prediction d t s m hd hm L R p q
      (fun Y => CaiZhuInfo.Matrix.frobenius (L.transpose * R) (z Y))
    have heq : (mean p fun X => mean q fun Y =>
        if CaiZhuInfo.Matrix.frobenius (L.transpose * R) (z Y) =
          CaiZhuInfo.Matrix.frobenius (L * X) (R * Y) then 0 else 1) = ηΛ (L.transpose * R) := by
      simp only [ηΛ, frob_proj]
    simp only at h
    rw [heq] at h
    exact h
  -- pair sums
  have hpairsum : ∀ d : ℕ, 0 < d → d ≤ t → ∀ g : Mat F d t × Mat F d s → ℝ,
      (∀ LR ∈ fullRowRankMatrices F d t ×ˢ fullRowRankMatrices F d s,
        g LR ≤ uniformDivergence (projectedLaw LR.1 p) + uniformDivergence (projectedLaw LR.2 q)) →
      ∑ LR ∈ fullRowRankMatrices F d t ×ˢ fullRowRankMatrices F d s, g LR ≤
        ((fullRowRankMatrices F d t).card * (fullRowRankMatrices F d s).card : ℝ) *
          ((d : ℝ) / t * Dp + (d : ℝ) / s * Dq) := by
    intro d hd hdt g hg
    have hA := sum_le_card_mul_of_mean (fullRowRankMatrices F d t)
      (fun T => uniformDivergence (projectedLaw T p)) _ (entropy_projection d t m hd hdt p).2
    have hB := sum_le_card_mul_of_mean (fullRowRankMatrices F d s)
      (fun T => uniformDivergence (projectedLaw T q)) _
      (entropy_projection d s m hd (hdt.trans hts) q).2
    calc _ ≤ ∑ LR ∈ fullRowRankMatrices F d t ×ˢ fullRowRankMatrices F d s,
          (uniformDivergence (projectedLaw LR.1 p) + uniformDivergence (projectedLaw LR.2 q)) :=
          Finset.sum_le_sum hg
      _ = ((fullRowRankMatrices F d s).card : ℝ) *
            ∑ L ∈ fullRowRankMatrices F d t, uniformDivergence (projectedLaw L p) +
          ((fullRowRankMatrices F d t).card : ℝ) *
            ∑ R ∈ fullRowRankMatrices F d s, uniformDivergence (projectedLaw R q) := by
          rw [Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product_right]
          simp only [Finset.sum_const, nsmul_eq_mul]
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by
          have h1 := mul_le_mul_of_nonneg_left hA
            (Nat.cast_nonneg (α := ℝ) (fullRowRankMatrices F d s).card)
          have h2 := mul_le_mul_of_nonneg_left hB
            (Nat.cast_nonneg (α := ℝ) (fullRowRankMatrices F d t).card)
          nlinarith
  set NZ : Finset (Mat F t s) := Finset.univ.filter (fun Λ : Mat F t s => Λ ≠ 0) with hNZ
  let a : Mat F t s → ℝ := fun Λ => (m : ℝ) * Lg * (1 - c * ηΛ Λ)
  have hclass : ∀ d ∈ Finset.Icc 1 t,
      ∑ Λ ∈ NZ.filter (fun Λ => Λ.rank = d), (a Λ - c₀ / (Λ.rank : ℝ)) ≤
        ((NZ.filter (fun Λ => Λ.rank = d)).card : ℝ) * (Dp / t + Dq / s) := by
    intro d hdI
    obtain ⟨hd1, hdt⟩ := Finset.mem_Icc.1 hdI
    have hd : 0 < d := hd1
    obtain ⟨hrk, N, hN, hfib⟩ := rank_factorization_fiber (F := F) d t s hd hdt (hdt.trans hts)
    set Sd := NZ.filter (fun Λ => Λ.rank = d) with hSd
    set AB := fullRowRankMatrices F d t ×ˢ fullRowRankMatrices F d s with hAB
    have hmaps : ∀ LR ∈ AB, LR.1.transpose * LR.2 ∈ Sd := by
      intro LR hLR
      rw [Finset.mem_product] at hLR
      have hr := hrk LR.1 hLR.1 LR.2 hLR.2
      simp only [Sd, NZ, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, hr⟩
      intro h0; rw [h0, Matrix.rank_zero] at hr; omega
    have hsumfib : ∀ h : Mat F t s → ℝ,
        ∑ LR ∈ AB, h (LR.1.transpose * LR.2) = (N : ℝ) * ∑ Λ ∈ Sd, h Λ := by
      intro h
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Λ hΛ => ?_
      have hrank : Λ.rank = d := (Finset.mem_filter.1 hΛ).2
      rw [Finset.sum_congr rfl (fun LR hLR => by rw [(Finset.mem_filter.1 hLR).2]),
        Finset.sum_const, hfib Λ hrank, nsmul_eq_mul]
    have hcard : ((fullRowRankMatrices F d t).card * (fullRowRankMatrices F d s).card : ℝ) =
        N * Sd.card := by
      have := hsumfib (fun _ => 1)
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hAB, Finset.card_product] at this
      push_cast at this ⊢; linarith
    have hps := hpairsum d hd hdt (fun LR => (d : ℝ) * a (LR.1.transpose * LR.2) - c₀)
      (fun LR _ => by
        have := (hpair d hd LR.1 LR.2).1
        simp only [a]
        have e : (d : ℝ) * ((m : ℝ) * Lg * (1 - c * ηΛ (LR.1.transpose * LR.2))) =
          (d : ℝ) * m * Lg * (1 - c * ηΛ (LR.1.transpose * LR.2)) := by ring
        rw [e]; exact this)
    rw [hsumfib (fun Λ => (d : ℝ) * a Λ - c₀), hcard] at hps
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have h2 : ∑ Λ ∈ Sd, ((d : ℝ) * a Λ - c₀) ≤
        Sd.card * ((d : ℝ) / t * Dp + (d : ℝ) / s * Dq) := by
      rw [mul_assoc] at hps; exact le_of_mul_le_mul_left hps hNpos
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
    have h3 : ∑ Λ ∈ Sd, (a Λ - c₀ / (Λ.rank : ℝ)) =
        (1 / (d : ℝ)) * ∑ Λ ∈ Sd, ((d : ℝ) * a Λ - c₀) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Λ hΛ => ?_
      rw [(Finset.mem_filter.1 hΛ).2]; field_simp
    rw [h3]
    have htpos : (0 : ℝ) < t := by exact_mod_cast ht
    have hspos : (0 : ℝ) < s := by exact_mod_cast hs
    calc _ ≤ (1 / (d : ℝ)) * (Sd.card * ((d : ℝ) / t * Dp + (d : ℝ) / s * Dq)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by field_simp
  have hrankI : ∀ Λ ∈ NZ, Λ.rank ∈ Finset.Icc 1 t := fun Λ hΛ =>
    Finset.mem_Icc.2 ⟨rank_pos_of_ne Λ (Finset.mem_filter.1 hΛ).2, Matrix.rank_le_height Λ⟩
  have hNZsum : ∑ Λ ∈ NZ, (a Λ - c₀ / (Λ.rank : ℝ)) ≤ (NZ.card : ℝ) * (Dp / t + Dq / s) := by
    rw [← Finset.sum_fiberwise_of_maps_to hrankI, Finset.card_eq_sum_card_fiberwise hrankI]
    push_cast; rw [Finset.sum_mul]
    exact Finset.sum_le_sum hclass
  have hcardNZ : (NZ.card : ℝ) = Q - 1 := by
    rw [hNZ, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have : Fintype.card (Mat F t s) = Fintype.card F ^ (t * s) := by
      simp [Matrix, ← pow_mul, mul_comm]
    rw [this, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ Fintype.card_ne_zero))]
    push_cast; ring
  have hts1 : 1 ≤ t * s := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hQ1 : 1 < Q := one_lt_pow₀ hq1 (by omega)
  set K : ℝ := (qF - 1) * qF ^ (t * s - 1) with hK
  have hcK : c * K = Q := by
    rw [hc, hK]
    have : qF - 1 ≠ 0 := by linarith
    field_simp
    rw [← pow_succ', Nat.sub_add_cancel hts1]
  have hinner : ∀ X Y, ∑ Λ ∈ NZ,
      (if CaiZhuInfo.Matrix.frobenius Λ (z Y) = CaiZhuInfo.Matrix.frobenius Λ (matrixProduct X Y)
        then (0 : ℝ) else 1) = K * (if z Y = matrixProduct X Y then 0 else 1) := by
    intro X Y
    by_cases hE : z Y = matrixProduct X Y
    · simp [hE]
    · rw [if_neg hE, mul_one, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
        nsmul_eq_mul, mul_one, Finset.filter_filter]
      have hcnt := frobenius_test_count t s (z Y - matrixProduct X Y) (sub_ne_zero.2 hE)
      rw [hK, ← hcnt]
      congr 2
      ext Λ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← frob_sub, sub_ne_zero]
  have hηsum : ∑ Λ ∈ NZ, ηΛ Λ = K * η := by
    simp only [ηΛ]
    rw [mean_sum]
    simp only [hinner]
    rw [← mean_const_mul]
    congr 1; funext X
    rw [mean_const_mul]
  have hκ : ∑ Λ ∈ NZ, c₀ / (Λ.rank : ℝ) = c₀ * kappa F t s * NZ.card / t := by
    have htpos : (0 : ℝ) < t := by exact_mod_cast ht
    have hNZpos : (NZ.card : ℝ) ≠ 0 := by rw [hcardNZ]; linarith
    have hk : kappa F t s * NZ.card = ∑ Λ ∈ NZ, (t : ℝ) / (Λ.rank : ℝ) := by
      unfold kappa
      simp only
      rw [div_mul_cancel₀ _ hNZpos]
    rw [mul_assoc, hk, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun Λ _ => ?_
    field_simp
  have hsumA : ∑ Λ ∈ NZ, (a Λ - c₀ / (Λ.rank : ℝ)) =
      (m : ℝ) * Lg * (NZ.card - c * (K * η)) - c₀ * kappa F t s * NZ.card / t := by
    rw [Finset.sum_sub_distrib, hκ, ← hηsum]
    congr 1
    simp only [a, mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs
  have htsR : (t : ℝ) ≤ s := by exact_mod_cast hts
  have hDq' : (t : ℝ) / s * Dq ≤ Dq := by
    have : (t : ℝ) / s ≤ 1 := (div_le_one hspos).2 htsR
    nlinarith
  constructor
  · rw [hsumA, hcardNZ] at hNZsum
    have e : c * (K * η) = Q * η := by rw [← mul_assoc, hcK]
    rw [e] at hNZsum
    have hn : (0 : ℝ) < Q - 1 := by linarith
    have key : (m : ℝ) * t * Lg * (1 - Q / (Q - 1) * η) - c₀ * kappa F t s =
        (t / (Q - 1)) * ((m : ℝ) * Lg * (Q - 1 - Q * η) -
          c₀ * kappa F t s * (Q - 1) / t) := by
      field_simp
    have key2 : (t / (Q - 1)) * ((Q - 1) * (Dp / t + Dq / s)) = Dp + t / s * Dq := by
      field_simp
    have hle := mul_le_mul_of_nonneg_left hNZsum
      (div_nonneg htpos.le hn.le : (0 : ℝ) ≤ t / (Q - 1))
    rw [key2] at hle
    change (m : ℝ) * t * Lg * (1 - Q / (Q - 1) * η) - c₀ * kappa F t s ≤ Dp + Dq
    rw [key]
    linarith
  · intro hη0
    have hηΛ0 : ∀ Λ, ηΛ Λ = 0 := by
      intro Λ
      apply le_antisymm
      · rw [← hη0]
        apply mean_mono; intro X; apply mean_mono; intro Y
        by_cases hE : z Y = matrixProduct X Y
        · simp [hE]
        · rw [if_neg hE]; split_ifs <;> norm_num
      · apply mean_nonneg; intro X; apply mean_nonneg; intro Y; split_ifs <;> norm_num
    let Λ0 : Mat F t s := Matrix.of fun _ _ => 1
    have hΛ0 : Λ0 ≠ 0 := by
      intro h
      have := congrFun (congrFun h ⟨0, ht⟩) ⟨0, hs⟩
      simp [Λ0] at this
    set d := Λ0.rank with hd_def
    have hd : 0 < d := rank_pos_of_ne Λ0 hΛ0
    have hdt : d ≤ t := Matrix.rank_le_height Λ0
    obtain ⟨-, N, hN, hfib⟩ := rank_factorization_fiber (F := F) d t s hd hdt (hdt.trans hts)
    have hne : (fullRowRankMatrices F d t ×ˢ fullRowRankMatrices F d s).Nonempty := by
      have h1 := hfib Λ0 rfl
      have h2 : ((fullRowRankMatrices F d t ×ˢ fullRowRankMatrices F d s).filter
          fun LR => LR.1.transpose * LR.2 = Λ0).Nonempty := by
        rw [← Finset.card_pos, h1]; exact hN
      exact h2.mono (Finset.filter_subset _ _)
    have hps := hpairsum d hd hdt (fun _ => (d : ℝ) * m * Lg)
      (fun LR _ => (hpair d hd LR.1 LR.2).2 (hηΛ0 _))
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product] at hps
    push_cast at hps
    have hcpos : (0 : ℝ) < ((fullRowRankMatrices F d t).card * (fullRowRankMatrices F d s).card : ℝ) := by
      rw [← Nat.cast_mul, ← Finset.card_product]; exact_mod_cast hne.card_pos
    have h1 := le_of_mul_le_mul_left hps hcpos
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
    have h2 : (m : ℝ) * t * Lg ≤ Dp + t / s * Dq := by
      have e1 : (d : ℝ) / t * Dp + (d : ℝ) / s * Dq = (d / t) * (Dp + t / s * Dq) := by
        field_simp
      rw [e1] at h1
      have e2 : (d : ℝ) * m * Lg = (d / t) * (m * t * Lg) := by field_simp
      rw [e2] at h1
      exact le_of_mul_le_mul_left h1 (by positivity)
    change (m : ℝ) * t * Lg ≤ Dp + Dq
    linarith
