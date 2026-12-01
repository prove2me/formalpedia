-- Prove2me | solution 1 for APSCounting893.Main.normalized_quadratic_integral_product
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:25:25.353924+00:00
-- url     : https://prove2.me/submissions/fc3eff92-ff2e-4b75-9f75-f13672f5f784

import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Theorems.hex_05.hex_33.Thm_APSCounting893_Main_characteristic_free_quadratic_product
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma algebraic_laurent_regular_projective_ratio
    {K : Type} [Field K] (D : LaurentValuationData K) {n : ℕ}
    (v : Fin n → AlgebraicLaurentField K) (hv : v ≠ 0) :
    ∃ j : Fin n, v j ≠ 0 ∧ ∀ i, 0 ≤ D.valuation (v i / v j) := by
  classical
  have hex : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  let B := Finset.univ.filter (fun i => v i ≠ 0)
  have hB : B.Nonempty := by obtain ⟨j, hj⟩ := hex; exact ⟨j, by simp [B, hj]⟩
  obtain ⟨j, hjB, hmin⟩ := B.exists_min_image (fun i => D.valuation (v i)) hB
  have hj : v j ≠ 0 := (Finset.mem_filter.mp hjB).2
  refine ⟨j, hj, ?_⟩
  intro i
  by_cases hi : v i = 0
  · simp only [hi, zero_div, D.valuation.map_zero]
    exact le_top
  have hmi := hmin i (by simp [B, hi])
  have hq : v i / v j ≠ 0 := div_ne_zero hi hj
  have hValI : D.valuation (v i) ≠ ⊤ := (D.valuation.top_iff).not.mpr hi
  have hValJ : D.valuation (v j) ≠ ⊤ := (D.valuation.top_iff).not.mpr hj
  have hValQ : D.valuation (v i / v j) ≠ ⊤ := (D.valuation.top_iff).not.mpr hq
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hValI
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hValJ
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp hValQ
  have he := D.valuation.map_mul (v i / v j) (v j)
  rw [div_mul_cancel₀ _ hj, ← ha, ← hb, ← hc, ← WithTop.coe_add] at he
  have hEq : a = c + b := WithTop.coe_inj.mp he
  rw [← ha, ← hb, WithTop.coe_le_coe] at hmi
  rw [← hc]
  exact_mod_cast (show (0 : ℚ) ≤ c by linarith)

lemma algebraic_laurent_projective_normalization
    {K : Type} [Field K] (D : LaurentValuationData K) {n : ℕ}
    (v : Fin n → AlgebraicLaurentField K) (hv : v ≠ 0) :
    ∃ (q : Fin n → D.ring) (a : AlgebraicLaurentField K), a ≠ 0 ∧
      (∀ i, (q i).val = a * v i) ∧ ∃ j, q j = 1 := by
  obtain ⟨j, hj, hreg⟩ := algebraic_laurent_regular_projective_ratio D v hv
  let q : Fin n → D.ring := fun i => ⟨v i / v j, hreg i⟩
  refine ⟨q, (v j)⁻¹, inv_ne_zero hj, ?_, j, ?_⟩
  · intro i
    change v i / v j = (v j)⁻¹ * v i
    rw [div_eq_mul_inv, mul_comm]
  · apply Subtype.ext
    change v j / v j = 1
    exact div_self hj
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma finsupp_prod_scaled_ring {A : Type} [CommRing A] {n : ℕ}
    (e : Fin n →₀ ℕ) (a : A) (x : Fin n → A) :
    e.prod (fun i k => (a * x i) ^ k) =
      a ^ e.sum (fun _ k => k) * e.prod (fun i k => x i ^ k) := by
  classical
  rw [e.prod_fintype _ (fun _ => pow_zero _), e.prod_fintype _ (fun _ => pow_zero _),
    e.sum_fintype _ (fun _ => rfl)]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

lemma homogeneous_eval₂_scaled_ring {R A : Type} [CommRing R] [CommRing A] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (d : ℕ) (hp : p.IsHomogeneous d)
    (f : R →+* A) (a : A) (z : Fin n → A) :
    MvPolynomial.eval₂ f (fun i => a * z i) p = a ^ d * MvPolynomial.eval₂ f z p := by
  classical
  conv_lhs => rw [MvPolynomial.eval₂_eq]
  conv_rhs => rw [MvPolynomial.eval₂_eq]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  change f (p.coeff e) * e.prod (fun i k => (a * z i) ^ k) =
    a ^ d * (f (p.coeff e) * e.prod (fun i k => z i ^ k))
  rw [finsupp_prod_scaled_ring]
  have hd := hp.degree_eq_sum_deg_support he
  change d = e.sum (fun _ k => k) at hd
  rw [← hd]
  ring
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma normalized_quadratic_integral_product_proof
    (K : Type) [Field K] (D : LaurentValuationData K) (n : ℕ)
    (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    (G : Fin n → MvPolynomial (Fin (n+1)) (AlgebraicLaurentField K))
    (hG : ∀ i, (G i).IsHomogeneous (d i))
    (hnoInf : ∀ z : Fin (n+1) → AlgebraicLaurentField K, z 0 = 0 →
      (∀ i, MvPolynomial.eval z (G i) = 0) → z = 0)
    (S : Finset (Fin n → AlgebraicLaurentField K))
    (hS : (S : Set _) = {x | ∀ i, MvPolynomial.eval (Fin.cons 1 x) (G i) = 0}) :
    ∃ (μ : (Fin n → AlgebraicLaurentField K) → ℕ)
      (Q : (Fin n → AlgebraicLaurentField K) → Fin (n+1) → D.ring)
      (c : AlgebraicLaurentField K), c ≠ 0 ∧ (∀ x ∈ S, 0 < μ x) ∧
      (∀ x, ∃ j, Q x j = 1) ∧
      (∀ x, ∃ a : AlgebraicLaurentField K, a ≠ 0 ∧
        ∀ j, (Q x j).val = a * ((Fin.cons 1 x : Fin (n+1) → AlgebraicLaurentField K) j)) ∧
      ∀ (A : Type) [CommRing A] [Algebra (AlgebraicLaurentField K) A]
        (H : MvPolynomial (Fin (n+1)) A), H.IsHomogeneous 2 →
        homogeneousResultant (Fin.lastCases 2 d)
          (Fin.lastCases H (fun i => MvPolynomial.map (algebraMap (AlgebraicLaurentField K) A) (G i))) =
          algebraMap (AlgebraicLaurentField K) A c * ∏ x ∈ S,
            (MvPolynomial.eval (fun j => algebraMap (AlgebraicLaurentField K) A (Q x j).val) H) ^ μ x := by
  classical
  obtain ⟨μ, c, hc, hμ, hProduct⟩ := characteristic_free_quadratic_product d hd G hG hnoInf S hS
  have hex (x : Fin n → AlgebraicLaurentField K) :
      ∃ (q : Fin (n+1) → D.ring) (a : AlgebraicLaurentField K), a ≠ 0 ∧
        (∀ j, (q j).val = a * ((Fin.cons 1 x : Fin (n+1) → AlgebraicLaurentField K) j)) ∧
        ∃ j, q j = 1 := by
    apply algebraic_laurent_projective_normalization D
    intro h
    have hh := congrFun h 0
    simpa only [Fin.cons_zero, Pi.zero_apply, one_ne_zero] using hh
  choose Q a ha hQ hUnit using hex
  let b : AlgebraicLaurentField K := ∏ x ∈ S, (a x ^ 2) ^ μ x
  have hb : b ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun x hx => pow_ne_zero _ (pow_ne_zero _ (ha x)))
  refine ⟨μ, Q, c / b, div_ne_zero hc hb, hμ, hUnit, ?_, ?_⟩
  · intro x
    exact ⟨a x, ha x, hQ x⟩
  · intro A instA instEA H hH
    let ι : AlgebraicLaurentField K →+* A := algebraMap (AlgebraicLaurentField K) A
    let F : (Fin n → AlgebraicLaurentField K) → A := fun x =>
      MvPolynomial.eval (fun j => ι ((Fin.cons 1 x : Fin (n+1) → AlgebraicLaurentField K) j)) H
    have hScale (x : Fin n → AlgebraicLaurentField K) :
        MvPolynomial.eval (fun j => ι (Q x j).val) H = ι (a x ^ 2) * F x := by
      have hPoint : (fun j => ι (Q x j).val) =
          fun j => ι (a x) * ι ((Fin.cons 1 x : Fin (n+1) → AlgebraicLaurentField K) j) := by
        funext j
        rw [hQ, map_mul]
      rw [hPoint]
      change MvPolynomial.eval₂ (RingHom.id A) _ H = _
      rw [homogeneous_eval₂_scaled_ring H 2 hH, MvPolynomial.eval₂_id, ← map_pow]
    have hAll : (∏ x ∈ S, (MvPolynomial.eval (fun j => ι (Q x j).val) H) ^ μ x) =
        ι b * ∏ x ∈ S, F x ^ μ x := by
      simp only [hScale, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
      rfl
    have hP := hProduct A H hH
    change _ = ι (c / b) * _
    rw [hAll, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hb]
    exact hP
end APSCounting893.Main
end Component_2

open APSCounting893.Main
set_option maxHeartbeats 100000
theorem solution
    (K : Type) [Field K] (D : LaurentValuationData K) (n : ℕ)
    (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    (G : Fin n → MvPolynomial (Fin (n+1)) (AlgebraicLaurentField K))
    (hG : ∀ i, (G i).IsHomogeneous (d i))
    (hnoInf : ∀ z : Fin (n+1) → AlgebraicLaurentField K, z 0 = 0 →
      (∀ i, MvPolynomial.eval z (G i) = 0) → z = 0)
    (S : Finset (Fin n → AlgebraicLaurentField K))
    (hS : (S : Set _) = {x | ∀ i, MvPolynomial.eval (Fin.cons 1 x) (G i) = 0}) :
    ∃ (μ : (Fin n → AlgebraicLaurentField K) → ℕ)
      (Q : (Fin n → AlgebraicLaurentField K) → Fin (n+1) → D.ring)
      (c : AlgebraicLaurentField K), c ≠ 0 ∧ (∀ x ∈ S, 0 < μ x) ∧
      (∀ x, ∃ j, Q x j = 1) ∧
      (∀ x, ∃ a : AlgebraicLaurentField K, a ≠ 0 ∧
        ∀ j, (Q x j).val = a * ((Fin.cons 1 x : Fin (n+1) → AlgebraicLaurentField K) j)) ∧
      ∀ (A : Type) [CommRing A] [Algebra (AlgebraicLaurentField K) A]
        (H : MvPolynomial (Fin (n+1)) A), H.IsHomogeneous 2 →
        homogeneousResultant (Fin.lastCases 2 d)
          (Fin.lastCases H (fun i => MvPolynomial.map (algebraMap (AlgebraicLaurentField K) A) (G i))) =
          algebraMap (AlgebraicLaurentField K) A c * ∏ x ∈ S,
            (MvPolynomial.eval (fun j => algebraMap (AlgebraicLaurentField K) A (Q x j).val) H) ^ μ x := by
  exact normalized_quadratic_integral_product_proof K D n d hd G hG hnoInf S hS

