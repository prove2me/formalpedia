-- Prove2me | solution 1 for APSCounting893.Main.algebraic_laurent_projective_limits_finite
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:12:56.334038+00:00
-- url     : https://prove2.me/submissions/b468728f-a4b3-410c-8821-95ae6a0df363

import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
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
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma eval_homogenize_monomial {R K : Type} [CommRing R] [Field K] {n : ℕ}
    (f : R →+* K) (z : Fin (n + 1) → K) (e : Fin n →₀ ℕ) (c : R) (d : ℕ) :
    MvPolynomial.eval₂ f z (MvPolynomial.monomial
      (Finsupp.single 0 (d - e.sum (fun _ k => k)) + e.mapDomain Fin.succ) c) =
    f c * z 0 ^ (d - e.sum (fun _ k => k)) * e.prod (fun i k => z i.succ ^ k) := by
  classical
  rw [MvPolynomial.eval₂_monomial]
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rw [Finsupp.prod_single_index (h := fun i k => z i ^ k) (pow_zero (z 0))]
  rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  ring

lemma finsupp_prod_scaled {K : Type} [Field K] {n : ℕ}
    (e : Fin n →₀ ℕ) (a : K) (x : Fin n → K) :
    e.prod (fun i k => (a * x i) ^ k) =
      a ^ e.sum (fun _ k => k) * e.prod (fun i k => x i ^ k) := by
  classical
  rw [e.prod_fintype _ (fun _ => pow_zero _), e.prod_fintype _ (fun _ => pow_zero _),
    e.sum_fintype _ (fun _ => rfl)]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

lemma eval_homogenize_scaled {R K : Type} [CommRing R] [Field K] {n : ℕ}
    (f : R →+* K) (p : MvPolynomial (Fin n) R) (d : ℕ) (hd : p.totalDegree ≤ d)
    (a : K) (x : Fin n → K) :
    MvPolynomial.eval₂ f (Fin.cases a (fun i => a * x i)) (homogenizeAll d p) =
      a ^ d * MvPolynomial.eval₂ f x p := by
  classical
  rw [homogenizeAll, MvPolynomial.eval₂_sum]
  conv_rhs => rw [MvPolynomial.eval₂_eq]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [eval_homogenize_monomial]
  simp only [Fin.cases_zero, Fin.cases_succ]
  rw [finsupp_prod_scaled]
  have hedeg : e.sum (fun _ k => k) ≤ d := (MvPolynomial.le_totalDegree he).trans hd
  have hpow : a ^ (d - e.sum (fun _ k => k)) * a ^ e.sum (fun _ k => k) = a ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hedeg]
  calc
    f (p.coeff e) * a ^ (d - e.sum (fun _ k => k)) *
        (a ^ e.sum (fun _ k => k) * e.prod (fun i k => x i ^ k)) =
      (a ^ (d - e.sum (fun _ k => k)) * a ^ e.sum (fun _ k => k)) *
        (f (p.coeff e) * e.prod (fun i k => x i ^ k)) := by ring
    _ = _ := by rw [hpow]; rfl

lemma eval_homogenize_dehomogenize {R K : Type} [CommRing R] [Field K] {n : ℕ}
    (f : R →+* K) (p : MvPolynomial (Fin n) R) (d : ℕ) (hd : p.totalDegree ≤ d)
    (z : Fin (n + 1) → K) (hz : z 0 ≠ 0) :
    MvPolynomial.eval₂ f z (homogenizeAll d p) =
      z 0 ^ d * MvPolynomial.eval₂ f (fun i => z i.succ / z 0) p := by
  have heq : Fin.cases (z 0) (fun i => z 0 * (z i.succ / z 0)) = z := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    simp [hz, mul_div_cancel₀, mul_comm]
  simpa only [heq] using eval_homogenize_scaled f p d hd (z 0) (fun i => z i.succ / z 0)

end APSCounting893.Main
end Component_1

section Component_2

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma projectiveRepresentative_rescaling {K : Type} [Field K] {n : ℕ}
    (z : Fin n → K) (hz : z ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ projectiveRepresentative z = a • z := by
  classical
  have hS : (Finset.univ.filter (fun i : Fin n => z i ≠ 0)).Nonempty := by
    by_contra h
    apply hz
    funext i
    by_contra hi
    exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let j := (Finset.univ.filter (fun i : Fin n => z i ≠ 0)).min' hS
  have hj : z j ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2
  refine ⟨(z j)⁻¹, inv_ne_zero hj, ?_⟩
  rw [projectiveRepresentative, dif_pos hS]
  funext i
  simp only [div_eq_mul_inv, Pi.smul_apply, smul_eq_mul]
  exact mul_comm _ _

lemma projectiveRepresentative_ne_zero {K : Type} [Field K] {n : ℕ}
    (z : Fin n → K) (hz : z ≠ 0) : projectiveRepresentative z ≠ 0 := by
  obtain ⟨a, ha, he⟩ := projectiveRepresentative_rescaling z hz
  rw [he]
  exact smul_ne_zero ha hz

lemma homogenizeAll_homogeneous {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (d : ℕ) (hd : p.totalDegree ≤ d) :
    (homogenizeAll d p).IsHomogeneous d := by
  classical
  apply MvPolynomial.IsHomogeneous.sum
  intro e he
  apply MvPolynomial.isHomogeneous_monomial
  rw [map_add, Finsupp.degree_single, Finsupp.degree_mapDomain, Finsupp.degree_eq_sum]
  have hsum : (∑ i : Fin n, e i) = e.sum (fun _ k => k) :=
    (e.sum_fintype (fun _ k => k) (fun _ => rfl)).symm
  rw [hsum]
  exact Nat.sub_add_cancel ((MvPolynomial.le_totalDegree he).trans hd)

lemma homogeneous_eval₂_scaled {R K : Type} [CommRing R] [Field K] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (d : ℕ) (hp : p.IsHomogeneous d)
    (f : R →+* K) (a : K) (z : Fin n → K) :
    MvPolynomial.eval₂ f (fun i => a * z i) p = a ^ d * MvPolynomial.eval₂ f z p := by
  classical
  conv_lhs => rw [MvPolynomial.eval₂_eq]
  conv_rhs => rw [MvPolynomial.eval₂_eq]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  change f (p.coeff e) * e.prod (fun i k => (a * z i) ^ k) =
    a ^ d * (f (p.coeff e) * e.prod (fun i k => z i ^ k))
  rw [finsupp_prod_scaled]
  have hd := hp.degree_eq_sum_deg_support he
  change d = e.sum (fun _ k => k) at hd
  rw [← hd]
  ring

lemma homogeneous_root_projectiveRepresentative {R K : Type} [CommRing R] [Field K] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (d : ℕ) (hp : p.IsHomogeneous d)
    (f : R →+* K) (z : Fin n → K) (hz : z ≠ 0) (hroot : MvPolynomial.eval₂ f z p = 0) :
    MvPolynomial.eval₂ f (projectiveRepresentative z) p = 0 := by
  obtain ⟨a, ha, he⟩ := projectiveRepresentative_rescaling z hz
  rw [he]
  change MvPolynomial.eval₂ f (fun i => a * z i) p = 0
  rw [homogeneous_eval₂_scaled p d hp f a z, hroot, mul_zero]

end APSCounting893.Main
end Component_2

section Component_3

set_option autoImplicit false
set_option maxHeartbeats 4000000
open scoped Pointwise
namespace APSCounting893.Main

lemma projectiveRepresentative_smul {K : Type} [Field K] {n : ℕ}
    (a : K) (ha : a ≠ 0) (v : Fin n → K) :
    projectiveRepresentative (a • v) = projectiveRepresentative v := by
  classical
  have hB : Finset.univ.filter (fun i => (a • v) i ≠ 0) = Finset.univ.filter (fun i => v i ≠ 0) := by
    ext i
    simp [ha]
  unfold projectiveRepresentative
  rw [hB]
  split_ifs with h
  · funext i
    change (a * v i) / (a * v ((Finset.univ.filter (fun j => v j ≠ 0)).min' h)) = _
    exact mul_div_mul_left _ _ ha
  · rfl

end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma algebraic_laurent_integral_value_zero_of_residue_ne_zero
    {K : Type} [Field K] (D : LaurentValuationData K) (x : D.ring)
    (hx : D.residue x ≠ 0) : D.valuation x.val = 0 := by
  have hn : ¬ 0 < D.valuation x.val := fun h => hx ((D.residue_positive x).mpr h)
  exact le_antisymm (le_of_not_gt hn) x.property

lemma algebraic_laurent_projective_residue_rescaling
    {K : Type} [Field K] (D : LaurentValuationData K) {n : ℕ}
    (q r : Fin n → D.ring)
    (hq : ∃ j, D.residue (q j) ≠ 0) (hr : ∃ j, D.residue (r j) ≠ 0)
    (a : AlgebraicLaurentField K) (hscale : ∀ i, (r i).val = a * (q i).val) :
    projectiveRepresentative (fun j => D.residue (r j)) =
      projectiveRepresentative (fun j => D.residue (q j)) := by
  classical
  obtain ⟨j, hj⟩ := hq
  have hvj := algebraic_laurent_integral_value_zero_of_residue_ne_zero D (q j) hj
  have ha : 0 ≤ D.valuation a := by
    have he := D.valuation.map_mul a (q j).val
    rw [← hscale j, hvj, add_zero] at he
    rw [← he]
    exact (r j).property
  let aR : D.ring := ⟨a, ha⟩
  have hri (i : Fin n) : r i = aR * q i := Subtype.ext (hscale i)
  have hCoeff (i : Fin n) : D.residue (r i) = D.residue aR * D.residue (q i) := by
    rw [hri, map_mul]
  have ha0 : D.residue aR ≠ 0 := by
    obtain ⟨k, hk⟩ := hr
    rw [hCoeff] at hk
    exact left_ne_zero_of_mul hk
  have heq : (fun i => D.residue (r i)) = D.residue aR • (fun i => D.residue (q i)) := by
    funext i
    exact hCoeff i
  rw [heq, projectiveRepresentative_smul _ ha0]
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main
lemma algebraic_laurent_projective_limits_finite_proof
    (K : Type) [Field K] (D : LaurentValuationData K)
    (n m : ℕ) (d : Fin m → ℕ)
    (G : Fin m → MvPolynomial (Fin (n+1)) (AlgebraicLaurentField K))
    (hG : ∀ i, (G i).IsHomogeneous (d i))
    (hnoInf : ∀ q : Fin (n+1) → AlgebraicLaurentField K, q 0 = 0 →
      (∀ i, MvPolynomial.eval q (G i) = 0) → q = 0)
    (S : Finset (Fin n → AlgebraicLaurentField K))
    (hS : (S : Set _) = {x | ∀ i, MvPolynomial.eval (Fin.cons 1 x) (G i) = 0}) :
    {z : Fin (n+1) → K | ∃ q : Fin (n+1) → D.ring,
      (∃ j, D.residue (q j) ≠ 0) ∧
      (∀ i, MvPolynomial.eval (fun j => (q j).val) (G i) = 0) ∧
      z = projectiveRepresentative (fun j => D.residue (q j))}.Finite := by
  classical
  have hex (x : S) : ∃ (q : Fin (n+1) → D.ring) (a : AlgebraicLaurentField K),
      a ≠ 0 ∧ (∀ j, (q j).val = a * ((Fin.cons 1 x.1 : Fin (n+1) → AlgebraicLaurentField K) j)) ∧ ∃ j, q j = 1 := by
    apply algebraic_laurent_projective_normalization D
    intro hh
    have h0 := congrFun hh 0
    simpa only [Fin.cons_zero, Pi.zero_apply, one_ne_zero] using h0
  choose Q a ha hQ hunit using hex
  apply (Set.finite_range (fun x : S => projectiveRepresentative (fun j => D.residue (Q x j)))).subset
  rintro z ⟨q, hq0, hroots, hz⟩
  have hqne : (fun j => (q j).val) ≠ 0 := by
    intro hh
    obtain ⟨j, hj⟩ := hq0
    have hqj : q j = 0 := Subtype.ext (congrFun hh j)
    exact hj (by rw [hqj, map_zero])
  have hqzero : (q 0).val ≠ 0 := by intro hh; exact hqne (hnoInf _ hh hroots)
  let y : Fin n → AlgebraicLaurentField K := fun j => (q 0).val⁻¹ * (q j.succ).val
  have hy : (Fin.cons 1 y : Fin (n+1) → AlgebraicLaurentField K) =
      (q 0).val⁻¹ • (fun j => (q j).val) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [Fin.cons_zero, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hqzero]
    · rfl
  have hyroot (i : Fin m) : MvPolynomial.eval (Fin.cons 1 y) (G i) = 0 := by
    rw [hy]
    change MvPolynomial.eval₂ (RingHom.id (AlgebraicLaurentField K))
      (fun j => (q 0).val⁻¹ * (q j).val) (G i) = 0
    rw [homogeneous_eval₂_scaled _ _ (hG i), MvPolynomial.eval₂_id, hroots i, mul_zero]
  have hyS : y ∈ S := by
    change y ∈ (S : Set _)
    rw [hS]
    exact hyroot
  let x : S := ⟨y, hyS⟩
  have hscale (j : Fin (n+1)) : (Q x j).val = (a x * (q 0).val⁻¹) * (q j).val := by
    rw [hQ]
    change a x * ((Fin.cons 1 y : Fin (n+1) → AlgebraicLaurentField K) j) = _
    rw [hy]
    change a x * ((q 0).val⁻¹ * (q j).val) = _
    exact (mul_assoc _ _ _).symm
  have hQres : ∃ j, D.residue (Q x j) ≠ 0 := by
    obtain ⟨j, hj⟩ := hunit x
    exact ⟨j, by rw [hj, map_one]; exact one_ne_zero⟩
  have he := algebraic_laurent_projective_residue_rescaling D q (Q x) hq0 hQres _ hscale
  exact ⟨x, he.trans hz.symm⟩
end APSCounting893.Main
end Component_5

open APSCounting893.Main
set_option maxHeartbeats 100000
theorem solution
    (K : Type) [Field K] (D : LaurentValuationData K)
    (n m : ℕ) (d : Fin m → ℕ)
    (G : Fin m → MvPolynomial (Fin (n+1)) (AlgebraicLaurentField K))
    (hG : ∀ i, (G i).IsHomogeneous (d i))
    (hnoInf : ∀ q : Fin (n+1) → AlgebraicLaurentField K, q 0 = 0 →
      (∀ i, MvPolynomial.eval q (G i) = 0) → q = 0)
    (S : Finset (Fin n → AlgebraicLaurentField K))
    (hS : (S : Set _) = {x | ∀ i, MvPolynomial.eval (Fin.cons 1 x) (G i) = 0}) :
    {z : Fin (n+1) → K | ∃ q : Fin (n+1) → D.ring,
      (∃ j, D.residue (q j) ≠ 0) ∧
      (∀ i, MvPolynomial.eval (fun j => (q j).val) (G i) = 0) ∧
      z = projectiveRepresentative (fun j => D.residue (q j))}.Finite := by
  exact algebraic_laurent_projective_limits_finite_proof K D n m d G hG hnoInf S hS

