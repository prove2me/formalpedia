-- Prove2me | solution 1 for AgnGaussTomo.proposition_3_9
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-08T21:42:44.830219+00:00
-- url     : https://prove2.me/submissions/6a605a2f-b66b-4d4a-9e2f-8d818b4290e5

import Mathlib
import Definitions.hex_bb.hex_df.Def_AgnGaussTomo_Kop
import Definitions.hex_5e.hex_05.Def_AgnGaussTomo_psi
import Theorems.hex_43.hex_3e.Thm_AgnGaussTomo_lemma_3_10
import Definitions.hex_63.hex_e9.Def_AgnGaussTomo_fobj
import Definitions.hex_4a.hex_90.Def_AgnGaussTomo_vacuum
import Theorems.hex_df.hex_d2.Thm_AgnGaussTomo_lemma_3_11
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist

/-!
The vacuum tangent is an isometry. The Bargmann expansion identifies this tangent
with the derivative of the normalized state. A nuclear expansion realizes each
density array as a bounded operator and bounds operator perturbations by twice
the trace distance. The bilinear Leibniz estimate controls the derivatives of
expectation values. Near the vacuum the reference infidelity is a squared norm
with isometric tangent, so its Hessian at the origin is twice the identity.
The mean value theorem propagates this estimate to the entire ball.
-/

open AgnGaussTomo
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped BigOperators

namespace VacuumTangent
noncomputable section
private abbrev Occ (n : ℕ) := Occupation (Fin n)
private lemma coord_sq (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [pow_two]

private noncomputable def kidx {n : ℕ} (i : Fin n) : Fin n →₀ ℕ := Finsupp.single i 1

private lemma photon_sum_single {n : ℕ} (i : Fin n) : ∑ j, kidx i j = 1 := by
  simp [kidx, Finsupp.single_apply]

private lemma photon_sum_pair {n : ℕ} (i j : Fin n) :
    ∑ l, (kidx i + kidx j) l = 2 := by
  simp [Finsupp.add_apply, Finset.sum_add_distrib, photon_sum_single]

private abbrev PairIdx (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}

private noncomputable def singles {n : ℕ} (i : Fin n) : Fin n → ℕ := kidx i

private noncomputable def pairs {n : ℕ} (p : PairIdx n) : Fin n → ℕ :=
  ⇑(kidx p.val.1 + kidx p.val.2)

private lemma singles_injective {n : ℕ} : Function.Injective (@singles n) := by
  intro i j h
  by_contra he
  have h' := congrFun h i
  simp [singles,kidx,he] at h'

private lemma pairs_injective {n : ℕ} : Function.Injective (@pairs n) := by
  rintro ⟨⟨i,j⟩,hij⟩ ⟨⟨k,l⟩,hkl⟩ h
  change i ≤ j at hij
  change k ≤ l at hkl
  have memleft : i=k ∨ i=l := by
    by_contra! he
    have h' := congrFun h i
    simp [pairs,kidx,Finsupp.single_apply,he.1,he.2] at h'
  have memright : k=i ∨ k=j := by
    by_contra! he
    have h' := congrFun h k
    simp [pairs,kidx,Finsupp.single_apply,he.1,he.2] at h'
    omega
  have hik : i=k := by rcases memleft with h|h <;> rcases memright with h'|h' <;> omega
  subst k
  have hjl : j=l := by
    by_contra hne
    have h' := congrFun h j
    simp [pairs,kidx,Finsupp.single_apply,hne] at h'
  subst l
  rfl

private def idx {n : ℕ} : (Fin n ⊕ PairIdx n) → Occ n := Sum.elim singles pairs

private lemma idx_inj {n : ℕ} : Function.Injective (@idx n) := by
  rintro (i|p) (j|q) h
  · exact congrArg Sum.inl (singles_injective h)
  · have e := congrArg (fun u : Occ n => ∑ k, u k) h
    change ∑ k, kidx i k = ∑ k, (kidx q.val.1 + kidx q.val.2) k at e
    rw [photon_sum_single, photon_sum_pair] at e
    omega
  · have e := congrArg (fun u : Occ n => ∑ k, u k) h
    change ∑ k, (kidx p.val.1 + kidx p.val.2) k = ∑ k, kidx j k at e
    rw [photon_sum_single, photon_sum_pair] at e
    omega
  · exact congrArg Sum.inr (pairs_injective h)

private def amp {n : ℕ} (h : Pspace n) (p : PairIdx n) : ℂ :=
  (h (Sum.inr (p,0)) : ℂ) + (h (Sum.inr (p,1)) : ℂ) * Complex.I

private def δ {n : ℕ} (v u : Occ n) : ℂ := if u = v then 1 else 0

private lemma create_δ {n : ℕ} (i : Fin n) (v u : Occ n) :
    create i (δ v) u = (Real.sqrt ((v i : ℝ)+1) : ℂ) * δ (v + singles i) u := by
  classical
  have es : ∀ j : Fin n, singles i j = if i=j then 1 else 0 := by
    intro j; simp [singles, kidx, Finsupp.single_apply]
  by_cases h : u = v + singles i
  · subst u
    have hi : (v + singles i) i = v i + 1 := by simp [es]
    have he : Function.update (v + singles i) i (v i) = v := by
      funext j
      by_cases hj : j=i
      · subst j; simp
      · simp [hj,es,Ne.symm hj,Function.update_of_ne]
    simp [create,δ,hi,he]
  · by_cases hi : 1 ≤ u i
    · have he : Function.update u i (u i-1) ≠ v := by
        intro e; apply h; funext j
        rw [← e]
        by_cases hj : j=i
        · subst j; simp [es]; omega
        · simp [hj,es, Ne.symm hj, Function.update_of_ne]
      simp [create,hi,δ,he,h]
    · simp [create,hi,δ,h]

private lemma first {n : ℕ} (i : Fin n) : create i (δ 0) = δ (singles i) := by
  ext u; simp [create_δ]

private lemma second {n : ℕ} (i j : Fin n) (u : Occ n) :
    create i (create j (δ 0)) u =
      ((if i=j then Real.sqrt 2 else 1 : ℝ) : ℂ) * δ (singles i + singles j) u := by
  rw [first, create_δ, add_comm (singles j)]
  congr 1
  by_cases he : i=j <;> simp [singles,kidx, *]
  norm_num

private def oriented {n : ℕ} (h : Pspace n) (u : Occ n) (i j : Fin n) : ℂ :=
  if e : i≤j then amp h ⟨(i,j), e⟩ * δ (singles i + singles j) u else 0

private lemma sym_pair {n : ℕ} (h : Pspace n) (u : Occ n) (i j : Fin n) :
    h.A i j * create i (create j (δ 0)) u = oriented h u i j + oriented h u j i := by
  rw [second]
  rcases lt_trichotomy i j with hl|rfl|hg
  · simp [oriented,hl.le,not_le.mpr hl,hl.ne,amp,Pspace.A]
  · have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)
    simp [oriented,Pspace.A,amp]
    linear_combination (norm := ring_nf) ((h (Sum.inr (⟨(i,i),le_rfl⟩,0)) : ℂ) + (h (Sum.inr (⟨(i,i),le_rfl⟩,1)) : ℂ)*Complex.I)*δ (singles i + singles i) u * hs
  · simp [oriented,hg.le,not_le.mpr hg,hg.ne',amp,Pspace.A,add_comm (singles i)]

private lemma oriented_sum {n : ℕ} (h : Pspace n) (u : Occ n) :
    ∑ i, ∑ j, oriented h u i j = ∑ p : PairIdx n, amp h p * δ (pairs p) u := by
  classical
  rw [← Fintype.sum_prod_type (fun p : Fin n × Fin n => oriented h u p.1 p.2)]
  let t : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 ≤ p.2)
  have ht (p : Fin n × Fin n) : p ∈ t ↔ p.1 ≤ p.2 := by simp [t]
  calc
    _ = ∑ p ∈ t, oriented h u p.1 p.2 := (Finset.sum_subset (Finset.subset_univ _) (by
      intro x _ hx; simp [oriented, (ht x).not.mp hx])).symm
    _ = ∑ p : PairIdx n, oriented h u p.val.1 p.val.2 := Finset.sum_subtype t ht _
    _ = _ := by apply Finset.sum_congr rfl; intro p _; simp only [oriented,dif_pos p.property]; rfl

private def weight {n : ℕ} (h : Pspace n) : Fin n ⊕ PairIdx n → ℂ := Sum.elim h.b (amp h)

private lemma expansion {n : ℕ} (h : Pspace n) (u : Occ n) :
    Kop h (δ 0) u = ∑ p, weight h p * δ (idx p) u := by
  unfold Kop
  simp_rw [sym_pair,Finset.sum_add_distrib,first]
  rw [Finset.sum_comm (f := fun i j => oriented h u j i),oriented_sum, Fintype.sum_sum_type]
  change _ + (1/2:ℂ) * (_+_) = _ + ∑ p, amp h p * δ (pairs p) u
  dsimp only [weight,idx,Sum.elim_inl]
  ring

private lemma tsum_delta {α β : Type} [Fintype α] [DecidableEq β] (j : α → β)
    (hj : Function.Injective j) (c : α → ℂ) :
    ∑' u, ‖∑ p, c p * (if u = j p then 1 else 0)‖ ^ 2 = ∑ p, ‖c p‖ ^ 2 := by
  classical
  let f (u : β) := ‖∑ p, c p * (if u = j p then 1 else 0)‖ ^ 2
  have zero_out (u : β) (hu : u ∉ Set.range j) : f u = 0 := by
    have hne (p) : u ≠ j p := fun e => hu ⟨p,e.symm⟩
    simp [f,hne]
  have at_idx (i : α) : f (j i) = ‖c i‖^2 := by
    simp [f,hj.eq_iff,mul_ite]
  change ∑' u, f u = _
  have hs : Function.support f ⊆ Set.range j := by
    intro u hu; by_contra hn; exact hu (zero_out u hn)
  rw [← hj.tsum_eq hs, tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => at_idx i

theorem vacuum_tangent_norm_sq {n : ℕ} (h : Pspace n) :
    ∑' u, ‖Kop h (fun v => if v=0 then 1 else 0) u‖ ^ 2 = ‖h‖ ^ 2 := by
  change ∑' u, ‖Kop h (δ 0) u‖ ^ 2 = _
  simp_rw [expansion]
  rw [show (∑' u, ‖∑ p, weight h p * δ (idx p) u‖ ^ 2) = ∑ p, ‖weight h p‖^2 from
    tsum_delta idx idx_inj (weight h), Fintype.sum_sum_type, EuclideanSpace.real_norm_sq_eq,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [weight,amp,Pspace.b,coord_sq,Fin.sum_univ_two]

end
end VacuumTangent

open Set Metric
open scoped InnerProductSpace

namespace AgnGaussTomo

/-- On a closed ball, a Hessian within one of twice the identity implies that
the minimizer is unique and lies within the norm of the gradient at the origin. -/
theorem unique_min_of_hessian_near_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    (f : E → ℝ) (R : ℝ) (hR : 0 < R)
    (hf : ∀ x ∈ closedBall (0 : E) R, DifferentiableAt ℝ f x)
    (hg : ∀ x ∈ closedBall (0 : E) R, DifferentiableAt ℝ (gradient f) x)
    (hH : ∀ x ∈ closedBall (0 : E) R,
      ‖fderiv ℝ (gradient f) x - (2 : ℝ) • ContinuousLinearMap.id ℝ E‖ ≤ 1)
    (hg0 : ‖gradient f 0‖ ≤ R/4) :
    ∃ x ∈ closedBall (0 : E) R, IsMinOn f (closedBall 0 R) x ∧
      (∀ y ∈ closedBall (0 : E) R, IsMinOn f (closedBall 0 R) y → y = x) ∧ ‖x‖ ≤ R/4 := by
  let s := closedBall (0 : E) R
  let g := gradient f
  have h0 : (0:E) ∈ s := Metric.mem_closedBall_self hR.le
  have hc : Convex ℝ s := convex_closedBall _ _
  have hderiv (x : E) (hx : x ∈ s) :
      HasFDerivAt (fun y => g y - (2:ℝ) • y)
        (fderiv ℝ g x - (2:ℝ) • ContinuousLinearMap.id ℝ E) x :=
    (hg x hx).hasFDerivAt.sub ((hasFDerivAt_id x).const_smul (2:ℝ))
  have hmono (x y : E) (hx : x ∈ s) (hy : y ∈ s) :
      ‖y-x‖^2 ≤ inner ℝ (g y - g x) (y-x) := by
    have hb := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x hx => (hderiv x hx).hasFDerivWithinAt) hH hx hy
    let v := y-x
    let r := g y - g x - (2:ℝ) • v
    have hr : ‖r‖ ≤ ‖v‖ := by
      have eq : r = (g y - (2:ℝ) • y) - (g x - (2:ℝ) • x) := by dsimp [r,v]; module
      simpa only [eq, one_mul] using hb
    have h := abs_real_inner_le_norm r v
    have lower := (abs_le.mp (h.trans (mul_le_mul_of_nonneg_right hr (norm_nonneg v)))).1
    change ‖v‖^2 ≤ inner ℝ (g y-g x) v
    simp only [r, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at lower
    rw [inner_sub_left]
    nlinarith only [lower]
  have hvari (x y : E) (hx : x ∈ s) (hy : y ∈ s) (hm : IsMinOn f s x) :
      0 ≤ inner ℝ (g x) (y - x) :=
    hm.localize.hasFDerivWithinAt_nonneg (hf x hx).hasGradientAt.hasFDerivAt.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset (hc.segment_subset hx hy))
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall (0:E) R).exists_isMinOn ⟨0,h0⟩
    (fun y hy => (hf y hy).continuousAt.continuousWithinAt)
  refine ⟨x,hx,hm,?_,?_⟩
  · intro y hy hmy
    have h1 := hvari x y hx hy hm
    have h2 := hvari y x hy hx hmy
    have h3 := hmono x y hx hy
    rw [show x-y = -(y-x) by abel, inner_neg_right] at h2
    rw [inner_sub_left] at h3
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [h1,h2,h3,sq_nonneg ‖y-x‖]))
  · have h1 := hvari x 0 hx h0 hm
    have h2 := hmono 0 x h0 hx
    simp only [zero_sub, inner_neg_right] at h1
    simp only [sub_zero, inner_sub_left] at h2
    have h3 := (abs_le.mp (abs_real_inner_le_norm (g 0) x)).1
    have bound : ‖x‖ ≤ ‖g 0‖ := by
      by_contra! h
      nlinarith [mul_pos (sub_pos.mpr h) ((norm_nonneg (g 0)).trans_lt h)]
    exact bound.trans hg0

end AgnGaussTomo

open AgnGaussTomo MvPolynomial
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped NNReal ENNReal BigOperators

/-!
The polynomial embedding sends a Bargmann monomial coefficient to its Fock coefficient
by multiplying by the square root of the multi-index factorial. In these coordinates,
multiplication by the linear-plus-quadratic exponent is exactly the creation operator
`Kop`. The finite-photon estimate controls every polarized power of that exponent.
-/
namespace BargmannDerivatives
noncomputable section
private abbrev Occ (n : ℕ) := Occupation (Fin n)
private abbrev Pol (n : ℕ) := MvPolynomial (Fin n) ℂ
private abbrev Fock (n : ℕ) := Hilbert (Occ n)

private def fac {n : ℕ} (u : Occ n) : ℝ := ∏ i, ((u i).factorial : ℝ)

private def coef {n : ℕ} (p : Pol n) (u : Occ n) : ℂ :=
  (Real.sqrt (fac u) : ℂ) * coeff (Finsupp.equivFunOnFinite.symm u) p

private lemma coef_mem {n : ℕ} (p : Pol n) : Memℓp (coef p) 2 := by
  classical
  apply Memℓp.of_exponent_ge (q := 0) _ (by norm_num)
  apply memℓp_zero
  apply (p.support.finite_toSet.image (fun a : Fin n →₀ ℕ => (⇑a : Occ n))).subset
  intro u hu
  refine ⟨Finsupp.equivFunOnFinite.symm u, ?_, rfl⟩
  apply MvPolynomial.mem_support_iff.mpr
  intro hc
  exact hu (by simp [coef,hc])

private def embed {n : ℕ} : Pol n →ₗ[ℝ] Fock n where
  toFun p := ⟨coef p, coef_mem p⟩
  map_add' p q := by ext u; change coef (p+q) u = coef p u + coef q u; simp [coef,mul_add]
  map_smul' r p := by
    ext u
    change coef (r • p) u = r • coef p u
    simp [coef,Complex.real_smul, mul_left_comm]

private lemma embed_apply {n : ℕ} (p : Pol n) (u : Occ n) : embed p u = coef p u := rfl

private lemma fac_lower {n : ℕ} (u : Occ n) (i : Fin n) (hu : 1 ≤ u i) :
    fac u = (u i : ℝ) * fac (Function.update u i (u i-1)) := by
  classical
  have h (j : Fin n) : ((Function.update u i (u i-1) j).factorial : ℝ) =
      Function.update (fun j => ((u j).factorial : ℝ)) i ((u i-1).factorial : ℝ) j := by
    by_cases hj : j=i <;> simp [hj]
  unfold fac
  simp_rw [h]
  rw [Finset.prod_update_of_mem (Finset.mem_univ _), Finset.sdiff_singleton_eq_erase,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have e : (u i).factorial = u i * (u i-1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel hu]
    rw [Nat.factorial_succ, Nat.sub_add_cancel hu]
  push_cast [e]
  ring

private lemma embed_X {n : ℕ} (p : Pol n) (i : Fin n) (u : Occ n) :
    embed (X i * p) u = create i (embed p) u := by
  classical
  let a := Finsupp.equivFunOnFinite.symm u
  have he : i ∈ a.support ↔ 1 ≤ u i := by
    simp only [Finsupp.mem_support_iff]
    change u i ≠ 0 ↔ _
    omega
  change (Real.sqrt (fac u) : ℂ) * coeff a (X i*p) = _
  rw [coeff_X_mul']
  by_cases hu : 1 ≤ u i
  · rw [if_pos (he.mpr hu), create, if_pos hu]
    have hidx : a - Finsupp.single i 1 =
        Finsupp.equivFunOnFinite.symm (Function.update u i (u i-1)) := by
      ext j
      by_cases e : j=i <;> simp [a,e,Function.update_of_ne]
    rw [hidx, embed_apply, coef, fac_lower u i hu, Real.sqrt_mul (Nat.cast_nonneg _)]
    push_cast
    ring
  · simp [hu, create, he.not.mpr hu]

private def poly {n : ℕ} (θ : Pspace n) : Pol n :=
  ∑ i, C (θ.b i) * X i + C (1/2 : ℂ) * ∑ i, ∑ j, C (θ.A i j) * X i * X j

private lemma b_add {n : ℕ} (x y : Pspace n) (i : Fin n) :
    (x+y).b i = x.b i + y.b i := by simp [Pspace.b]; ring

private lemma A_add {n : ℕ} (x y : Pspace n) (i j : Fin n) :
    (x+y).A i j = x.A i j + y.A i j := by simp [Pspace.A]; ring

private lemma b_smul {n : ℕ} (r : ℝ) (x : Pspace n) (i : Fin n) :
    (r • x).b i = (r : ℂ) * x.b i := by simp [Pspace.b]; ring

private lemma A_smul {n : ℕ} (r : ℝ) (x : Pspace n) (i j : Fin n) :
    (r • x).A i j = (r : ℂ) * x.A i j := by simp [Pspace.A]; ring

private def polyMap (n : ℕ) : Pspace n →ₗ[ℝ] Pol n where
  toFun := poly
  map_add' x y := by
    simp only [poly, b_add,A_add,map_add,add_mul, Finset.sum_add_distrib,mul_add]
    ring
  map_smul' r x := by
    change poly (r • x) = (r:ℝ) • poly x
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℝ ℂ (Pol n)]
    change poly (r • x) = C (r : ℂ) * poly x
    simp only [poly, b_smul, A_smul, map_mul, mul_assoc, ← Finset.mul_sum]
    ring

private lemma embed_Cmul {n : ℕ} (a : ℂ) (p : Pol n) (u : Occ n) :
    embed (C a * p) u = a * embed p u := by
  simp only [embed_apply, coef, coeff_C_mul]
  ring

private lemma embed_poly_mul {n : ℕ} (θ : Pspace n) (p : Pol n) :
    ⇑(embed (poly θ * p)) = Kop θ (embed p) := by
  funext u
  simp only [poly,add_mul, Finset.sum_mul, mul_assoc, map_add, map_sum, lp.coeFn_add,
    Pi.add_apply, lp.coeFn_sum, Finset.sum_apply, embed_Cmul, embed_X, Kop]
  have he (j : Fin n) : ⇑(embed (X j * p)) = create j (embed p) := funext (embed_X p j)
  simp_rw [he]

private def words (n k : ℕ) : MultilinearMap ℝ (fun _ : Fin k => Pspace n) (Fock n) :=
  embed.compMultilinearMap ((MultilinearMap.mkPiAlgebra ℝ (Fin k) (Pol n)).compLinearMap
    (fun _ => polyMap n))

@[simp] private lemma words_val {n k : ℕ} (h : Fin k → Pspace n) :
    words n k h = embed (∏ i, poly (h i)) := rfl

private lemma words_cons {n k : ℕ} (h : Fin (k+1) → Pspace n) :
    ⇑(words n (k+1) h) = Kop (h 0) (words n k (Fin.tail h)) := by
  rw [words_val, Fin.prod_univ_succ, embed_poly_mul, words_val]
  rfl

private lemma fock_norm_sq {n : ℕ} (f : Fock n) : ‖f‖ ^ 2 = ∑' u, ‖f u‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p:=2) (by norm_num) f

private lemma fock_norm {n : ℕ} (f : Fock n) : ‖f‖ = Real.sqrt (∑' u, ‖f u‖ ^ 2) := by
  rw [← fock_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private lemma embed_one {n : ℕ} (u : Occ n) :
    embed (1 : Pol n) u = if u = 0 then 1 else 0 := by
  classical
  have h : (Finsupp.equivFunOnFinite.symm u = 0) ↔ u = 0 := by
    constructor
    · intro he
      funext i
      exact DFunLike.congr_fun he i
    · rintro rfl
      ext i
      rfl
  by_cases he : u=0
  · subst u
    simp [embed_apply, coef, fac, h.mpr rfl]
  · simp [embed_apply, coef, coeff_one, he, Ne.symm (h.not.mpr he)]

private lemma create_ne {n : ℕ} (f : Occ n → ℂ) (i : Fin n) (u : Occ n) (h : create i f u ≠ 0) :
    ∃ v : Occ n, f v ≠ 0 ∧ (∑ j, u j) = (∑ j, v j) + 1 := by
  by_cases hi : 1 ≤ u i
  · refine ⟨Function.update u i (u i-1), ?_, ?_⟩
    · intro he
      exact h (by simp [create, hi, he])
    · rw [Finset.sum_update_of_mem (Finset.mem_univ _), Finset.sdiff_singleton_eq_erase]
      have e := Finset.sum_erase_add Finset.univ u (Finset.mem_univ i)
      omega
  · exact (h (by simp [create, hi])).elim

/-- A term of degree k in the parameters contains k to 2k photons. -/
private lemma word_band {n : ℕ} (k : ℕ) (h : Fin k → Pspace n) (u : Occ n)
    (hu : words n k h u ≠ 0) : k ≤ ∑ j, u j ∧ ∑ j, u j ≤ 2*k := by
  classical
  induction k generalizing u with
  | zero =>
    have e : u=0 := by
      by_contra ne
      exact hu (by simp [words_val, embed_one, ne])
    simp [e]
  | succ k ih =>
    let f := words n k (Fin.tail h)
    have hrow : Kop (h 0) f u ≠ 0 := by
      rw [← words_cons] 
      exact hu
    by_cases hl : ∀ i, create i f u = 0
    · by_cases hq : ∀ i j, create i (create j f) u = 0
      · exact (hrow (by simp [Kop, hl, hq])).elim
      · push Not at hq
        obtain ⟨i,j,hij⟩ := hq
        obtain ⟨v,hv,ev⟩ := create_ne _ i u hij
        obtain ⟨w,hw,ew⟩ := create_ne _ j v hv
        have := ih (Fin.tail h) w hw
        omega
    · push Not at hl
      obtain ⟨i,hi⟩ := hl
      obtain ⟨v,hv,ev⟩ := create_ne _ i u hi
      have := ih (Fin.tail h) v hv
      omega

private lemma word_low {n k : ℕ} (h : Fin k → Pspace n) : LowPhoton (2*k) (words n k h) := by
  intro u hu
  by_contra hne
  exact (not_lt_of_ge (word_band k h u hne).2) hu

private lemma word_bound {n : ℕ} (k : ℕ) (h : Fin k → Pspace n) :
    ‖words n k h‖ ≤ 4^k * k.factorial * ∏ i, ‖h i‖ := by
  classical
  induction k with
  | zero =>
    rw [fock_norm]
    simp [words_val, embed_one, apply_ite]
  | succ k ih =>
    have hstep := AgnGaussTomo.lemma_3_10 n (h 0) (2*k) (words n k (Fin.tail h))
      (word_low (Fin.tail h))
    rw [← words_cons, ← fock_norm, ← fock_norm] at hstep
    calc
      _ ≤ _ := hstep
      _ ≤ 2*((2*k:ℕ)+2 : ℝ)*‖h 0‖*(4^k * k.factorial * ∏ i, ‖Fin.tail h i‖) := by
        gcongr
        exact ih _
      _ = _ := by rw [Nat.factorial_succ, Fin.prod_univ_succ, pow_succ]; push_cast; dsimp [Fin.tail]; ring

/-- Multilinear Taylor coefficients of the unnormalized Fock vector. -/
noncomputable def rawSeries (n : ℕ) : FormalMultilinearSeries ℝ (Pspace n) (Fock n) :=
  fun k => ((k.factorial : ℝ)⁻¹) •
    (words n k).mkContinuous (4^k * k.factorial) (word_bound k)

theorem rawSeries_bound (n k : ℕ) : ‖rawSeries n k‖ ≤ 4^k := by
  rw [rawSeries, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (k.factorial : ℝ)⁻¹ * (4^k * k.factorial) := by
      gcongr
      apply MultilinearMap.mkContinuous_norm_le
      positivity
    _ = _ := by field_simp

private lemma raw_radius (n : ℕ) : (↑(1/4 : ℝ≥0) : ℝ≥0∞) ≤ (rawSeries n).radius := by
  apply FormalMultilinearSeries.le_radius_of_bound _ 1
  intro k
  calc
    _ ≤ (4:ℝ)^k * ((1/4 : ℝ≥0):ℝ)^k := by gcongr; exact rawSeries_bound n k
    _ = _ := by rw [← mul_pow]; norm_num

private lemma inside {n : ℕ} (x : Pspace n) (hx : ‖x‖ < 1/4) :
    x ∈ Metric.eball (0 : Pspace n) (rawSeries n).radius := by
  apply lt_of_lt_of_le _ (raw_radius n)
  rw [edist_dist, dist_zero_right]
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)]
  exact_mod_cast hx

private def raw {n : ℕ} (x : Pspace n) : Fock n := (rawSeries n).sum x

private lemma raw_coords {n : ℕ} (x : Pspace n) (hx : ‖x‖ < 1/4) (u : Occ n) :
    raw x u = Phi x u := by
  classical
  have h := (rawSeries n).hasSum (inside x hx)
  have e := (lp.evalCLM ℝ (fun _ : Occ n => ℂ) 2 u).hasSum h
  change HasSum (fun k => rawSeries n k (fun _ => x) u) (raw x u) at e
  rw [← e.tsum_eq, tsum_eq_sum (s := Finset.range (∑ i, u i + 1))]
  · unfold Phi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    change ((k.factorial : ℝ)⁻¹) • (embed (∏ _ : Fin k, poly x) u) = _
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, embed_apply, coef,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, fac, poly]
    ring
  · intro k hk
    have hlt : (∑ i, u i) < k := by simpa [Finset.mem_range] using hk
    have hw : words n k (fun _ => x) u = 0 := by
      by_contra hne
      exact (not_lt_of_ge (word_band k _ u hne).1) hlt
    change (k.factorial : ℝ)⁻¹ • (words n k (fun _ => x) u) = 0
    rw [hw, smul_zero]

private lemma raw_ne {n : ℕ} (x : Pspace n) (hx : ‖x‖ < 1/4) : raw x ≠ 0 := by
  intro he
  have h := raw_coords x hx 0
  rw [he] at h
  have h0 : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by ext; rfl
  simp [Phi, h0] at h

private lemma raw_analytic {n : ℕ} (x : Pspace n) (hx : ‖x‖ < 1/4) :
    AnalyticAt ℝ raw x :=
  ((rawSeries n).hasFPowerSeriesOnBall (lt_of_lt_of_le (by norm_num) (raw_radius n))).analyticAt_of_mem
    (inside x hx)

private lemma psi_normalized {n : ℕ} (x : Pspace n) (hx : ‖x‖ < 1/4) :
    psi x = ‖raw x‖⁻¹ • raw x := by
  classical
  let v := raw x
  have hsq : (∑' u, ‖Phi x u‖^2) = ‖v‖^2 := by simp_rw [← raw_coords x hx]; exact (fock_norm_sq _).symm
  have hscale : (∑' u, ‖Phi x u‖ ^ 2) ^ (-(1/2 : ℝ)) = ‖v‖⁻¹ := by
    rw [hsq,Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  have eqc : (fun u => ((‖v‖⁻¹ : ℝ) : ℂ) * Phi x u) = ⇑(‖v‖⁻¹ • v) := by
    funext u
    rw [← raw_coords x hx]
    rfl
  let w : Occ n → ℂ := fun u => (((∑' z, ‖Phi x z‖^2)^(-(1/2 : ℝ)) : ℝ) : ℂ) * Phi x u
  have hw : w = ⇑(‖v‖⁻¹ • v) := by simpa only [w, hscale] using eqc
  have hm : Memℓp w 2 := hw ▸ lp.memℓp _
  change (if h : Memℓp w 2 then ⟨w, h⟩ else 0 : Fock n) = _
  rw [dif_pos hm]
  exact Subtype.ext hw

/-- The normalized vectors have unit Fock norm near the vacuum. -/
theorem psi_norm_near {n : ℕ} (x : Pspace n) (hx : ‖x‖ < 1 / 4) : ‖psi x‖ = 1 := by
  rw [psi_normalized x hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (raw_ne x hx))]

private lemma at_zero (n : ℕ) : HasFPowerSeriesAt raw (rawSeries n) 0 :=
  ((rawSeries n).hasFPowerSeriesOnBall (lt_of_lt_of_le (by norm_num) (raw_radius n))).hasFPowerSeriesAt

private lemma raw_zero (n : ℕ) : raw (0 : Pspace n) = lp.single 2 0 1 := by
  rw [← (at_zero n).coeff_zero (fun _ => 0)]
  ext u
  change ((((0:ℕ).factorial : ℝ)⁻¹) • words n 0 (fun _ => 0)) u = _
  rw [show (↑(0:ℕ).factorial : ℝ) = 1 by norm_num, inv_one, one_smul, words_val]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, embed_one]
  by_cases hu : u = 0 <;> simp [hu, lp.single_apply]

theorem psi_zero (n : ℕ) : psi (0 : Pspace n) = lp.single 2 0 1 := by
  rw [psi_normalized _ (by norm_num), raw_zero]
  simp

private lemma raw_norm_lower {n : ℕ} (x : Pspace n) (hx : ‖x‖ < 1/4) : 1 ≤ ‖raw x‖ := by
  have h0 : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by ext; rfl
  have hc := lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0) (raw x) 0
  simpa [raw_coords x hx, Phi, h0] using hc

private lemma fderiv_psi_zero (n : ℕ) :
    fderiv ℝ (psi (n := n)) 0 = fderiv ℝ (raw (n := n)) 0 := by
  let c (x : Pspace n) := ‖raw x‖⁻¹
  have hnorm : ‖raw (0 : Pspace n)‖ = 1 := by rw [raw_zero]; simp
  have hr := (at_zero n).differentiableAt
  have hc : DifferentiableAt ℝ c 0 := (hr.norm ℂ (raw_ne _ (by norm_num))).inv (by simp [hnorm])
  have he : psi (n:=n) =ᶠ[nhds 0] (fun y => c y • raw y) := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const
      (by norm_num : ‖(0 : Pspace n)‖ < (1:ℝ)/4)] with y hy
    exact psi_normalized y hy
  have hm : IsLocalMax c 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const
      (by norm_num : ‖(0 : Pspace n)‖ < (1:ℝ)/4)] with y hy
    change ‖raw y‖⁻¹ ≤ ‖raw (0 : Pspace n)‖⁻¹
    rw [hnorm, inv_one]
    exact inv_le_one_of_one_le₀ (raw_norm_lower y hy)
  rw [he.fderiv_eq]
  change fderiv ℝ (c • (raw : Pspace n → Fock n)) 0 = _
  rw [fderiv_smul hc hr, hm.fderiv_eq_zero]
  simp [c, hnorm]

/-- The vacuum tangent is created by the linear-plus-quadratic creation operator. -/
theorem fderiv_psi_zero_apply {n : ℕ} (h : Pspace n) (u : Occ n) :
    fderiv ℝ (psi (n:=n)) 0 h u = Kop h (lp.single 2 (0 : Occ n) 1 : Fock n) u := by
  rw [fderiv_psi_zero, (at_zero n).fderiv_eq]
  change ((((1:ℕ).factorial : ℝ)⁻¹) • words n 1 (fun _ => h)) u = _
  rw [show (↑(1:ℕ).factorial : ℝ) = 1 by norm_num, inv_one, one_smul, words_val]
  rw [Fin.prod_univ_one]
  have he : embed (1 : Pol n) = (lp.single 2 0 1 : Fock n) := by
    ext i
    rw [embed_one]
    by_cases hi : i = 0 <;> simp [hi, lp.single_apply]
  rw [← he, ← embed_poly_mul]
  simp

end
end BargmannDerivatives

open AgnGaussTomo
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State NuclearExpansion traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal ComplexOrder BigOperators
namespace NearVacuumGeometry
noncomputable section
/-- The bounded operator of a nuclear expansion. -/
private def nuclearOp {I : Type} {X : Matrix I I ℂ} (e : NuclearExpansion X) :
    Hilbert I →L[ℂ] Hilbert I :=
  ∑' k, InnerProductSpace.rankOne ℂ (e.left k) (e.right k)

private lemma nuclear_summable {I : Type} {X : Matrix I I ℂ} (e : NuclearExpansion X) :
    Summable (fun k => ‖InnerProductSpace.rankOne ℂ (e.left k) (e.right k)‖) := by
  simpa using e.summable

private lemma basis_coeff {I : Type} [DecidableEq I] {X : Matrix I I ℂ}
    (e : NuclearExpansion X) (i j : I) :
    nuclearOp e (lp.single 2 j (1 : ℂ)) i = X i j := by
  let T := (lp.evalCLM ℂ (fun _ : I => ℂ) 2 i).comp
    (ContinuousLinearMap.apply ℂ (Hilbert I) (lp.single 2 j (1 : ℂ) : Hilbert I))
  have h := T.map_tsum (nuclear_summable e).of_norm
  change nuclearOp e (lp.single 2 j (1:ℂ)) i =
    ∑' k, (InnerProductSpace.rankOne ℂ (e.left k) (e.right k) (lp.single 2 j (1:ℂ))) i at h
  rw [h, e.coefficients]
  apply tsum_congr
  intro k
  simp [lp.inner_single_right, RCLike.inner_apply, mul_comm]

private lemma rows_of_basis {I : Type} [DecidableEq I] {X : Matrix I I ℂ}
    (F : Hilbert I →L[ℂ] Hilbert I) (mat : ∀ i j, F (lp.single 2 j 1) i = X i j)
    (v : Hilbert I) (i : I) : HasSum (fun j => X i j * v j) (F v i) := by
  let T := (lp.evalCLM ℂ (fun _ : I => ℂ) 2 i).comp F
  have h := (lp.hasSum_single (by norm_num : (2:ℝ≥0∞) ≠ ⊤) v).mapL T
  suffices he : (fun j => X i j * v j) = (fun j => T (lp.single 2 j (v j))) by
    rw [he]
    exact h
  funext j
  have hs : lp.single 2 j (v j) = (v j) • (lp.single 2 j 1 : Hilbert I) := by
    rw [← lp.single_smul]; simp
  simp only [hs, T, ContinuousLinearMap.comp_apply, map_smul]
  change X i j * v j = v j * F (lp.single 2 j 1) i
  rw [mat, mul_comm]

/-- The density operator associated with its coefficients in the Fock basis. -/
def stateOp {I : Type} (ρ : State I) : Hilbert I →L[ℂ] Hilbert I :=
  nuclearOp ρ.density.1.some

theorem stateOp_rows {I : Type} [DecidableEq I] (ρ : State I) (v : Hilbert I) (i : I) :
    HasSum (fun j => ρ.coefficients i j * v j) (stateOp ρ v i) :=
  rows_of_basis _ (basis_coeff _) _ _

theorem fobj_eq_inner {n : ℕ} (ρ : State (Occupation (Fin n))) (θ : Pspace n) :
    fobj ρ.coefficients θ = 1 - (inner ℂ (psi θ) (stateOp ρ (psi θ))).re := by
  rw [fobj, lp.inner_eq_tsum]
  congr 2
  apply tsum_congr
  intro i
  have h := (stateOp_rows ρ (psi θ) i).mul_left (star ((psi θ) i))
  simpa [RCLike.inner_apply,mul_assoc,mul_comm,mul_left_comm] using h.tsum_eq



theorem stateOp_symmetric {I : Type} [DecidableEq I] (ρ : State I) :
    (stateOp ρ).toLinearMap.IsSymmetric := by
  classical
  apply (LinearMap.isSymmetric_iff_inner_map_self_real _).mpr
  intro v
  have hc : IsClosed {w : Hilbert I | (inner ℂ w (stateOp ρ w)).im = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have hr : (inner ℂ v (stateOp ρ v)).im = 0 := by
    apply hc.mem_of_tendsto (lp.hasSum_single (by norm_num : (2:ℝ≥0∞) ≠ ⊤) v)
    apply Filter.Eventually.of_forall
    intro s
    change (inner ℂ (∑ i ∈ s, lp.single 2 i (v i))
      (stateOp ρ (∑ i ∈ s, lp.single 2 i (v i)))).im = 0
    have hs (i : I) : lp.single 2 i (v i) = (v i) • (lp.single 2 i 1 : Hilbert I) := by
      rw [← lp.single_smul]; simp
    have he (i j : I) : inner ℂ (lp.single 2 i (v i) : Hilbert I)
        (stateOp ρ (lp.single 2 j (v j))) = star (v i) * ρ.coefficients i j * v j := by
      rw [hs j, map_smul, inner_smul_right, lp.inner_single_left]
      change v j * (stateOp ρ (lp.single 2 j 1) i * star (v i)) = _
      rw [show stateOp ρ (lp.single 2 j 1) i = _ from basis_coeff _ i j]
      ring
    simp_rw [map_sum, sum_inner, inner_sum, he]
    exact (ρ.density.2.1 s v).1
  change (starRingEnd ℂ) (inner ℂ (stateOp ρ v) v) = inner ℂ (stateOp ρ v) v
  rw [← inner_conj_symm (stateOp ρ v) v, Complex.conj_conj, Complex.conj_eq_iff_im.mpr hr]


private lemma psi_differentiable {n : ℕ} (θ : Pspace n) (hθ : ‖θ‖ ≤ 1/8) :
    DifferentiableAt ℝ psi θ := by
  obtain ⟨_,h⟩ := AgnGaussTomo.lemma_3_11
  exact ((h n 1 (by decide) θ hθ).1).differentiableAt (by norm_num)

theorem contDiffAt_fobj {n : ℕ} (ρ : State (Occupation (Fin n))) (θ : Pspace n)
    (hθ : ‖θ‖ ≤ 1/8) (k : ℕ) : ContDiffAt ℝ k (fobj ρ.coefficients) θ := by
  obtain ⟨_,h⟩ := AgnGaussTomo.lemma_3_11
  have hp : ContDiffAt ℝ k psi θ := ((h n (k+1) (by omega) θ hθ).1).of_le (by norm_cast; omega)
  rw [show fobj ρ.coefficients = _ from funext (fobj_eq_inner ρ)]
  apply contDiffAt_const.sub
  exact Complex.reCLM.contDiff.contDiffAt.comp θ (hp.inner ℂ (((stateOp ρ).restrictScalars ℝ).contDiff.contDiffAt.comp θ hp))

theorem fderiv_fobj_apply {n : ℕ} (ρ : State (Occupation (Fin n))) (θ h : Pspace n)
    (hθ : ‖θ‖ ≤ 1/8) : fderiv ℝ (fobj ρ.coefficients) θ h =
      -2 * (inner ℂ (fderiv ℝ psi θ h) (stateOp ρ (psi θ))).re := by
  let F := (stateOp ρ).restrictScalars ℝ
  have hp := (psi_differentiable θ hθ).hasFDerivAt
  have hin := hp.inner ℂ (F.hasFDerivAt.comp θ hp)
  have hh := (hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) θ).sub (Complex.reCLM.hasFDerivAt.comp θ hin)
  rw [show fobj ρ.coefficients = _ from funext (fobj_eq_inner ρ)]
  change HasFDerivAt (fun x => 1 - (inner ℂ (psi x) (stateOp ρ (psi x))).re) _ θ at hh
  rw [hh.fderiv]
  change 0 - (inner ℂ (psi θ) (stateOp ρ (fderiv ℝ psi θ h)) +
    inner ℂ (fderiv ℝ psi θ h) (stateOp ρ (psi θ))).re = _
  have he := stateOp_symmetric ρ (psi θ) (fderiv ℝ psi θ h)
  change inner ℂ (stateOp ρ (psi θ)) (fderiv ℝ psi θ h) =
    inner ℂ (psi θ) (stateOp ρ (fderiv ℝ psi θ h)) at he
  have hr : (inner ℂ (stateOp ρ (psi θ)) (fderiv ℝ psi θ h)).re =
      (inner ℂ (fderiv ℝ psi θ h) (stateOp ρ (psi θ))).re := inner_re_symm (𝕜 := ℂ) _ _
  rw [← he, Complex.add_re, hr]
  ring


theorem fderiv_fobj_vacuum {n : ℕ} (ρ : State (Occupation (Fin n))) (h : Pspace n) :
    fderiv ℝ (fobj ρ.coefficients) 0 h =
      -2 * (inner ℂ (fderiv ℝ psi 0 h) (stateOp ρ (lp.single 2 0 1))).re := by
  simpa only [BargmannDerivatives.psi_zero] using fderiv_fobj_apply ρ 0 h (by norm_num)

private def obs {I : Type} (F : Hilbert I →L[ℂ] Hilbert I) :
    Hilbert I →L[ℝ] Hilbert I →L[ℝ] ℝ :=
  (innerSL ℝ (E := Hilbert I)).bilinearComp (ContinuousLinearMap.id ℝ _) (F.restrictScalars ℝ)

private lemma obs_norm {I : Type} (F : Hilbert I →L[ℂ] Hilbert I) : ‖obs F‖ ≤ ‖F‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro w
  change ‖inner ℝ v (F w)‖ ≤ _
  calc
    _ ≤ ‖v‖ * ‖F w‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖F‖ * ‖w‖) := by gcongr; exact F.le_opNorm _
    _ = _ := by ring

private lemma obs_apply {I : Type} (F : Hilbert I →L[ℂ] Hilbert I) (v w : Hilbert I) :
    obs F v w = (inner ℂ v (F w)).re := by
  change inner ℝ v (F w) = (inner ℂ v (F w)).re
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner _ _)]
  apply tsum_congr
  intro i
  rfl

private def expectation {n : ℕ} (F : Hilbert (Occupation (Fin n)) →L[ℂ] Hilbert (Occupation (Fin n)))
    (θ : Pspace n) : ℝ := obs F (psi θ) (psi θ)


/-- Dimension-free bounds for the first three derivatives, and in fact all orders,
of an expectation. The constants depend only on the universal Bargmann derivative bound. -/
private lemma expectation_bounds
    (hnorm : ∀ {n : ℕ} (x : Pspace n), ‖x‖ < 1/4 → ‖psi x‖ = 1) :
    ∃ K : ℕ → ℝ, (∀ k, 0 ≤ K k) ∧ ∀ {n : ℕ}
      (F : Hilbert (Occupation (Fin n)) →L[ℂ] Hilbert (Occupation (Fin n)))
      (x : Pspace n), ‖x‖ < 1/8 → ∀ k : ℕ, ‖iteratedFDeriv ℝ k (expectation F) x‖ ≤ ‖F‖ * K k := by
  obtain ⟨C,hC⟩ := AgnGaussTomo.lemma_3_11
  let M (k : ℕ) : ℝ := |C|^k * k.factorial
  have hm (k : ℕ) : 0 ≤ M k := by dsimp [M]; positivity
  have hp {n : ℕ} (x : Pspace n) (hx : ‖x‖ < 1/8) (k : ℕ) :
      ‖iteratedFDeriv ℝ k psi x‖ ≤ M k := by
    cases k with
    | zero => simp [norm_iteratedFDeriv_zero, hnorm x (by linarith), M]
    | succ k =>
      apply ContinuousMultilinearMap.opNorm_le_bound (hm _)
      intro v
      refine ((hC n _ (by omega) x hx.le).2 v).trans ?_
      change C^(k+1) * (k+1).factorial * ∏ i, ‖v i‖ ≤ |C|^(k+1) * (k+1).factorial * ∏ i, ‖v i‖
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← abs_pow]
      exact le_abs_self _
  let K (k : ℕ) : ℝ := ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * M i * M (k-i)
  have hk (k : ℕ) : 0 ≤ K k := Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity) (hm _)) (hm _)
  refine ⟨K,hk,?_⟩
  intro n F x hx k
  let s := Metric.ball (0 : Pspace n) (1/8)
  have hs : IsOpen s := Metric.isOpen_ball
  have hx' : x ∈ s := by simpa [s, Metric.mem_ball, dist_zero_right] using hx
  have hsmo : ContDiffOn ℝ k (psi (n:=n)) s := by
    intro y hy
    have hy' : ‖y‖ < 1/8 := by simpa [s, Metric.mem_ball, dist_zero_right] using hy
    exact (((hC n (k+1) (by omega) y hy'.le).1).of_le (by norm_cast; omega)).contDiffWithinAt
  have b := (obs F).norm_iteratedFDerivWithin_le_of_bilinear hsmo hsmo hs.uniqueDiffOn hx' (n:=k) le_rfl
  simp_rw [iteratedFDerivWithin_of_isOpen _ hs hx'] at b
  refine b.trans ?_
  apply mul_le_mul (obs_norm F) _ (by positivity) (norm_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  gcongr <;> apply hp x hx


private abbrev Occ (n : ℕ) := Occupation (Fin n)
private def vacOp (n : ℕ) : Hilbert (Occ n) →L[ℂ] Hilbert (Occ n) :=
  InnerProductSpace.rankOne ℂ (lp.single 2 0 1) (lp.single 2 0 1)

private lemma vacOp_basis {n : ℕ} (i j : Occ n) :
    vacOp n (lp.single 2 j 1) i = vacuum n i j := by
  classical
  simp only [vacOp,InnerProductSpace.rankOne_apply,lp.inner_single_left,
    RCLike.inner_apply, map_one, mul_one, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi,hj,lp.single_apply,vacuum]

private lemma vacOp_norm (n : ℕ) : ‖vacOp n‖ = 1 := by simp [vacOp]

private lemma basis_ext {I : Type} [DecidableEq I] (F G : Hilbert I →L[ℂ] Hilbert I)
    (he : ∀ i j, F (lp.single 2 j 1) i = G (lp.single 2 j 1) i) : F = G := by
  let X : Matrix I I ℂ := fun i j => G (lp.single 2 j 1) i
  ext v i
  exact (rows_of_basis (X:=X) F he v i).unique (rows_of_basis G (fun _ _ => rfl) v i)

set_option maxHeartbeats 1200000 in
private lemma distance_finite {n : ℕ} (ρ : State (Occ n)) :
    BosonicLearn.traceDist ρ.coefficients (vacuum n) ≠ ⊤ := by
  let e := ρ.density.1.some
  let v : Hilbert (Occ n) := lp.single 2 0 1
  let L (k : ℕ) := Nat.casesOn (motive := fun _ => Hilbert (Occ n)) k (-v) e.left
  let R (k : ℕ) := Nat.casesOn (motive := fun _ => Hilbert (Occ n)) k v e.right
  let d : NuclearExpansion (ρ.coefficients - vacuum n) := {
    left := L
    right := R
    summable := (summable_nat_add_iff 1).mp e.summable
    coefficients := by
      intro i j
      have hs : Summable (fun k => L k i * star (R k j)) := by
        apply (summable_nat_add_iff 1).mp
        change Summable (fun k : ℕ => e.left k i * star (e.right k j))
        refine Summable.of_norm (e.summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_)
        intro k
        change ‖e.left k i * star (e.right k j)‖ ≤ _
        rw [norm_mul, norm_star]
        gcongr <;> exact lp.norm_apply_le_norm (by norm_num) _ _
      rw [tsum_eq_zero_add' ((summable_nat_add_iff 1).mpr hs), Matrix.sub_apply, e.coefficients]
      change _ = (-v) i * star (v j) + ∑' k, e.left k i * star (e.right k j)
      have hv : v i * star (v j) = vacuum n i j := by
        by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [v,hi,hj,vacuum,lp.single_apply]
      rw [← hv]
      change _ = -(v i) * star (v j) + _
      ring }
  have ht := iInf_le (fun e : NuclearExpansion (ρ.coefficients-vacuum n) =>
    ENNReal.ofReal (∑' k, ‖e.left k‖ * ‖e.right k‖)) d
  have hf : traceSize (ρ.coefficients-vacuum n) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht
  exact ENNReal.div_ne_top hf (by norm_num)

private lemma op_difference {n : ℕ} (ρ : State (Occ n)) :
    ‖stateOp ρ - vacOp n‖ ≤ 2 * (BosonicLearn.traceDist ρ.coefficients (vacuum n)).toReal := by
  let X := ρ.coefficients - vacuum n
  let T := stateOp ρ - vacOp n
  have h : ENNReal.ofReal ‖T‖ ≤ traceSize X := by
    apply le_iInf
    intro e
    apply ENNReal.ofReal_le_ofReal
    have he : T = nuclearOp e := by
      apply basis_ext
      intro i j
      change stateOp ρ (lp.single 2 j 1) i - vacOp n (lp.single 2 j 1) i = _
      rw [vacOp_basis, show stateOp ρ (lp.single 2 j 1) i = _ from basis_coeff _ i j, basis_coeff]
      rfl
    rw [he]
    simpa [nuclearOp] using norm_tsum_le_tsum_norm (nuclear_summable e)
  have he : traceSize X = BosonicLearn.traceDist ρ.coefficients (vacuum n) * 2 :=
    (ENNReal.div_mul_cancel (by norm_num) (by norm_num)).symm
  rw [he] at h
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top (distance_finite ρ) (by norm_num)) h
  simpa [T, ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.toReal_mul,mul_comm] using hh


open scoped ContDiff
section Hessian
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma grad_smooth {f : E → ℝ} {x : E} {k : ℕ∞ω} (hf : ContDiffAt ℝ (k+1) f x) :
    ContDiffAt ℝ k (gradient f) x := by
  let R : (E →L[ℝ] ℝ) ≃ₗᵢ[ℝ] E := (InnerProductSpace.toDual ℝ E).symm
  exact R.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp x hf.fderiv_right_succ

private lemma norm_Dgrad (f : E → ℝ) (x : E) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (gradient f) x‖ = ‖iteratedFDeriv ℝ (k+1) f x‖ := by
  let R : (E →L[ℝ] ℝ) ≃ₗᵢ[ℝ] E := (InnerProductSpace.toDual ℝ E).symm
  exact (R.norm_iteratedFDeriv_comp_left (fderiv ℝ f) x k).trans norm_iteratedFDeriv_fderiv

private lemma norm_Hess (f : E → ℝ) (x : E) :
    ‖fderiv ℝ (gradient f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [← norm_iteratedFDeriv_one]
  exact norm_Dgrad _ _ 1

private lemma norm_DHess (f : E → ℝ) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (gradient f)) x‖ = ‖iteratedFDeriv ℝ 3 f x‖ := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  exact norm_Dgrad _ _ 2

private lemma Hess_sq {g : E → H} (hg : ContDiffAt ℝ 2 g 0) (hzero : g 0 = 0)
    (hiso : ∀ h, ‖fderiv ℝ g 0 h‖ = ‖h‖) :
    fderiv ℝ (gradient (fun x => ‖g x‖^2)) 0 = (2:ℝ) • ContinuousLinearMap.id ℝ E := by
  let f (x : E) : ℝ := ‖g x‖^2
  have hfs : ContDiffAt ℝ 2 f 0 := hg.norm_sq ℝ
  have hgr : DifferentiableAt ℝ (gradient f) 0 := (grad_smooth (k:=1) hfs).differentiableAt (by norm_num)
  let D := fderiv ℝ g 0
  let I : E →ₗᵢ[ℝ] H := ⟨D.toLinearMap,hiso⟩
  ext h
  apply ext_inner_right ℝ
  intro k
  let T : E →L[ℝ] ℝ := innerSL ℝ k
  have hg' : DifferentiableAt ℝ g 0 := hg.differentiableAt (by norm_num)
  have hgd : DifferentiableAt ℝ (fderiv ℝ g) 0 :=
    (hg.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  let A := ContinuousLinearMap.apply ℝ H k
  have ha := A.hasFDerivAt.comp 0 hgd.hasFDerivAt
  have hp := hg'.hasFDerivAt.inner ℝ ha
  have hp' := hp.const_mul (2:ℝ)
  have he : (T ∘ gradient f) =ᶠ[nhds 0] (fun x => 2 * inner ℝ (g x) (fderiv ℝ g x k)) := by
    filter_upwards [hg.eventually (by norm_num)] with y hy
    change inner ℝ k (gradient f y) = _
    rw [real_inner_comm, inner_gradient_left, (hy.differentiableAt (by norm_num)).hasFDerivAt.norm_sq.fderiv]
    simp [two_smul]
    ring
  have h1 := T.hasFDerivAt.comp 0 hgr.hasFDerivAt
  have eq := h1.unique (hp'.congr_of_eventuallyEq he)
  have e := DFunLike.congr_fun eq h
  change inner ℝ k (fderiv ℝ (gradient f) 0 h) =
    2 * (inner ℝ (g 0) _ + inner ℝ (D h) (D k)) at e
  change inner ℝ (fderiv ℝ (gradient f) 0 h) k = inner ℝ ((2:ℝ) • h) k
  rw [real_inner_comm, e, hzero, inner_zero_left, zero_add, real_inner_smul_left]
  have hI := I.inner_map_map h k
  change inner ℝ (D h) (D k) = inner ℝ h k at hI
  rw [hI]
end Hessian


section HessianAlgebra
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma grad_sub {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y - g y) x = gradient f x - gradient g x := by
  simp only [gradient, fderiv_fun_sub hf hg, map_sub]

private lemma Hess_sub {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    fderiv ℝ (gradient (fun y => f y - g y)) x = fderiv ℝ (gradient f) x - fderiv ℝ (gradient g) x := by
  have he : gradient (fun y => f y - g y) =ᶠ[nhds x] (fun y => gradient f y - gradient g y) := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hy hz
    exact grad_sub (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num))
  rw [he.fderiv_eq]
  exact fderiv_fun_sub ((grad_smooth (k:=1) hf).differentiableAt (by norm_num))
    ((grad_smooth (k:=1) hg).differentiableAt (by norm_num))

private lemma Hess_one_sub {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    fderiv ℝ (gradient (fun y => 1 - f y)) x = -fderiv ℝ (gradient f) x := by
  rw [Hess_sub contDiffAt_const hf]
  simp

end HessianAlgebra

private lemma exp_smooth {n : ℕ} (F : Hilbert (Occ n) →L[ℂ] Hilbert (Occ n)) (x : Pspace n)
    (hx : ‖x‖ ≤ 1/8) (k : ℕ) : ContDiffAt ℝ k (expectation F) x := by
  obtain ⟨_,h⟩ := AgnGaussTomo.lemma_3_11
  have hp : ContDiffAt ℝ k psi x := ((h n (k+1) (by omega) x hx).1).of_le (by norm_cast; omega)
  unfold expectation
  apply ((obs F).isBoundedBilinearMap.contDiff.contDiffAt.comp x (hp.prodMk hp))

private def base {n : ℕ} (x : Pspace n) := 1 - expectation (vacOp n) x

private lemma base_smooth {n : ℕ} (x : Pspace n) (hx : ‖x‖ ≤ 1/8) (k : ℕ) : ContDiffAt ℝ k base x :=
  contDiffAt_const.sub (exp_smooth _ _ hx k)

private lemma fobj_perturbed {n : ℕ} (ρ : State (Occ n)) :
    fobj ρ.coefficients = fun x => base x - expectation (stateOp ρ - vacOp n) x := by
  funext x
  simp only [fobj_eq_inner, base, expectation, obs_apply, sub_apply,
    inner_sub_right, Complex.sub_re]
  ring


private lemma vacOp_apply {n : ℕ} (z : Hilbert (Occ n)) :
    vacOp n z = z 0 • lp.single 2 0 (1:ℂ) := by
  simp [vacOp, lp.inner_single_left, RCLike.inner_apply]

private lemma sub_vac_norm_sq {n : ℕ} (z : Hilbert (Occ n)) :
    ‖z - vacOp n z‖^2 = ‖z‖^2 - obs (vacOp n) z z := by
  have hi : (inner ℂ z (vacOp n z)).re = ‖z 0‖^2 := by
    rw [vacOp_apply, inner_smul_right, lp.inner_single_right]
    simp [RCLike.inner_apply, Complex.mul_conj, Complex.sq_norm]
  rw [norm_sub_sq (𝕜:=ℂ),obs_apply]
  change ‖z‖^2 - 2 * (inner ℂ z (vacOp n z)).re + ‖vacOp n z‖^2 = _
  rw [hi, vacOp_apply, norm_smul]
  simp
  ring

private lemma psi_zero_isometry {n : ℕ} (h : Pspace n) : ‖fderiv ℝ psi (0 : Pspace n) h‖ = ‖h‖ := by
  have he : (⇑(lp.single 2 0 1 : Hilbert (Occ n))) = (fun u => if u = 0 then 1 else 0) := by
    funext u
    by_cases hu : u = 0 <;> simp [hu, lp.single_apply]
  have hh : ‖fderiv ℝ psi (0 : Pspace n) h‖^2 = ‖h‖ ^ 2 := by
    rw [show ‖fderiv ℝ psi (0 : Pspace n) h‖ ^ 2 =
      ∑' u, ‖(fderiv ℝ psi 0 h) u‖ ^ 2 by
        simpa using lp.norm_rpow_eq_tsum (p:=2) (by norm_num) (fderiv ℝ psi (0 : Pspace n) h)]
    simp_rw [BargmannDerivatives.fderiv_psi_zero_apply, he]
    exact VacuumTangent.vacuum_tangent_norm_sq _
  nlinarith [norm_nonneg (fderiv ℝ psi (0 : Pspace n) h),norm_nonneg h]

private lemma base_min {n : ℕ} : IsLocalMin (base (n:=n)) 0 ∧
    fderiv ℝ (gradient (base (n:=n))) 0 = (2 : ℝ) • ContinuousLinearMap.id ℝ (Pspace n) := by
  let H := Hilbert (Occ n)
  let P : H →L[ℝ] H := (1 - vacOp n).restrictScalars ℝ
  let g (x : Pspace n) := P (psi x)
  have hg : ContDiffAt ℝ 2 g 0 := by
    obtain ⟨_,h⟩ := AgnGaussTomo.lemma_3_11
    exact P.contDiff.contDiffAt.comp 0 ((h n 2 (by decide) 0 (by norm_num)).1)
  have hz : g 0 = 0 := by
    change psi (0 : Pspace n) - vacOp n (psi 0) = 0
    rw [BargmannDerivatives.psi_zero, vacOp_apply]
    simp
  have he : base (n:=n) =ᶠ[nhds 0] (fun x => ‖g x‖^2) := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const
      (by norm_num : ‖(0 : Pspace n)‖ < (1:ℝ)/4)] with x hx
    change 1 - obs (vacOp n) (psi x) (psi x) = ‖psi x - vacOp n (psi x)‖^2
    rw [sub_vac_norm_sq, BargmannDerivatives.psi_norm_near x hx, one_pow]
  constructor
  · filter_upwards [he] with y hy
    change base 0 ≤ base y
    rw [he.eq_of_nhds, hy]
    simp [hz]
  · rw [he.gradient.fderiv_eq]
    apply Hess_sq hg hz
    intro h
    have hd := (P.hasFDerivAt.comp 0 (psi_differentiable (0 : Pspace n) (by norm_num)).hasFDerivAt).fderiv
    change fderiv ℝ g 0 = _ at hd
    rw [hd]
    change ‖fderiv ℝ psi (0 : Pspace n) h - vacOp n (fderiv ℝ psi 0 h)‖ = _
    rw [vacOp_apply, BargmannDerivatives.fderiv_psi_zero_apply]
    simp [Kop, create, psi_zero_isometry]


private lemma geometry_estimates : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ρ : State (Occ n)),
    (∀ x : Pspace n, ‖x‖ ≤ 1/16 →
      ‖fderiv ℝ (gradient (fobj ρ.coefficients)) x - (2:ℝ) • ContinuousLinearMap.id ℝ (Pspace n)‖ ≤
        C * (‖x‖ + (BosonicLearn.traceDist ρ.coefficients (vacuum n)).toReal)) ∧
    ‖gradient (fobj ρ.coefficients) (0 : Pspace n)‖ ≤ C * (BosonicLearn.traceDist ρ.coefficients (vacuum n)).toReal := by
  obtain ⟨K,hK,hbound⟩ := expectation_bounds BargmannDerivatives.psi_norm_near
  let C := 1 + K 3 + 2 * K 2 + 2 * K 1
  have hC3 : K 3 ≤ C := by dsimp [C]; linarith [hK 1,hK 2]
  have hC2 : 2 * K 2 ≤ C := by dsimp [C]; linarith [hK 1,hK 3]
  have hC1 : 2 * K 1 ≤ C := by dsimp [C]; linarith [hK 2,hK 3]
  refine ⟨C, by dsimp [C]; linarith [hK 1,hK 2,hK 3], ?_⟩
  intro n ρ
  let Δ := stateOp ρ - vacOp n
  let d := (BosonicLearn.traceDist ρ.coefficients (vacuum n)).toReal
  have hOp : ‖Δ‖ ≤ 2 * d := op_difference ρ
  have hg (x : Pspace n) (hx : ‖x‖ < 1/8) :
      fderiv ℝ (gradient (fobj ρ.coefficients)) x =
        fderiv ℝ (gradient (base (n:=n))) x - fderiv ℝ (gradient (expectation Δ)) x := by
    rw [fobj_perturbed]
    exact Hess_sub (base_smooth _ hx.le 2) (exp_smooth _ _ hx.le 2)
  have hB (x : Pspace n) (hx : ‖x‖ < 1/8) :
      fderiv ℝ (gradient (base (n:=n))) x = -fderiv ℝ (gradient (expectation (vacOp n))) x :=
    Hess_one_sub (exp_smooth _ _ hx.le 2)
  constructor
  · intro x hx
    have hx' : ‖x‖ < 1/8 := by linarith
    let H (y : Pspace n) := fderiv ℝ (gradient (expectation (vacOp n))) y
    let s := Metric.closedBall (0 : Pspace n) (1/16)
    have hs {y : Pspace n} (hy : y ∈ s) : ‖y‖ < 1/8 := by
      simp [s,Metric.mem_closedBall,dist_zero_right] at hy
      linarith
    have hder (y : Pspace n) (hy : y ∈ s) : DifferentiableAt ℝ H y :=
      ((grad_smooth (k:=2) (exp_smooth _ _ (hs hy).le 3)).fderiv_right
        (m:=1) (by norm_num)).differentiableAt (by norm_num)
    have hb (y : Pspace n) (hy : y ∈ s) : ‖fderiv ℝ H y‖ ≤ K 3 := by
      unfold H
      rw [norm_DHess]
      simpa [vacOp_norm] using hbound (vacOp n) y (hs hy) 3
    have hl := (convex_closedBall (0 : Pspace n) (1/16)).norm_image_sub_le_of_norm_fderiv_le hder hb
      (x:=0) (y:=x) (Metric.mem_closedBall_self (by norm_num)) (by simpa [s,Metric.mem_closedBall] using hx)
    rw [sub_zero] at hl
    have hB0 := (base_min (n:=n)).2
    have he : fderiv ℝ (gradient (fobj ρ.coefficients)) x - (2:ℝ) • ContinuousLinearMap.id ℝ (Pspace n) =
        -(H x - H 0) - fderiv ℝ (gradient (expectation Δ)) x := by
      rw [hg _ hx', ← hB0,hB _ hx', hB _ (by norm_num)]
      change -H x - _ - -H 0 = _
      abel
    rw [he]
    calc
      _ ≤ ‖H x - H 0‖ + ‖fderiv ℝ (gradient (expectation Δ)) x‖ := by
        simpa only [norm_neg] using norm_sub_le (-(H x - H 0)) (fderiv ℝ (gradient (expectation Δ)) x)
      _ ≤ K 3 * ‖x‖ + ‖Δ‖ * K 2 := by
        rw [norm_Hess]
        exact add_le_add hl (hbound Δ x hx' 2)
      _ ≤ C * ‖x‖ + (2 * d) * K 2 :=
        add_le_add (mul_le_mul_of_nonneg_right hC3 (norm_nonneg _)) (mul_le_mul_of_nonneg_right hOp (hK _))
      _ ≤ C * (‖x‖ + d) := by
        nlinarith only [mul_le_mul_of_nonneg_right hC2 (show 0 ≤ d from ENNReal.toReal_nonneg)]
  · rw [fobj_perturbed]
    rw [grad_sub ((base_smooth (0:Pspace n) (by norm_num) 1).differentiableAt (by norm_num))
      ((exp_smooth _ 0 (by norm_num) 1).differentiableAt (by norm_num))]
    have hz : gradient (base (n:=n)) (0:Pspace n) = 0 := by
      simp [gradient,(base_min (n:=n)).1.fderiv_eq_zero]
    rw [hz, zero_sub, norm_neg]
    have hg' := norm_Dgrad (expectation Δ) (0:Pspace n) 0
    rw [norm_iteratedFDeriv_zero] at hg'
    rw [hg']
    calc
      _ ≤ ‖Δ‖ * K 1 := hbound Δ _ (by norm_num) 1
      _ ≤ (2 * d) * K 1 := mul_le_mul_of_nonneg_right hOp (hK _)
      _ ≤ C * d := by
        nlinarith only [mul_le_mul_of_nonneg_right hC1 (show 0 ≤ d from ENNReal.toReal_nonneg)]


end
end NearVacuumGeometry
open NearVacuumGeometry
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)

theorem solution :
    (∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (ρ : State (Occupation (Fin n))) (θ : Pspace n), ‖θ‖ ≤ r₀ →
        ‖fderiv ℝ (gradient (fobj ρ.coefficients)) θ - (2 : ℝ) • ContinuousLinearMap.id ℝ (Pspace n)‖ ≤
          C * (‖θ‖ + (BosonicLearn.traceDist ρ.coefficients (vacuum n)).toReal)) ∧
    (∃ γ₀ : ℝ, 0 < γ₀ ∧ ∃ R : ℝ, 0 < R ∧ R < 1 / 16 ∧
      ∀ (n : ℕ) (ρ : State (Occupation (Fin n))),
        BosonicLearn.traceDist ρ.coefficients (vacuum n) ≤ ENNReal.ofReal γ₀ →
        (∀ θ : Pspace n, ‖θ‖ ≤ R → ∀ h : Pspace n,
          ‖h‖ ^ 2 ≤ inner ℝ h (fderiv ℝ (gradient (fobj ρ.coefficients)) θ h) ∧
          inner ℝ h (fderiv ℝ (gradient (fobj ρ.coefficients)) θ h) ≤ 3 * ‖h‖ ^ 2) ∧
        ∃ θs ∈ Metric.closedBall (0 : Pspace n) R,
          IsMinOn (fobj ρ.coefficients) (Metric.closedBall 0 R) θs ∧
          (∀ θ' ∈ Metric.closedBall (0 : Pspace n) R,
            IsMinOn (fobj ρ.coefficients) (Metric.closedBall 0 R) θ' → θ' = θs) ∧
          ‖θs‖ ≤ R / 4) := by
  obtain ⟨C,hC,h⟩ := geometry_estimates
  constructor
  · exact ⟨1/16, by norm_num, C, hC, fun n ρ => (h n ρ).1⟩
  let R := min (1/32 : ℝ) (1 / (4 * C))
  let γ := min R (R / (4*C))
  have h4 : 0 < 4*C := by positivity
  have hR : 0 < R := lt_min (by norm_num) (by positivity)
  have hg : 0 < γ := lt_min hR (by positivity)
  have hR16 : R < 1/16 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hCR : C*R ≤ 1/4 := by
    have hb := (le_div_iff₀ h4).mp (show R ≤ 1/(4*C) from min_le_right _ _)
    linarith
  have hCg : C*γ ≤ R/4 := by
    have hb := (le_div_iff₀ h4).mp (show γ ≤ R/(4*C) from min_le_right _ _)
    linarith
  refine ⟨γ,hg,R,hR,hR16,?_⟩
  intro n ρ hρ
  let d := (BosonicLearn.traceDist ρ.coefficients (vacuum n)).toReal
  have hd : d ≤ γ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hρ).trans_eq (ENNReal.toReal_ofReal hg.le)
  have hH {x : Pspace n} (hx : ‖x‖ ≤ R) :
      ‖fderiv ℝ (gradient (fobj ρ.coefficients)) x - (2:ℝ) • ContinuousLinearMap.id ℝ (Pspace n)‖ ≤ 1 := by
    apply ((h n ρ).1 x (hx.trans hR16.le)).trans
    calc
      C * (‖x‖ + d) ≤ C * (R + R) := mul_le_mul_of_nonneg_left (add_le_add hx (hd.trans (min_le_left ..))) hC.le
      _ ≤ 1 := by linarith
  constructor
  · intro x hx v
    let H := fderiv ℝ (gradient (fobj ρ.coefficients)) x
    let E := H - (2 : ℝ) • ContinuousLinearMap.id ℝ (Pspace n)
    have hev : ‖E v‖ ≤ ‖v‖ := calc
      _ ≤ ‖E‖ * ‖v‖ := E.le_opNorm v
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (hH hx) (norm_nonneg v)
      _ = _ := one_mul _
    have habs := (abs_real_inner_le_norm v (E v)).trans (mul_le_mul_of_nonneg_left hev (norm_nonneg v))
    change |inner ℝ v (H v - (2:ℝ) • v)| ≤ _ at habs
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at habs
    obtain ⟨hl,hu⟩ := abs_le.mp habs
    dsimp [H] at hl hu
    constructor <;> nlinarith only [hl,hu]
  · apply AgnGaussTomo.unique_min_of_hessian_near_two _ R hR
    · intro x hx
      have hb : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall,dist_zero_right] using hx
      exact (contDiffAt_fobj ρ _ (by linarith) 1).differentiableAt (by norm_num)
    · intro x hx
      have hb : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall,dist_zero_right] using hx
      exact (grad_smooth (k:=1) (contDiffAt_fobj ρ _ (by linarith) 2)).differentiableAt (by norm_num)
    · intro x hx
      exact hH (by simpa only [Metric.mem_closedBall,dist_zero_right] using hx)
    · exact ((h n ρ).2).trans ((mul_le_mul_of_nonneg_left hd hC.le).trans hCg)
