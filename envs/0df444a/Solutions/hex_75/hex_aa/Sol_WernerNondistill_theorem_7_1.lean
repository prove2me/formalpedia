-- Prove2me | solution 1 for WernerNondistill.theorem_7_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:51:42.93814+00:00
-- url     : https://prove2.me/submissions/b4d86e43-7cc7-4e27-9bb0-6ea9e5ea5437

import Mathlib
import Definitions.hex_23.hex_45.Def_WernerTwoCopy_Distill
import Definitions.hex_53.hex_96.Def_WernerTwoCopy_Werner
import Definitions.hex_6f.hex_41.Def_WernerTwoCopy_PartialTrace
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics
import Theorems.hex_7b.hex_4e.Thm_WernerNondistill_theorem_6_1

open Matrix
open scoped ComplexOrder

namespace T71aux

open WernerNondistill WernerTwoCopy

lemma sum_fin2 {X : Type} [Fintype X] (f : (Fin 2 → X) → ℂ) :
    ∑ i, f i = ∑ p : X, ∑ q : X, f ![p, q] := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (piFinTwoEquiv (fun _ => X)) _ _ (fun i => ?_)
  simp only [piFinTwoEquiv_apply]
  congr 1
  funext k; fin_cases k <;> rfl

lemma sum_fin1 {X : Type} [Fintype X] (f : (Fin 1 → X) → ℂ) :
    ∑ i, f i = ∑ p : X, f (fun _ => p) := by
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) X) _ _ (fun i => ?_)
  congr 1
  funext k; fin_cases k; rfl

/-- Entries of `ϱ_α^{T_B}`. -/
lemma ptw_apply (d : ℕ) (α : ℝ) (p q : Fin d × Fin d) :
    partialTransposeB (werner d α) p q = ((d : ℂ) ^ 2 + (α : ℂ) * d)⁻¹ *
      ((if p = q then 1 else 0) +
        (α : ℂ) * ((if p.1 = p.2 then 1 else 0) * (if q.1 = q.2 then 1 else 0))) := by
  simp only [partialTransposeB, werner, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    WernerTwoCopy.flip, smul_eq_mul]
  congr 2
  · apply if_congr _ rfl rfl
    constructor
    · intro h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.symm
    · intro h; rw [h]
  · rw [ite_zero_mul_ite_zero, one_mul]
    congr 1
    exact if_congr (and_congr Iff.rfl eq_comm) rfl rfl

section two

variable {d : ℕ}

/-- The indicator of the diagonal `{(a, a)}`. -/
def Phi (p : Fin d × Fin d) : ℂ := if p.1 = p.2 then 1 else 0

lemma diag_sum (f : Fin d × Fin d → ℂ) : ∑ p, Phi p * f p = ∑ a, f (a, a) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Phi, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]; simp

lemma delta_sum (p : Fin d × Fin d) (f : Fin d × Fin d → ℂ) :
    ∑ q, (if p = q then (1 : ℂ) else 0) * f q = f p := by
  simp only [ite_mul, one_mul, zero_mul]; rw [Finset.sum_ite_eq]; simp

lemma inner_expand (c a : ℂ) (ψ : (Fin 2 → Fin d × Fin d) → ℂ) (p0 p1 : Fin d × Fin d) :
    ∑ q0, ∑ q1, (c * ((if p0 = q0 then 1 else 0) + a * (Phi p0 * Phi q0))) *
        (c * ((if p1 = q1 then 1 else 0) + a * (Phi p1 * Phi q1))) * ψ ![q0, q1] =
      c ^ 2 * (ψ ![p0, p1] + a * Phi p0 * (∑ x, ψ ![(x, x), p1]) +
        a * Phi p1 * (∑ x, ψ ![p0, (x, x)]) +
        a ^ 2 * Phi p0 * Phi p1 * (∑ x, ∑ y, ψ ![(x, x), (y, y)])) := by
  have e : ∀ q0 q1, (c * ((if p0 = q0 then (1 : ℂ) else 0) + a * (Phi p0 * Phi q0))) *
      (c * ((if p1 = q1 then 1 else 0) + a * (Phi p1 * Phi q1))) * ψ ![q0, q1] =
      c ^ 2 * ((if p0 = q0 then (1 : ℂ) else 0) * ((if p1 = q1 then 1 else 0) * ψ ![q0, q1]) +
        a * Phi p0 * (Phi q0 * ((if p1 = q1 then 1 else 0) * ψ ![q0, q1])) +
        a * Phi p1 * ((if p0 = q0 then 1 else 0) * (Phi q1 * ψ ![q0, q1])) +
        a ^ 2 * Phi p0 * Phi p1 * (Phi q0 * (Phi q1 * ψ ![q0, q1]))) := by
    intro q0 q1; ring
  simp only [e, ← Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  simp only [delta_sum, diag_sum]

lemma ptw_apply' (α : ℝ) (p q : Fin d × Fin d) :
    partialTransposeB (werner d α) p q = ((d : ℂ) ^ 2 + (α : ℂ) * d)⁻¹ *
      ((if p = q then 1 else 0) + (α : ℂ) * (Phi p * Phi q)) := ptw_apply d α p q

/-- The two-copy expectation in terms of `ψ`. -/
lemma two_form (α : ℝ) (ψ : (Fin 2 → Fin d × Fin d) → ℂ) :
    star ψ ⬝ᵥ (kronPow (partialTransposeB (werner d α)) 2 *ᵥ ψ) =
      ((d : ℂ) ^ 2 + (α : ℂ) * d)⁻¹ ^ 2 *
        ((∑ p0, ∑ p1, star (ψ ![p0, p1]) * ψ ![p0, p1]) +
          (α : ℂ) * ((∑ p1, star (∑ x, ψ ![(x, x), p1]) * (∑ x, ψ ![(x, x), p1])) +
            (∑ p0, star (∑ x, ψ ![p0, (x, x)]) * (∑ x, ψ ![p0, (x, x)]))) +
          (α : ℂ) ^ 2 * (star (∑ x, ∑ y, ψ ![(x, x), (y, y)]) * (∑ x, ∑ y, ψ ![(x, x), (y, y)]))) := by
  set c : ℂ := ((d : ℂ) ^ 2 + (α : ℂ) * d)⁻¹ with hc
  have hin : ∀ p0 p1 : Fin d × Fin d,
      ∑ j, (∏ k, partialTransposeB (werner d α) (![p0, p1] k) (j k)) * ψ j =
        c ^ 2 * (ψ ![p0, p1] + (α : ℂ) * Phi p0 * (∑ x, ψ ![(x, x), p1]) +
          (α : ℂ) * Phi p1 * (∑ x, ψ ![p0, (x, x)]) +
          (α : ℂ) ^ 2 * Phi p0 * Phi p1 * (∑ x, ∑ y, ψ ![(x, x), (y, y)])) := by
    intro p0 p1
    rw [sum_fin2]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      ptw_apply']
    exact inner_expand c α ψ p0 p1
  simp only [dotProduct, Matrix.mulVec, kronPow, Pi.star_apply]
  rw [sum_fin2]
  simp only [hin]
  have e : ∀ p0 p1 : Fin d × Fin d, star (ψ ![p0, p1]) *
      (c ^ 2 * (ψ ![p0, p1] + (α : ℂ) * Phi p0 * (∑ x, ψ ![(x, x), p1]) +
        (α : ℂ) * Phi p1 * (∑ x, ψ ![p0, (x, x)]) +
        (α : ℂ) ^ 2 * Phi p0 * Phi p1 * (∑ x, ∑ y, ψ ![(x, x), (y, y)]))) =
      c ^ 2 * (star (ψ ![p0, p1]) * ψ ![p0, p1] +
        (α : ℂ) * ((Phi p0 * star (ψ ![p0, p1])) * (∑ x, ψ ![(x, x), p1]) +
          (Phi p1 * star (ψ ![p0, p1])) * (∑ x, ψ ![p0, (x, x)])) +
        (α : ℂ) ^ 2 * ((Phi p0 * (Phi p1 * star (ψ ![p0, p1]))) * (∑ x, ∑ y, ψ ![(x, x), (y, y)]))) := by
    intro p0 p1; ring
  simp only [e, ← Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  have h1 : ∑ p0, ∑ p1, Phi p0 * star (ψ ![p0, p1]) * (∑ x, ψ ![(x, x), p1]) =
      ∑ p1, star (∑ x, ψ ![(x, x), p1]) * (∑ x, ψ ![(x, x), p1]) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p1 _ => ?_
    rw [← Finset.sum_mul, diag_sum, star_sum]
  have h2 : ∑ p0, ∑ p1, Phi p1 * star (ψ ![p0, p1]) * (∑ x, ψ ![p0, (x, x)]) =
      ∑ p0, star (∑ x, ψ ![p0, (x, x)]) * (∑ x, ψ ![p0, (x, x)]) := by
    refine Finset.sum_congr rfl fun p0 _ => ?_
    rw [← Finset.sum_mul, diag_sum, star_sum]
  have h3 : ∑ p0, ∑ p1, Phi p0 * (Phi p1 * star (ψ ![p0, p1])) * (∑ x, ∑ y, ψ ![(x, x), (y, y)]) =
      star (∑ x, ∑ y, ψ ![(x, x), (y, y)]) * (∑ x, ∑ y, ψ ![(x, x), (y, y)]) := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    rw [diag_sum]
    simp only [diag_sum, star_sum]
  rw [← h1, ← h2, ← h3]
  try simp only [Finset.mul_sum, Finset.sum_add_distrib]

end two

section decomp

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A rank-at-most-two operator on a space of dimension at least two is `∑_r |e_r⟩⟨d_r|` with
`e_1, e_2` orthonormal. -/
lemma decomp2 (C : Matrix X X ℂ) (hC : C.rank ≤ 2) (hX : 2 ≤ Fintype.card X) :
    ∃ e d : Fin 2 → X → ℂ, (∀ r s, ∑ x, star (e r x) * e s x = if r = s then 1 else 0) ∧
      C = Matrix.of fun x y => ∑ r, e r x * star (d r y) := by
  have hA : (C * Cᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self C
  set b := hA.eigenvectorBasis with hb
  set μ := hA.eigenvalues with hμ
  set u : X → X → ℂ := fun i => ⇑(b i) with hu
  set T := Finset.univ.filter (fun i => μ i ≠ 0) with hT
  have hTc : T.card ≤ 2 := by
    have : T.card = Fintype.card {i // μ i ≠ 0} := by rw [Fintype.card_subtype]
    rw [this, hμ, ← hA.rank_eq_card_non_zero_eigs, Matrix.rank_self_mul_conjTranspose]
    exact hC
  obtain ⟨F, hTF, hF2⟩ := Finset.exists_superset_card_eq hTc hX
  obtain ⟨t1, t2, hne, hFeq⟩ := Finset.card_eq_two.mp hF2
  have horth : ∀ i j, ∑ x, star (u i x) * u j x = if i = j then 1 else 0 := by
    intro i j
    have h := orthonormal_iff_ite.mp b.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    rw [← h, dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_comm]; rfl
  have hcomp : ∀ x z, ∑ i, u i x * star (u i z) = if x = z then 1 else 0 := by
    intro x z
    have hU : (hA.eigenvectorUnitary : Matrix X X ℂ) * star (hA.eigenvectorUnitary : Matrix X X ℂ) = 1 :=
      Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
    have h := congrFun (congrFun hU x) z
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.star_apply, Matrix.IsHermitian.eigenvectorUnitary_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply]
  have hker : ∀ i, μ i = 0 → ∀ y, ∑ z, C z y * star (u i z) = 0 := by
    intro i hi y
    have hv : Cᴴ *ᵥ u i = 0 := by
      have hn : (star (Cᴴ *ᵥ u i) ⬝ᵥ (Cᴴ *ᵥ u i)) = 0 := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.conjTranspose_conjTranspose,
          Matrix.mulVec_mulVec, hu]
        simp only
        rw [Matrix.IsHermitian.mulVec_eigenvectorBasis, ← hμ, hi, zero_smul, dotProduct_zero]
      exact dotProduct_star_self_eq_zero.mp (by rw [← hn]) |> fun h => by
        simpa using (dotProduct_self_star_eq_zero.mp (by rwa [dotProduct_comm] at hn))
    have := congrFun hv y
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.zero_apply] at this
    have h2 := congrArg star this
    rw [star_sum, star_zero] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [star_mul', star_star]
  refine ⟨![u t1, u t2], ![Cᴴ *ᵥ u t1, Cᴴ *ᵥ u t2], ?_, ?_⟩
  · intro r s
    fin_cases r <;> fin_cases s
    · show ∑ x, star (u t1 x) * u t1 x = _; rw [horth]; simp
    · show ∑ x, star (u t1 x) * u t2 x = _; rw [horth, if_neg hne]; simp
    · show ∑ x, star (u t2 x) * u t1 x = _; rw [horth, if_neg (Ne.symm hne)]; simp
    · show ∑ x, star (u t2 x) * u t2 x = _; rw [horth]; simp
  · ext x y
    have hstar : ∀ v : X → ℂ, star ((Cᴴ *ᵥ v) y) = ∑ z, C z y * star (v z) := by
      intro v
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
        star_star]
    simp only [Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hstar]
    have h1 : C x y = ∑ i, u i x * ∑ z, C z y * star (u i z) := by
      have : C x y = ∑ z, (∑ i, u i x * star (u i z)) * C z y := by
        simp only [hcomp]
        rw [Finset.sum_eq_single x (fun z _ hz => by rw [if_neg (Ne.symm hz), zero_mul])
          (fun h => absurd (Finset.mem_univ _) h)]
        rw [if_pos rfl, one_mul]
      rw [this]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ => ?_
      ring
    rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ F)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i => i ∉ F), u i x * ∑ z, C z y * star (u i z) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hiF : i ∉ F := (Finset.mem_filter.mp hi).2
      have hi' : μ i = 0 := by
        by_contra h
        exact hiF (hTF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      rw [hker i hi' y, mul_zero]
    rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter, hFeq, Finset.sum_pair hne]

end decomp

section sharp

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

/-- `C = P ⊗ |v⟩⟨w|` with `P = |u0⟩⟨u0| + |u1⟩⟨u1|`, written as a product through `ℂ²`. -/
def Cex (u0 u1 : U) (v w : V) : Matrix (U × V) (U × V) ℂ :=
  (Matrix.of fun (x : U × V) (i : Fin 2) => if x = (![u0, u1] i, v) then (1 : ℂ) else 0) *
    (Matrix.of fun (i : Fin 2) (y : U × V) => if y = (![u0, u1] i, w) then (1 : ℂ) else 0)

lemma Cex_rank (u0 u1 : U) (v w : V) : (Cex u0 u1 v w).rank ≤ 2 :=
  (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))

lemma Cex_apply (u0 u1 : U) (v w : V) (x y : U × V) :
    Cex u0 u1 v w x y = (if x = (u0, v) ∧ y = (u0, w) then 1 else 0) +
      (if x = (u1, v) ∧ y = (u1, w) then 1 else 0) := by
  simp only [Cex, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, ite_zero_mul_ite_zero, one_mul]
  rfl

lemma Cex_tr1 (u0 u1 : U) (hu : u0 ≠ u1) (v w : V) :
    frobSq (tr1 (Cex u0 u1 v w)) = 4 := by
  have h : ∀ b b', tr1 (Cex u0 u1 v w) b b' = if b = v ∧ b' = w then 2 else 0 := by
    intro b b'
    simp only [tr1, Cex_apply]
    rw [Finset.sum_add_distrib]
    by_cases hb : b = v ∧ b' = w
    · obtain ⟨rfl, rfl⟩ := hb
      rw [if_pos ⟨rfl, rfl⟩]
      rw [Finset.sum_eq_single u0, Finset.sum_eq_single u1]
      · simp [Ne.symm hu]; norm_num
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hb]
      have z : ∀ a, ¬ ((a, b) = (u0, v) ∧ (a, b') = (u0, w)) ∧ ¬ ((a, b) = (u1, v) ∧ (a, b') = (u1, w)) := by
        intro a
        constructor
        · intro h; simp at h; exact hb ⟨h.1.2, h.2.2⟩
        · intro h; simp at h; exact hb ⟨h.1.2, h.2.2⟩
      rw [Finset.sum_eq_zero (fun a _ => if_neg (z a).1), Finset.sum_eq_zero (fun a _ => if_neg (z a).2),
        add_zero]
  unfold frobSq
  simp only [h]
  rw [Finset.sum_eq_single v, Finset.sum_eq_single w]
  · simp; norm_num
  · intro b' _ hb'; simp [hb']
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    refine Finset.sum_eq_zero fun b' _ => ?_
    simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Cex_tr2_ne (u0 u1 : U) (v w : V) (hvw : v ≠ w) : frobSq (tr2 (Cex u0 u1 v w)) = 0 := by
  have h : ∀ a a', tr2 (Cex u0 u1 v w) a a' = 0 := by
    intro a a'
    simp only [tr2, Cex_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    have z1 : ¬ ((a, b) = (u0, v) ∧ (a', b) = (u0, w)) := by
      intro h; simp at h; exact hvw (h.1.2.symm.trans h.2.2)
    have z2 : ¬ ((a, b) = (u1, v) ∧ (a', b) = (u1, w)) := by
      intro h; simp at h; exact hvw (h.1.2.symm.trans h.2.2)
    rw [if_neg z1, if_neg z2, add_zero]
  unfold frobSq; simp [h]

lemma Cex_tr2_eq (u0 u1 : U) (hu : u0 ≠ u1) (v : V) : frobSq (tr2 (Cex u0 u1 v v)) = 2 := by
  have h : ∀ a a', tr2 (Cex u0 u1 v v) a a' =
      (if a = u0 ∧ a' = u0 then 1 else 0) + (if a = u1 ∧ a' = u1 then 1 else 0) := by
    intro a a'
    simp only [tr2, Cex_apply]
    rw [Finset.sum_add_distrib, Finset.sum_eq_single v, Finset.sum_eq_single v]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold frobSq
  simp only [h]
  have e : ∀ a a' : U, ‖(if a = u0 ∧ a' = u0 then (1 : ℂ) else 0) + (if a = u1 ∧ a' = u1 then 1 else 0)‖ ^ 2 =
      (if a = u0 ∧ a' = u0 then 1 else 0) + (if a = u1 ∧ a' = u1 then 1 else 0) := by
    intro a a'
    by_cases h0 : a = u0 ∧ a' = u0
    · have h1 : ¬ (a = u1 ∧ a' = u1) := by intro h1; exact hu (h0.1.symm.trans h1.1)
      rw [if_pos h0, if_neg h1, if_pos h0, if_neg h1]; simp
    · by_cases h1 : a = u1 ∧ a' = u1
      · rw [if_neg h0, if_pos h1, if_neg h0, if_pos h1]; simp
      · rw [if_neg h0, if_neg h1, if_neg h0, if_neg h1]; simp
  simp only [e, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single u0, Finset.sum_eq_single u0, Finset.sum_eq_single u1, Finset.sum_eq_single u1]
  · simp
    norm_num
  all_goals first
    | (intro h; exact absurd (Finset.mem_univ _) h)
    | (intro b _ hb; simp [hb])
    | (intro b _ hb; refine Finset.sum_eq_zero fun b' _ => ?_; simp [hb])

lemma Cex_frob (u0 u1 : U) (hu : u0 ≠ u1) (v w : V) : frobSq (Cex u0 u1 v w) = 2 := by
  unfold frobSq
  simp only [Cex_apply]
  have hne : ((u0, v) : U × V) ≠ (u1, v) := by intro h; simp at h; exact hu h
  have e : ∀ x y : U × V, ‖(if x = (u0, v) ∧ y = (u0, w) then (1 : ℂ) else 0) +
      (if x = (u1, v) ∧ y = (u1, w) then 1 else 0)‖ ^ 2 =
      (if x = (u0, v) ∧ y = (u0, w) then 1 else 0) + (if x = (u1, v) ∧ y = (u1, w) then 1 else 0) := by
    intro x y
    by_cases h0 : x = (u0, v) ∧ y = (u0, w)
    · have h1 : ¬ (x = (u1, v) ∧ y = (u1, w)) := by intro h1; exact hne (h0.1.symm.trans h1.1)
      rw [if_pos h0, if_neg h1, if_pos h0, if_neg h1]; simp
    · by_cases h1 : x = (u1, v) ∧ y = (u1, w)
      · rw [if_neg h0, if_pos h1, if_neg h0, if_pos h1]; simp
      · rw [if_neg h0, if_neg h1, if_neg h0, if_neg h1]; simp
  simp only [e, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single (u0, v), Finset.sum_eq_single (u0, w), Finset.sum_eq_single (u1, v),
    Finset.sum_eq_single (u1, w)]
  · simp; norm_num
  all_goals first
    | (intro h; exact absurd (Finset.mem_univ _) h)
    | (intro b _ hb; simp [hb])
    | (intro b _ hb; refine Finset.sum_eq_zero fun b' _ => ?_; simp [hb])

lemma Cex_trace_ne (u0 u1 : U) (v w : V) (hvw : v ≠ w) : (Cex u0 u1 v w).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, Cex_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  have z1 : ¬ (x = (u0, v) ∧ x = (u0, w)) := by
    rintro ⟨h1, h2⟩; rw [h1] at h2; simp at h2; exact hvw h2
  have z2 : ¬ (x = (u1, v) ∧ x = (u1, w)) := by
    rintro ⟨h1, h2⟩; rw [h1] at h2; simp at h2; exact hvw h2
  rw [if_neg z1, if_neg z2, add_zero]

lemma Cex_trace_eq (u0 u1 : U) (hu : u0 ≠ u1) (v : V) : (Cex u0 u1 v v).trace = 2 := by
  simp only [Matrix.trace, Matrix.diag, Cex_apply, and_self]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp; norm_num

end sharp

section trace

lemma perm4 {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (g : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, g a b c d = ∑ d, ∑ c, ∑ a, ∑ b, g a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, g a b c d = ∑ a, ∑ b, ∑ d, ∑ c, g a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ c, g a b c d := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ b, ∑ c, g a b c d := Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ c, ∑ b, g a b c d :=
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ d, ∑ c, ∑ a, ∑ b, g a b c d := Finset.sum_congr rfl fun d _ => Finset.sum_comm


variable {X : Type} [Fintype X] [DecidableEq X]

/-- `|Tr C|² ≤ 2‖C‖²` for `rank C ≤ 2` (eq. (18)). -/
lemma trace_bound (C : Matrix X X ℂ) (hC : C.rank ≤ 2) : ‖C.trace‖ ^ 2 ≤ 2 * frobSq C := by
  by_cases hX : 2 ≤ Fintype.card X
  · obtain ⟨e, d, he, rfl⟩ := decomp2 C hC hX
    have hfro : frobSq (Matrix.of fun x y => ∑ r, e r x * star (d r y)) = ∑ r, ∑ y, ‖d r y‖ ^ 2 := by
      have hc : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
        intro z; rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      apply Complex.ofReal_injective
      unfold frobSq
      push_cast
      simp only [← Complex.ofReal_pow, hc, Matrix.of_apply]
      have : ∀ x y, star (∑ r, e r x * star (d r y)) * (∑ r, e r x * star (d r y)) =
          ∑ r, ∑ r', (star (e r x) * e r' x) * (d r y * star (d r' y)) := by
        intro x y
        rw [star_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
        rw [star_mul', star_star]; ring
      simp only [this]
      have h4 : ∑ x, ∑ y, ∑ r, ∑ r', (star (e r x) * e r' x) * (d r y * star (d r' y)) =
          ∑ r, ∑ r', (∑ x, star (e r x) * e r' x) * (∑ y, d r y * star (d r' y)) := by
        rw [perm4, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
        rw [Finset.sum_mul_sum]
      rw [h4]
      simp only [he, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun y _ => ?_
      rw [mul_comm]
    have htr : (Matrix.of fun x y => ∑ r, e r x * star (d r y)).trace =
        ∑ r, ∑ x, e r x * star (d r x) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
      rw [Finset.sum_comm]
    rw [hfro, htr]
    -- |∑_r ⟨d_r, e_r⟩| ≤ ∑_r ‖d_r‖
    have hcs : ∀ r, ‖∑ x, e r x * star (d r x)‖ ^ 2 ≤ ∑ x, ‖d r x‖ ^ 2 := by
      intro r
      have h1 : ‖∑ x, e r x * star (d r x)‖ ≤ ∑ x, ‖e r x‖ * ‖d r x‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [norm_mul, norm_star]
      have h2 : (∑ x, ‖e r x‖ * ‖d r x‖) ^ 2 ≤ (∑ x, ‖e r x‖ ^ 2) * (∑ x, ‖d r x‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      have h3 : ∑ x, ‖e r x‖ ^ 2 = 1 := by
        have := he r r
        rw [if_pos rfl] at this
        have h' : ∑ x, star (e r x) * e r x = ((∑ x, ‖e r x‖ ^ 2 : ℝ) : ℂ) := by
          push_cast
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
        rw [h'] at this
        exact_mod_cast this
      rw [h3, one_mul] at h2
      have h0 : 0 ≤ ∑ x, ‖e r x‖ * ‖d r x‖ := Finset.sum_nonneg fun x _ => by positivity
      nlinarith [norm_nonneg (∑ x, e r x * star (d r x))]
    have hsum : ‖∑ r, ∑ x, e r x * star (d r x)‖ ≤
        ‖∑ x, e 0 x * star (d 0 x)‖ + ‖∑ x, e 1 x * star (d 1 x)‖ := by
      rw [Fin.sum_univ_two]; exact norm_add_le _ _
    have hF : ∑ r, ∑ y, ‖d r y‖ ^ 2 = ∑ y, ‖d 0 y‖ ^ 2 + ∑ y, ‖d 1 y‖ ^ 2 := Fin.sum_univ_two _
    rw [hF]
    have h0 := hcs 0
    have h1 := hcs 1
    have hn0 := norm_nonneg (∑ x, e 0 x * star (d 0 x))
    have hn1 := norm_nonneg (∑ x, e 1 x * star (d 1 x))
    have hs0 := norm_nonneg (∑ r, ∑ x, e r x * star (d r x))
    have hsq : ‖∑ r, ∑ x, e r x * star (d r x)‖ ^ 2 ≤
        (‖∑ x, e 0 x * star (d 0 x)‖ + ‖∑ x, e 1 x * star (d 1 x)‖) ^ 2 :=
      pow_le_pow_left₀ hs0 hsum 2
    nlinarith [sq_nonneg (‖∑ x, e 0 x * star (d 0 x)‖ - ‖∑ x, e 1 x * star (d 1 x)‖)]
  · -- `X` has at most one element
    have hsub : Subsingleton X := by
      rw [← Fintype.card_le_one_iff_subsingleton]; omega
    rcases isEmpty_or_nonempty X with hE | hNE
    · have h0 : C.trace = 0 := by simp [Matrix.trace]
      have hf : 0 ≤ frobSq C := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
      rw [h0, norm_zero]; nlinarith
    · obtain ⟨x0⟩ := hNE
      have ht : C.trace = C x0 x0 := by
        simp only [Matrix.trace, Matrix.diag]; rw [Fintype.sum_subsingleton _ x0]
      have hf : frobSq C = ‖C x0 x0‖ ^ 2 := by
        unfold frobSq; rw [Fintype.sum_subsingleton _ x0, Fintype.sum_subsingleton _ x0]
      rw [ht, hf]; nlinarith [sq_nonneg ‖C x0 x0‖]

end trace

section cp

variable {d : ℕ}

/-- The regrouped coefficient matrix on `(A₁ × A₂) × (B₁ × B₂)`. -/
def Cp (ψ : (Fin 2 → Fin d × Fin d) → ℂ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun a b => ψ ![(a.1, b.1), (a.2, b.2)]

lemma hcast (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma Cp_rank (ψ : (Fin 2 → Fin d × Fin d) → ℂ) : (Cp ψ).rank = (coeffMatrix ψ).rank := by
  have : Cp ψ = (coeffMatrix ψ).submatrix (piFinTwoEquiv (fun _ => Fin d)).symm
      (piFinTwoEquiv (fun _ => Fin d)).symm := by
    ext a b
    simp only [Cp, coeffMatrix, Matrix.submatrix_apply, Matrix.of_apply]
    congr 1
    funext k; fin_cases k <;> rfl
  rw [this, Matrix.rank_submatrix]

lemma QII_eq (ψ : (Fin 2 → Fin d × Fin d) → ℂ) :
    ∑ p0, ∑ p1, star (ψ ![p0, p1]) * ψ ![p0, p1] = ((frobSq (Cp ψ) : ℝ) : ℂ) := by
  unfold frobSq
  push_cast
  simp only [← Complex.ofReal_pow, hcast, Cp, Matrix.of_apply]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a0 _ => ?_
  rw [Finset.sum_comm]

lemma QPI_eq (ψ : (Fin 2 → Fin d × Fin d) → ℂ) :
    ∑ p1, star (∑ x, ψ ![(x, x), p1]) * (∑ x, ψ ![(x, x), p1]) = ((frobSq (tr1 (Cp ψ)) : ℝ) : ℂ) := by
  unfold frobSq
  push_cast
  simp only [← Complex.ofReal_pow, hcast, tr1, Cp, Matrix.of_apply]
  rw [Fintype.sum_prod_type]

lemma QIP_eq (ψ : (Fin 2 → Fin d × Fin d) → ℂ) :
    ∑ p0, star (∑ x, ψ ![p0, (x, x)]) * (∑ x, ψ ![p0, (x, x)]) = ((frobSq (tr2 (Cp ψ)) : ℝ) : ℂ) := by
  unfold frobSq
  push_cast
  simp only [← Complex.ofReal_pow, hcast, tr2, Cp, Matrix.of_apply]
  rw [Fintype.sum_prod_type]

lemma QPP_eq (ψ : (Fin 2 → Fin d × Fin d) → ℂ) :
    star (∑ x, ∑ y, ψ ![(x, x), (y, y)]) * (∑ x, ∑ y, ψ ![(x, x), (y, y)]) =
      ((‖(Cp ψ).trace‖ ^ 2 : ℝ) : ℂ) := by
  rw [hcast]
  have : (Cp ψ).trace = ∑ x, ∑ y, ψ ![(x, x), (y, y)] := by
    simp only [Matrix.trace, Matrix.diag, Cp, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
  rw [this]

lemma one_form (α : ℝ) (ψ : (Fin 1 → Fin d × Fin d) → ℂ) :
    star ψ ⬝ᵥ (kronPow (partialTransposeB (werner d α)) 1 *ᵥ ψ) =
      ((d : ℂ) ^ 2 + (α : ℂ) * d)⁻¹ * (((frobSq (coeffMatrix ψ) : ℝ) : ℂ) +
        (α : ℂ) * ((‖(coeffMatrix ψ).trace‖ ^ 2 : ℝ) : ℂ)) := by
  set c : ℂ := ((d : ℂ) ^ 2 + (α : ℂ) * d)⁻¹ with hc
  have hF : ((frobSq (coeffMatrix ψ) : ℝ) : ℂ) = ∑ p, star (ψ (fun _ => p)) * ψ (fun _ => p) := by
    unfold frobSq
    push_cast
    simp only [← Complex.ofReal_pow, hcast, coeffMatrix]
    rw [sum_fin1]
    simp only [sum_fin1]
    rw [Fintype.sum_prod_type]
  have hT : (coeffMatrix ψ).trace = ∑ x, ψ (fun _ => (x, x)) := by
    simp only [Matrix.trace, Matrix.diag, coeffMatrix]
    rw [sum_fin1]
  rw [hF, hT, hcast]
  simp only [dotProduct, Matrix.mulVec, kronPow, Pi.star_apply, Fin.prod_univ_one]
  rw [sum_fin1]
  have hin : ∀ p : Fin d × Fin d, ∑ x : Fin 1 → Fin d × Fin d,
      partialTransposeB (werner d α) p (x 0) * ψ x =
        ∑ q, partialTransposeB (werner d α) p q * ψ (fun _ => q) := fun p => by rw [sum_fin1]
  simp only [hin]
  simp only [ptw_apply']
  have e : ∀ p q : Fin d × Fin d, c * ((if p = q then 1 else 0) + (α : ℂ) * (Phi p * Phi q)) *
      ψ (fun _ => q) = c * ((if p = q then 1 else 0) * ψ (fun _ => q) +
        (α : ℂ) * Phi p * (Phi q * ψ (fun _ => q))) := by
    intro p q; ring
  rw [← hc]
  simp only [e, ← Finset.mul_sum, Finset.sum_add_distrib, delta_sum, diag_sum]
  have h1 : ∑ x, Phi x * star (ψ fun _ => x) = star (∑ a, ψ fun _ => (a, a)) := by
    rw [diag_sum, star_sum]
  rw [← h1]
  have h2 : c * ((∑ p, star (ψ fun _ => p) * ψ fun _ => p) +
      (α : ℂ) * ((∑ x, Phi x * star (ψ fun _ => x)) * ∑ a, ψ fun _ => (a, a))) =
      ∑ x, c * (star (ψ fun _ => x) * (ψ fun _ => x) +
        (α : ℂ) * (Phi x * star (ψ fun _ => x) * ∑ a, ψ fun _ => (a, a))) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  rw [h2]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

end cp

end T71aux

namespace T71aux

open WernerNondistill WernerTwoCopy

section final

variable {d : ℕ}

lemma coef_pos (hd : 2 ≤ d) (α : ℝ) (hα1 : -1 ≤ α) :
    0 < ((d : ℝ) ^ 2 + α * d)⁻¹ ∧ ((d : ℂ) ^ 2 + (α : ℂ) * d)⁻¹ = ((((d : ℝ) ^ 2 + α * d)⁻¹ : ℝ) : ℂ) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨inv_pos.mpr (by nlinarith), ?_⟩
  push_cast; ring

/-- The rank-two one-copy witness `|00⟩ + |11⟩`. -/
noncomputable def psi1 (u0 u1 : Fin d) : (Fin 1 → Fin d × Fin d) → ℂ := fun i =>
  ((Matrix.of fun (a : Fin 1 → Fin d) (r : Fin 2) => if a 0 = ![u0, u1] r then (1 : ℂ) else 0) *
    (Matrix.of fun (r : Fin 2) (b : Fin 1 → Fin d) => if b 0 = ![u0, u1] r then (1 : ℂ) else 0))
    (fun _ => (i 0).1) (fun _ => (i 0).2)

lemma psi1_coeff (u0 u1 : Fin d) : coeffMatrix (psi1 u0 u1) =
    (Matrix.of fun (a : Fin 1 → Fin d) (r : Fin 2) => if a 0 = ![u0, u1] r then (1 : ℂ) else 0) *
    (Matrix.of fun (r : Fin 2) (b : Fin 1 → Fin d) => if b 0 = ![u0, u1] r then (1 : ℂ) else 0) := by
  ext a b
  simp only [coeffMatrix, psi1]
  have ha : (fun _ : Fin 1 => a 0) = a := by funext k; fin_cases k; rfl
  have hb : (fun _ : Fin 1 => b 0) = b := by funext k; fin_cases k; rfl
  rw [ha, hb]

lemma psi1_entry (u0 u1 : Fin d) (a b : Fin 1 → Fin d) : coeffMatrix (psi1 u0 u1) a b =
    (if a 0 = u0 ∧ b 0 = u0 then 1 else 0) + (if a 0 = u1 ∧ b 0 = u1 then 1 else 0) := by
  rw [psi1_coeff]
  simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, ite_zero_mul_ite_zero, one_mul]
  rfl

lemma psi1_rank (u0 u1 : Fin d) : (coeffMatrix (psi1 u0 u1)).rank ≤ 2 := by
  rw [psi1_coeff]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))

lemma psi1_trace (u0 u1 : Fin d) (hu : u0 ≠ u1) : (coeffMatrix (psi1 u0 u1)).trace = 2 := by
  simp only [Matrix.trace, Matrix.diag, psi1_entry, and_self]
  rw [sum_fin1]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num

lemma psi1_frob (u0 u1 : Fin d) (hu : u0 ≠ u1) : frobSq (coeffMatrix (psi1 u0 u1)) = 2 := by
  unfold frobSq
  simp only [psi1_entry]
  have e : ∀ x y : Fin d, ‖(if x = u0 ∧ y = u0 then (1 : ℂ) else 0) +
      (if x = u1 ∧ y = u1 then 1 else 0)‖ ^ 2 =
      (if x = u0 ∧ y = u0 then 1 else 0) + (if x = u1 ∧ y = u1 then 1 else 0) := by
    intro x y
    by_cases h0 : x = u0 ∧ y = u0
    · have h1 : ¬ (x = u1 ∧ y = u1) := by intro h1; exact hu (h0.1.symm.trans h1.1)
      rw [if_pos h0, if_neg h1, if_pos h0, if_neg h1]; simp
    · by_cases h1 : x = u1 ∧ y = u1
      · rw [if_neg h0, if_pos h1, if_neg h0, if_pos h1]; simp
      · rw [if_neg h0, if_neg h1, if_neg h0, if_neg h1]; simp
  have hs : ∀ g : Fin d → Fin d → ℝ, ∑ a : Fin 1 → Fin d, ∑ b : Fin 1 → Fin d, g (a 0) (b 0) =
      ∑ x, ∑ y, g x y := by
    intro g
    rw [show (∑ a : Fin 1 → Fin d, ∑ b : Fin 1 → Fin d, g (a 0) (b 0)) =
      ∑ x, ∑ b : Fin 1 → Fin d, g x (b 0) from
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)) _ _ (fun a => rfl)]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)) _ _ (fun b => rfl)
  rw [hs (fun x y => ‖(if x = u0 ∧ y = u0 then (1 : ℂ) else 0) + (if x = u1 ∧ y = u1 then 1 else 0)‖ ^ 2)]
  simp only [e, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single u0, Finset.sum_eq_single u0, Finset.sum_eq_single u1, Finset.sum_eq_single u1]
  · simp; norm_num
  all_goals first
    | (intro h; exact absurd (Finset.mem_univ _) h)
    | (intro b _ hb; simp [hb])
    | (intro b _ hb; refine Finset.sum_eq_zero fun b' _ => ?_; simp [hb])

end final

end T71aux

open WernerNondistill WernerTwoCopy T71aux in
/-- **Theorem 7.1** (exact two-copy Werner threshold). -/
theorem solution (d : ℕ) (hd : 2 ≤ d) (α : ℝ) (hα1 : -1 ≤ α) (hα2 : α ≤ 1) :
    (¬ TwoCopyDistillable (werner d α) ↔ -1 / 2 ≤ α) ∧
      (TwoCopyDistillable (werner d α) ↔ OneCopyDistillable (werner d α)) := by
  obtain ⟨hr, hcr⟩ := coef_pos hd α hα1
  set r := ((d : ℝ) ^ 2 + α * d)⁻¹ with hr_def
  have hd1 : 1 < d := by omega
  set u0 : Fin d := ⟨0, by omega⟩ with hu0
  set u1 : Fin d := ⟨1, hd1⟩ with hu1
  have hu : u0 ≠ u1 := by
    intro h; have := congrArg Fin.val h; simp [hu0, hu1] at this
  -- two copies
  have key2 : TwoCopyDistillable (werner d α) ↔ α < -1 / 2 := by
    constructor
    · rintro ⟨ψ, hrank, hneg⟩
      by_contra hα
      push Not at hα
      rw [two_form, QII_eq, QPI_eq, QIP_eq, QPP_eq, hcr] at hneg
      have hrank' : (Cp ψ).rank ≤ 2 := by rw [Cp_rank]; exact hrank
      have h61 := (WernerNondistill.theorem_6_1 (U := Fin d) (V := Fin d)).1 (Cp ψ) hrank'
      have htb := trace_bound (Cp ψ) hrank'
      set F := frobSq (Cp ψ)
      set S1 := frobSq (tr1 (Cp ψ))
      set S2 := frobSq (tr2 (Cp ψ))
      set T2 := ‖(Cp ψ).trace‖ ^ 2
      have hS1 : 0 ≤ S1 := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
      have hS2 : 0 ≤ S2 := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
      have hT2 : 0 ≤ T2 := sq_nonneg _
      have hF : 0 ≤ F := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
      have hre : (((r : ℝ) : ℂ) ^ 2 * (((F : ℝ) : ℂ) + (α : ℂ) * (((S1 : ℝ) : ℂ) + ((S2 : ℝ) : ℂ)) +
          (α : ℂ) ^ 2 * ((T2 : ℝ) : ℂ))).re = r ^ 2 * (F + α * (S1 + S2) + α ^ 2 * T2) := by
        have : ((r : ℝ) : ℂ) ^ 2 * (((F : ℝ) : ℂ) + (α : ℂ) * (((S1 : ℝ) : ℂ) + ((S2 : ℝ) : ℂ)) +
            (α : ℂ) ^ 2 * ((T2 : ℝ) : ℂ)) = ((r ^ 2 * (F + α * (S1 + S2) + α ^ 2 * T2) : ℝ) : ℂ) := by
          push_cast; ring
        rw [this, Complex.ofReal_re]
      rw [hre] at hneg
      have hq : 0 ≤ F + α * (S1 + S2) + α ^ 2 * T2 := by
        rcases le_or_gt 0 α with h0 | h0
        · positivity
        · have h1 : α * (2 * F + 1 / 2 * T2) ≤ α * (S1 + S2) := mul_le_mul_of_nonpos_left h61 h0.le
          have hc : α / 2 + α ^ 2 ≤ 0 := by nlinarith
          have h2 : (α / 2 + α ^ 2) * T2 ≥ (α / 2 + α ^ 2) * (2 * F) :=
            mul_le_mul_of_nonpos_left htb hc
          have h3 : 0 ≤ (1 + α) * (1 + 2 * α) * F :=
            mul_nonneg (mul_nonneg (by linarith) (by linarith)) hF
          nlinarith [h1, h2, h3]
      have := mul_nonneg (sq_nonneg r) hq
      linarith
    · intro hα
      set ψ : (Fin 2 → Fin d × Fin d) → ℂ := fun i =>
        Cex u0 u1 u0 u1 ((i 0).1, (i 1).1) ((i 0).2, (i 1).2) with hψ
      have hCp : Cp ψ = Cex u0 u1 u0 u1 := by
        ext a b; simp [Cp, hψ]
      refine ⟨ψ, ?_, ?_⟩
      · rw [← Cp_rank, hCp]; exact Cex_rank _ _ _ _
      · rw [two_form, QII_eq, QPI_eq, QIP_eq, QPP_eq, hCp, Cex_frob _ _ hu, Cex_tr1 _ _ hu,
          Cex_tr2_ne _ _ _ _ hu, Cex_trace_ne _ _ _ _ hu, hcr]
        have : ((r : ℝ) : ℂ) ^ 2 * (((2 : ℝ) : ℂ) + (α : ℂ) * (((4 : ℝ) : ℂ) + ((0 : ℝ) : ℂ)) +
            (α : ℂ) ^ 2 * ((‖(0 : ℂ)‖ ^ 2 : ℝ) : ℂ)) = ((r ^ 2 * (2 + 4 * α) : ℝ) : ℂ) := by
          rw [norm_zero]; push_cast; ring
        rw [this, Complex.ofReal_re]
        have : 2 + 4 * α < 0 := by linarith
        nlinarith [sq_pos_of_pos hr]
  -- one copy
  have key1 : OneCopyDistillable (werner d α) ↔ α < -1 / 2 := by
    constructor
    · rintro ⟨ψ, hrank, hneg⟩
      by_contra hα
      push Not at hα
      rw [one_form, hcr] at hneg
      have htb := trace_bound (coeffMatrix ψ) hrank
      set F := frobSq (coeffMatrix ψ)
      set T2 := ‖(coeffMatrix ψ).trace‖ ^ 2
      have hT2 : 0 ≤ T2 := sq_nonneg _
      have hF : 0 ≤ F := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
      have hre : (((r : ℝ) : ℂ) * (((F : ℝ) : ℂ) + (α : ℂ) * ((T2 : ℝ) : ℂ))).re =
          r * (F + α * T2) := by
        have : ((r : ℝ) : ℂ) * (((F : ℝ) : ℂ) + (α : ℂ) * ((T2 : ℝ) : ℂ)) =
            ((r * (F + α * T2) : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.ofReal_re]
      rw [hre] at hneg
      have hq : 0 ≤ F + α * T2 := by
        rcases le_or_gt 0 α with h0 | h0
        · positivity
        · nlinarith [mul_le_mul_of_nonpos_left htb h0.le]
      have := mul_nonneg hr.le hq
      linarith
    · intro hα
      refine ⟨psi1 u0 u1, psi1_rank u0 u1, ?_⟩
      rw [one_form, psi1_frob _ _ hu, psi1_trace _ _ hu, hcr]
      have : ((r : ℝ) : ℂ) * (((2 : ℝ) : ℂ) + (α : ℂ) * ((‖(2 : ℂ)‖ ^ 2 : ℝ) : ℂ)) =
          ((r * (2 + 4 * α) : ℝ) : ℂ) := by
        have h2 : ‖(2 : ℂ)‖ = 2 := by simp
        rw [h2]; push_cast; ring
      rw [this, Complex.ofReal_re]
      have : 2 + 4 * α < 0 := by linarith
      nlinarith
  refine ⟨?_, ?_⟩
  · rw [key2, not_lt]
  · rw [key2, key1]
