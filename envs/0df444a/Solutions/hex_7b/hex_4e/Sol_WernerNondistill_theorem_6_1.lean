-- Prove2me | solution 1 for WernerNondistill.theorem_6_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:35:41.444704+00:00
-- url     : https://prove2.me/submissions/9b9f003f-e562-420d-9548-34f541618b07

import Mathlib
import Definitions.hex_6f.hex_41.Def_WernerTwoCopy_PartialTrace
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics
import Definitions.hex_33.hex_9c.Def_WernerNondistill_QubitMarginal
import Theorems.hex_f0.hex_0b.Thm_WernerNondistill_proposition_5_1

open Matrix
open scoped ComplexOrder

namespace T61aux

open WernerNondistill WernerTwoCopy

section hside

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

lemma embUQ_form (ψ δ : (U × V) × Fin 2 → ℂ) :
    star δ ⬝ᵥ (embUQ ψ *ᵥ δ) =
      ∑ s, ∑ t, ∑ u, ∑ u', (∑ v, star (δ ((u, v), s)) * δ ((u', v), t)) *
        (∑ w, ψ ((u, w), s) * star (ψ ((u', w), t))) := by
  set S : U → Fin 2 → U → Fin 2 → ℂ := fun u s u' t => ∑ w, ψ ((u, w), s) * star (ψ ((u', w), t))
    with hS
  have h1 : star δ ⬝ᵥ (embUQ ψ *ᵥ δ) =
      ∑ u, ∑ v, ∑ s, ∑ u', ∑ t, star (δ ((u, v), s)) * S u s u' t * δ ((u', v), t) := by
    simp only [dotProduct, Matrix.mulVec, embUQ, Matrix.of_apply, Pi.star_apply]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [Finset.sum_eq_single v]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [if_pos rfl]
      simp only [hS]
      ring
    · intro v' _ hv'
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [if_neg (Ne.symm hv'), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  calc ∑ u, ∑ v, ∑ s, ∑ u', ∑ t, star (δ ((u, v), s)) * S u s u' t * δ ((u', v), t)
      = ∑ u, ∑ s, ∑ v, ∑ u', ∑ t, star (δ ((u, v), s)) * S u s u' t * δ ((u', v), t) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ s, ∑ u, ∑ v, ∑ u', ∑ t, star (δ ((u, v), s)) * S u s u' t * δ ((u', v), t) :=
        Finset.sum_comm
    _ = ∑ s, ∑ u, ∑ v, ∑ t, ∑ u', star (δ ((u, v), s)) * S u s u' t * δ ((u', v), t) :=
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ =>
          Finset.sum_congr rfl fun v _ => Finset.sum_comm
    _ = ∑ s, ∑ u, ∑ t, ∑ v, ∑ u', star (δ ((u, v), s)) * S u s u' t * δ ((u', v), t) :=
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ s, ∑ t, ∑ u, ∑ v, ∑ u', star (δ ((u, v), s)) * S u s u' t * δ ((u', v), t) :=
        Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ s, ∑ t, ∑ u, ∑ u', ∑ v, star (δ ((u, v), s)) * S u s u' t * δ ((u', v), t) :=
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
          Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => ?_
        ring

lemma embVQ_form (ψ δ : (U × V) × Fin 2 → ℂ) :
    star δ ⬝ᵥ (embVQ ψ *ᵥ δ) =
      ∑ s, ∑ t, ∑ v, ∑ v', (∑ u, star (δ ((u, v), s)) * δ ((u, v'), t)) *
        (∑ w, ψ ((w, v), s) * star (ψ ((w, v'), t))) := by
  set S : V → Fin 2 → V → Fin 2 → ℂ := fun v s v' t => ∑ w, ψ ((w, v), s) * star (ψ ((w, v'), t))
    with hS
  have h1 : star δ ⬝ᵥ (embVQ ψ *ᵥ δ) =
      ∑ u, ∑ v, ∑ s, ∑ v', ∑ t, star (δ ((u, v), s)) * S v s v' t * δ ((u, v'), t) := by
    simp only [dotProduct, Matrix.mulVec, embVQ, Matrix.of_apply, Pi.star_apply]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    rw [Finset.sum_eq_single u]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [if_pos rfl]
      simp only [hS]
      ring
    · intro u' _ hu'
      rw [mul_eq_zero]; right
      refine Finset.sum_eq_zero fun v' _ => Finset.sum_eq_zero fun t _ => ?_
      rw [if_neg (Ne.symm hu'), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  calc ∑ u, ∑ v, ∑ s, ∑ v', ∑ t, star (δ ((u, v), s)) * S v s v' t * δ ((u, v'), t)
      = ∑ u, ∑ s, ∑ v, ∑ v', ∑ t, star (δ ((u, v), s)) * S v s v' t * δ ((u, v'), t) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ s, ∑ u, ∑ v, ∑ v', ∑ t, star (δ ((u, v), s)) * S v s v' t * δ ((u, v'), t) :=
        Finset.sum_comm
    _ = ∑ s, ∑ u, ∑ v, ∑ t, ∑ v', star (δ ((u, v), s)) * S v s v' t * δ ((u, v'), t) :=
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ =>
          Finset.sum_congr rfl fun v _ => Finset.sum_comm
    _ = ∑ s, ∑ u, ∑ t, ∑ v, ∑ v', star (δ ((u, v), s)) * S v s v' t * δ ((u, v'), t) :=
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ s, ∑ t, ∑ u, ∑ v, ∑ v', star (δ ((u, v), s)) * S v s v' t * δ ((u, v'), t) :=
        Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ s, ∑ t, ∑ v, ∑ u, ∑ v', star (δ ((u, v), s)) * S v s v' t * δ ((u, v'), t) :=
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => Finset.sum_comm
    _ = ∑ s, ∑ t, ∑ v, ∑ v', ∑ u, star (δ ((u, v), s)) * S v s v' t * δ ((u, v'), t) :=
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
          Finset.sum_congr rfl fun v _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
          Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        ring

end hside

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

section ident

lemma comm4 {A X1 X2 X3 X4 : Type} [Fintype A] [Fintype X1] [Fintype X2] [Fintype X3]
    [Fintype X4] (g : A → X1 → X2 → X3 → X4 → ℂ) :
    ∑ a, ∑ x1, ∑ x2, ∑ x3, ∑ x4, g a x1 x2 x3 x4 = ∑ x1, ∑ x2, ∑ x3, ∑ x4, ∑ a, g a x1 x2 x3 x4 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x2 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x3 _ => ?_
  rw [Finset.sum_comm]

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

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
variable (e d : Fin 2 → U × V → ℂ)

lemma hn_cast (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma tr1_form :
    ((frobSq (tr1 (Matrix.of fun x y => ∑ r, e r x * star (d r y))) : ℝ) : ℂ) =
      ∑ s, ∑ t, ∑ u, ∑ u', (∑ v, star (d s (u, v)) * d t (u', v)) *
        (∑ w, e s (u, w) * star (e t (u', w))) := by
  set T : Fin 2 → Fin 2 → U → U → V → V → ℂ := fun s t u u' v w =>
    star (d s (u, v)) * d t (u', v) * (e s (u, w) * star (e t (u', w))) with hT
  have hrhs : ∑ s, ∑ t, ∑ u, ∑ u', (∑ v, star (d s (u, v)) * d t (u', v)) *
      (∑ w, e s (u, w) * star (e t (u', w))) = ∑ s, ∑ t, ∑ u, ∑ u', ∑ v, ∑ w, T s t u u' v w := by
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
    rw [Finset.sum_mul_sum]
  rw [hrhs]
  unfold frobSq
  push_cast
  simp only [← Complex.ofReal_pow, hn_cast, tr1, Matrix.of_apply]
  have hinner : ∀ b b' : V, star (∑ a, ∑ r, e r (a, b) * star (d r (a, b'))) *
      (∑ a, ∑ r, e r (a, b) * star (d r (a, b'))) = ∑ s, ∑ t, ∑ a, ∑ a', T t s a' a b' b := by
    intro b b'
    rw [star_sum, Finset.sum_mul_sum]
    simp only [star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    rw [perm4]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    simp only [hT]
    ring
  simp only [hinner]
  -- reorder ∑ b ∑ b' ∑ s ∑ t ∑ a ∑ a' → ∑ s ∑ t ∑ a ∑ a' ∑ b ∑ b'
  have r1 : ∀ b : V, ∑ b', ∑ s, ∑ t, ∑ a, ∑ a', T t s a' a b' b =
      ∑ s, ∑ t, ∑ a, ∑ a', ∑ b', T t s a' a b' b := fun b => comm4 _
  simp only [r1]
  rw [comm4 (fun b s t a a' => ∑ b', T t s a' a b' b)]
  -- swap s,t ; a,a' ; b,b'
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

lemma tr2_form :
    ((frobSq (tr2 (Matrix.of fun x y => ∑ r, e r x * star (d r y))) : ℝ) : ℂ) =
      ∑ s, ∑ t, ∑ v, ∑ v', (∑ u, star (d s (u, v)) * d t (u, v')) *
        (∑ w, e s (w, v) * star (e t (w, v'))) := by
  set T : Fin 2 → Fin 2 → V → V → U → U → ℂ := fun s t v v' u w =>
    star (d s (u, v)) * d t (u, v') * (e s (w, v) * star (e t (w, v'))) with hT
  have hrhs : ∑ s, ∑ t, ∑ v, ∑ v', (∑ u, star (d s (u, v)) * d t (u, v')) *
      (∑ w, e s (w, v) * star (e t (w, v'))) = ∑ s, ∑ t, ∑ v, ∑ v', ∑ u, ∑ w, T s t v v' u w := by
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => ?_
    rw [Finset.sum_mul_sum]
  rw [hrhs]
  unfold frobSq
  push_cast
  simp only [← Complex.ofReal_pow, hn_cast, tr2, Matrix.of_apply]
  have hinner : ∀ a a' : U, star (∑ b, ∑ r, e r (a, b) * star (d r (a', b))) *
      (∑ b, ∑ r, e r (a, b) * star (d r (a', b))) = ∑ s, ∑ t, ∑ b, ∑ b', T t s b' b a' a := by
    intro a a'
    rw [star_sum, Finset.sum_mul_sum]
    simp only [star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    rw [perm4]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    simp only [hT]
    ring
  simp only [hinner]
  have r1 : ∀ a : U, ∑ a', ∑ s, ∑ t, ∑ b, ∑ b', T t s b' b a' a =
      ∑ s, ∑ t, ∑ b, ∑ b', ∑ a', T t s b' b a' a := fun a => comm4 _
  simp only [r1]
  rw [comm4 (fun a s t b b' => ∑ a', T t s b' b a' a)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]

end ident

section part1

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

/-- The rank-two inequality (69) when `dim(U ⊗ V) ≥ 2`. -/
lemma ineq_main (e d : Fin 2 → U × V → ℂ)
    (he : ∀ r s : Fin 2, ∑ x, star (e r x) * e s x = if r = s then 1 else 0) :
    frobSq (tr1 (Matrix.of fun x y => ∑ r, e r x * star (d r y))) +
      frobSq (tr2 (Matrix.of fun x y => ∑ r, e r x * star (d r y))) ≤
      2 * frobSq (Matrix.of fun x y => ∑ r, e r x * star (d r y)) +
        1 / 2 * ‖(Matrix.of fun x y => ∑ r, e r x * star (d r y)).trace‖ ^ 2 := by
  set C : Matrix (U × V) (U × V) ℂ := Matrix.of fun x y => ∑ r, e r x * star (d r y) with hC
  set c0 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with hc0
  have hc0s : star c0 * c0 = 1 / 2 := by
    rw [hc0, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; push_cast; ring
  have hc0r : star c0 = c0 := by rw [hc0, Complex.star_def, Complex.conj_ofReal]
  set ψ : (U × V) × Fin 2 → ℂ := fun q => e q.2 q.1 * c0 with hψ
  set δ : (U × V) × Fin 2 → ℂ := fun q => d q.2 q.1 with hδ
  set ip := ∑ s, ∑ x, star (e s x) * d s x with hip
  have hsum2 : ∀ f : (U × V) × Fin 2 → ℂ, ∑ q, f q = ∑ s, ∑ x, f (x, s) := by
    intro f; rw [Fintype.sum_prod_type, Finset.sum_comm]
  -- admissibility of ψ
  have hadm : IsAdmissible ψ := by
    refine ⟨?_, ?_⟩
    · unfold vecNormSq
      have : ∀ q, ‖ψ q‖ ^ 2 = (star (ψ q) * ψ q).re := by
        intro q; rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_re]
      simp only [this]
      rw [← Complex.re_sum, hsum2]
      have h2 : ∀ s, ∑ x, star (ψ (x, s)) * ψ (x, s) = 1 / 2 := by
        intro s
        have : ∑ x, star (ψ (x, s)) * ψ (x, s) = (star c0 * c0) * ∑ x, star (e s x) * e s x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
          simp only [hψ, star_mul']; ring
        rw [this, he, if_pos rfl, hc0s, mul_one]
      simp only [h2, Fin.sum_univ_two]; norm_num
    · ext s t
      simp only [qubitMarginal, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have : ∑ x, ψ (x, s) * star (ψ (x, t)) = (star c0 * c0) * star (∑ x, star (e s x) * e t x) := by
        rw [star_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
        simp only [hψ, star_mul', star_star]; ring
      rw [this, he, hc0s]
      by_cases hst : s = t
      · subst hst; simp
      · simp [hst]
  have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
    (WernerNondistill.proposition_5_1 ψ hadm)).2 δ
  -- evaluate the quadratic form
  have hI : star δ ⬝ᵥ δ = ((frobSq C : ℝ) : ℂ) := by
    have h1 : star δ ⬝ᵥ δ = ∑ s, ∑ x, star (d s x) * d s x := by
      rw [show star δ ⬝ᵥ δ = ∑ q, star (δ q) * δ q from rfl, hsum2]
    rw [h1]
    unfold frobSq
    push_cast
    simp only [← Complex.ofReal_pow, hn_cast, hC, Matrix.of_apply]
    -- ∑ x ∑ y star(∑ r e r x star(d r y)) * (∑ r' ...) = ∑ s ∑ y star (d s y) d s y
    have : ∀ x y, star (∑ r, e r x * star (d r y)) * (∑ r, e r x * star (d r y)) =
        ∑ r, ∑ r', (star (e r x) * e r' x) * (d r y * star (d r' y)) := by
      intro x y
      rw [star_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
      rw [star_mul', star_star]; ring
    simp only [this]
    rw [perm4]
    have h2 : ∀ r' r : Fin 2, ∑ x, ∑ y, (star (e r x) * e r' x) * (d r y * star (d r' y)) =
        (∑ x, star (e r x) * e r' x) * (∑ y, d r y * star (d r' y)) :=
      fun r' r => (Finset.sum_mul_sum _ _ _ _).symm
    simp only [h2, he, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  have hP : star δ ⬝ᵥ (pureProj ψ *ᵥ δ) = (1 / 2 : ℂ) * (ip * star ip) := by
    have hc : ∑ q, star (ψ q) * δ q = c0 * ip := by
      rw [hsum2, hip, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hψ, hδ, star_mul', hc0r]; ring
    have h1 : star δ ⬝ᵥ (pureProj ψ *ᵥ δ) = star (∑ q, star (ψ q) * δ q) * ∑ q, star (ψ q) * δ q := by
      have e1 : star (∑ q, star (ψ q) * δ q) = ∑ p, star (δ p) * ψ p := by
        rw [star_sum]; refine Finset.sum_congr rfl fun p _ => ?_; rw [star_mul', star_star, mul_comm]
      rw [e1, Finset.sum_mul]
      simp only [dotProduct, Matrix.mulVec, pureProj, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      ring
    rw [h1, hc, star_mul', hc0r]
    have : c0 * c0 = 1 / 2 := by rw [← hc0s, hc0r]
    linear_combination (star ip * ip) * this
  have htr : ‖C.trace‖ ^ 2 = ‖ip‖ ^ 2 := by
    have : C.trace = star ip := by
      simp only [Matrix.trace, Matrix.diag, hC, Matrix.of_apply, hip, star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      try (refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ => ?_; ring)
    rw [this, norm_star]
  have hU : star δ ⬝ᵥ (embUQ ψ *ᵥ δ) = (1 / 2 : ℂ) * ((frobSq (tr1 C) : ℝ) : ℂ) := by
    rw [embUQ_form, hC, tr1_form, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u' _ => ?_
    have : ∑ w, ψ ((u, w), s) * star (ψ ((u', w), t)) =
        (1 / 2 : ℂ) * ∑ w, e s (u, w) * star (e t (u', w)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [hψ, star_mul', hc0r]
      have : c0 * c0 = 1 / 2 := by rw [← hc0s, hc0r]
      linear_combination (e s (u, w) * star (e t (u', w))) * this
    rw [this]
    simp only [hδ]
    ring
  have hV : star δ ⬝ᵥ (embVQ ψ *ᵥ δ) = (1 / 2 : ℂ) * ((frobSq (tr2 C) : ℝ) : ℂ) := by
    rw [embVQ_form, hC, tr2_form, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v' _ => ?_
    have : ∑ w, ψ ((w, v), s) * star (ψ ((w, v'), t)) =
        (1 / 2 : ℂ) * ∑ w, e s (w, v) * star (e t (w, v')) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [hψ, star_mul', hc0r]
      have : c0 * c0 = 1 / 2 := by rw [← hc0s, hc0r]
      linear_combination (e s (w, v) * star (e t (w, v'))) * this
    rw [this]
    simp only [hδ]
    ring
  have hform : star δ ⬝ᵥ (Hpsi ψ *ᵥ δ) = ((frobSq C + 1 / 4 * ‖ip‖ ^ 2 - 1 / 2 * frobSq (tr1 C) -
      1 / 2 * frobSq (tr2 C) : ℝ) : ℂ) := by
    unfold Hpsi
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, dotProduct_sub, dotProduct_sub, dotProduct_add, dotProduct_smul,
      smul_eq_mul, hI, hP, hU, hV]
    rw [mul_comm ip, ← hn_cast]
    push_cast; ring
  rw [hform] at hpsd
  have h0 := Complex.zero_le_real.mp hpsd
  rw [htr]
  linarith

lemma ineq_small (hX : ¬ 2 ≤ Fintype.card (U × V)) (C : Matrix (U × V) (U × V) ℂ) :
    frobSq (tr1 C) + frobSq (tr2 C) ≤ 2 * frobSq C + 1 / 2 * ‖C.trace‖ ^ 2 := by
  have hF0 : 0 ≤ frobSq C := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have hT0 : 0 ≤ 1 / 2 * ‖C.trace‖ ^ 2 := by positivity
  have hsub : Subsingleton (U × V) := by
    rw [← Fintype.card_le_one_iff_subsingleton]; omega
  rcases isEmpty_or_nonempty U with hU | hU
  · have h1 : frobSq (tr1 C) = 0 := by
      unfold frobSq tr1; simp
    have h2 : frobSq (tr2 C) = 0 := by
      unfold frobSq; simp
    linarith
  rcases isEmpty_or_nonempty V with hV | hV
  · have h1 : frobSq (tr1 C) = 0 := by
      unfold frobSq; simp
    have h2 : frobSq (tr2 C) = 0 := by
      unfold frobSq tr2; simp
    linarith
  obtain ⟨a0⟩ := hU
  obtain ⟨b0⟩ := hV
  have sU : Subsingleton U := ⟨fun a a' => by
    have := Subsingleton.elim ((a, b0) : U × V) (a', b0); simpa using this⟩
  have sV : Subsingleton V := ⟨fun b b' => by
    have := Subsingleton.elim ((a0, b) : U × V) (a0, b'); simpa using this⟩
  have hfC : frobSq C = ‖C (a0, b0) (a0, b0)‖ ^ 2 := by
    unfold frobSq
    rw [Fintype.sum_subsingleton _ (a0, b0), Fintype.sum_subsingleton _ (a0, b0)]
  have h1 : frobSq (tr1 C) = frobSq C := by
    rw [hfC]; unfold frobSq tr1
    rw [Fintype.sum_subsingleton _ b0, Fintype.sum_subsingleton _ b0, Fintype.sum_subsingleton _ a0]
  have h2 : frobSq (tr2 C) = frobSq C := by
    rw [hfC]; unfold frobSq tr2
    rw [Fintype.sum_subsingleton _ a0, Fintype.sum_subsingleton _ a0, Fintype.sum_subsingleton _ b0]
  rw [h1, h2]; linarith

end part1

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

end T61aux

open WernerNondistill WernerTwoCopy T61aux in
/-- **Theorem 6.1** (sharp rank-two partial-trace inequality). -/
theorem solution {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] :
    (∀ C : Matrix (U × V) (U × V) ℂ, C.rank ≤ 2 →
      frobSq (tr1 C) + frobSq (tr2 C) ≤ 2 * frobSq C + 1 / 2 * ‖C.trace‖ ^ 2) ∧
    (2 ≤ Fintype.card U → 2 ≤ Fintype.card V →
      (∀ a b : ℝ, a < 2 → ∃ C : Matrix (U × V) (U × V) ℂ, C.rank ≤ 2 ∧ C.trace = 0 ∧
        a * frobSq C + b * ‖C.trace‖ ^ 2 < frobSq (tr1 C) + frobSq (tr2 C)) ∧
      (∀ b : ℝ, b < 1 / 2 → ∃ C : Matrix (U × V) (U × V) ℂ, C.rank ≤ 2 ∧
        2 * frobSq C + b * ‖C.trace‖ ^ 2 < frobSq (tr1 C) + frobSq (tr2 C))) := by
  refine ⟨fun C hC => ?_, fun hU hV => ?_⟩
  · by_cases hX : 2 ≤ Fintype.card (U × V)
    · obtain ⟨e, d, he, rfl⟩ := decomp2 C hC hX
      exact ineq_main e d he
    · exact ineq_small hX C
  · obtain ⟨u0, u1, hu⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card U)
    obtain ⟨v0, v1, hv⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
    refine ⟨fun a b ha => ⟨Cex u0 u1 v0 v1, Cex_rank _ _ _ _, Cex_trace_ne _ _ _ _ hv, ?_⟩,
      fun b hb => ⟨Cex u0 u1 v0 v0, Cex_rank _ _ _ _, ?_⟩⟩
    · rw [Cex_frob _ _ hu, Cex_trace_ne _ _ _ _ hv, Cex_tr1 _ _ hu, Cex_tr2_ne _ _ _ _ hv]
      simp; linarith
    · rw [Cex_frob _ _ hu, Cex_trace_eq _ _ hu, Cex_tr1 _ _ hu, Cex_tr2_eq _ _ hu]
      have : ‖(2 : ℂ)‖ = 2 := by simp
      rw [this]; nlinarith
