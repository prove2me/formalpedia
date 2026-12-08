-- Prove2me | solution 1 for CityRegev.lhl
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:31:47.413389+00:00
-- url     : https://prove2.me/submissions/2cc00748-8d5f-418b-9f5e-c594b0e6c741

import Mathlib
import Definitions.hex_39.hex_38.Def_CityRegev

/-!
# Leftover hash lemma core for `x ↦ A x`, `A` uniform over `ZMod q`, `x` binary

Namespace-agnostic, no probability definitions: everything is stated with `Finset.card` and
real sums, for an arbitrary modulus `q ≥ 1` (`[NeZero q]`, composite allowed) and arbitrary
finite index types `ι` (rows) and `κ` (columns).
-/

namespace LHLZMod

open Matrix

section Fiber

variable {q : ℕ} [NeZero q] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- If `d` has a unit entry, all fibres of `A ↦ A d` have the same size. -/
lemma card_mulVec_eq (d : κ → ZMod q) (j : κ) (hu : IsUnit (d j)) (v : ι → ZMod q) :
    (Finset.univ.filter fun A : Matrix ι κ (ZMod q) => A *ᵥ d = v).card
      = (Finset.univ.filter fun A : Matrix ι κ (ZMod q) => A *ᵥ d = 0).card := by
  obtain ⟨u, hu⟩ := hu
  let S : Matrix ι κ (ZMod q) := fun i c => if c = j then v i * (↑u⁻¹ : ZMod q) else 0
  have hS : S *ᵥ d = v := by
    ext i
    simp only [S, Matrix.mulVec, dotProduct, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [← hu, mul_assoc, Units.inv_mul, mul_one]
  symm
  refine Finset.card_equiv (Equiv.addRight S) (fun A => ?_)
  simp [Matrix.add_mulVec, hS]

/-- If `d` has a unit entry, `#{A : A d = 0} · q^|ι| = #matrices`. -/
lemma card_mulVec_zero (d : κ → ZMod q) (j : κ) (hu : IsUnit (d j)) :
    (Finset.univ.filter fun A : Matrix ι κ (ZMod q) => A *ᵥ d = 0).card * q ^ Fintype.card ι
      = Fintype.card (Matrix ι κ (ZMod q)) := by
  have h := Finset.card_eq_sum_card_fiberwise (f := fun A : Matrix ι κ (ZMod q) => A *ᵥ d)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  rw [Finset.card_univ] at h
  rw [h, Finset.sum_congr rfl (fun v _ => card_mulVec_eq d j hu v), Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Fintype.card_fun, ZMod.card, mul_comm]

/-- `{0,1}` encoding of a Boolean vector in `ZMod q`. -/
def enc (q : ℕ) (r : κ → Bool) : κ → ZMod q := fun c => if r c then 1 else 0

/-- Universality of `A ↦ A r` on binary inputs (any modulus). -/
lemma card_coll_pair (r r' : κ → Bool) :
    (Finset.univ.filter fun A : Matrix ι κ (ZMod q) => A *ᵥ enc q r = A *ᵥ enc q r').card
        * q ^ Fintype.card ι
      ≤ (if r = r' then q ^ Fintype.card ι * Fintype.card (Matrix ι κ (ZMod q)) else 0)
        + Fintype.card (Matrix ι κ (ZMod q)) := by
  by_cases h : r = r'
  · subst h
    simp [Finset.card_univ, mul_comm]
  · obtain ⟨j, hj⟩ : ∃ j, r j ≠ r' j := Function.ne_iff.mp h
    have hu : IsUnit ((enc q r - enc q r') j) := by
      simp only [enc, Pi.sub_apply]
      cases hr : r j <;> cases hr' : r' j <;> simp_all
    have hset : (Finset.univ.filter fun A : Matrix ι κ (ZMod q) =>
        A *ᵥ enc q r = A *ᵥ enc q r')
        = (Finset.univ.filter fun A : Matrix ι κ (ZMod q) => A *ᵥ (enc q r - enc q r') = 0) := by
      ext A; simp [Matrix.mulVec_sub, sub_eq_zero]
    rw [hset, card_mulVec_zero _ j hu]
    simp [h]

end Fiber

section Counting

/-- `∑_v #{s : h s = v}² = #{(s, s') : h s = h s'}`. -/
lemma sum_sq_card_fiber {S V : Type*} [Fintype S] [Fintype V] [DecidableEq V] (h : S → V) :
    ∑ v : V, (Finset.univ.filter fun s : S => h s = v).card ^ 2
      = (Finset.univ.filter fun p : S × S => h p.1 = h p.2).card := by
  have h1 : ∀ v : V, (Finset.univ.filter fun s : S => h s = v).card ^ 2
      = ∑ s ∈ Finset.univ.filter (fun s : S => h s = v),
          (Finset.univ.filter fun s' : S => h s' = h s).card := by
    intro v
    rw [Finset.sum_congr rfl (g := fun _ => (Finset.univ.filter fun s : S => h s = v).card)
      (fun s hs => by rw [(Finset.mem_filter.mp hs).2])]
    rw [Finset.sum_const, smul_eq_mul, sq]
  rw [Finset.sum_congr rfl (fun v _ => h1 v),
    Finset.sum_fiberwise (s := Finset.univ) (g := h)
      (f := fun s => (Finset.univ.filter fun s' : S => h s' = h s).card)]
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun s' _ => ?_)
  simp only [eq_comm]

variable {q : ℕ} [NeZero q] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Total collision count:
`q^|ι| · ∑_A ∑_v #{r : A r = v}² ≤ 2^|κ| · q^|ι| · N + 4^|κ| · N`, `N = #matrices`. -/
lemma sum_sq_le :
    q ^ Fintype.card ι * ∑ A : Matrix ι κ (ZMod q), ∑ v : ι → ZMod q,
        (Finset.univ.filter fun r : κ → Bool => A *ᵥ enc q r = v).card ^ 2
      ≤ 2 ^ Fintype.card κ * (q ^ Fintype.card ι * Fintype.card (Matrix ι κ (ZMod q)))
        + (2 ^ Fintype.card κ) ^ 2 * Fintype.card (Matrix ι κ (ZMod q)) := by
  have h1 : ∑ A : Matrix ι κ (ZMod q), ∑ v : ι → ZMod q,
        (Finset.univ.filter fun r : κ → Bool => A *ᵥ enc q r = v).card ^ 2
      = ∑ p : (κ → Bool) × (κ → Bool),
        (Finset.univ.filter fun A : Matrix ι κ (ZMod q) =>
          A *ᵥ enc q p.1 = A *ᵥ enc q p.2).card := by
    simp_rw [sum_sq_card_fiber, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [h1, Finset.mul_sum]
  calc ∑ p : (κ → Bool) × (κ → Bool), q ^ Fintype.card ι *
        (Finset.univ.filter fun A : Matrix ι κ (ZMod q) =>
          A *ᵥ enc q p.1 = A *ᵥ enc q p.2).card
      ≤ ∑ p : (κ → Bool) × (κ → Bool),
        ((if p.1 = p.2 then q ^ Fintype.card ι * Fintype.card (Matrix ι κ (ZMod q)) else 0)
          + Fintype.card (Matrix ι κ (ZMod q))) := by
        refine Finset.sum_le_sum (fun p _ => ?_)
        rw [mul_comm]; exact card_coll_pair p.1 p.2
    _ = _ := by
        rw [Finset.sum_add_distrib, Fintype.sum_prod_type]
        simp [Finset.card_univ, sq]

end Counting

section Real

/-- Cauchy–Schwarz: `∑ |a| ≤ √(|X| · ∑ a²)`. -/
lemma sum_abs_le_sqrt {X : Type*} [Fintype X] (a : X → ℝ) :
    ∑ x, |a x| ≤ Real.sqrt (Fintype.card X * ∑ x, a x ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun x => |a x|)
  simpa [sq_abs, Finset.card_univ] using this

variable {q : ℕ} [NeZero q] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- **Leftover hash lemma, conditional (`ℓ₁`) form.**  With
`D_A(v) = Pr_r[A r = v]` for uniform binary `r ∈ {0,1}^κ`,
`∑_A ∑_v |D_A(v) − q^{-|ι|}| ≤ N · √(q^|ι| / 2^|κ|)`, where `N` is the number of matrices.
Dividing by `2N` gives `SD((A, A r), (A, u)) ≤ ½ √(q^|ι| / 2^|κ|)`. -/
theorem lhl_core :
    ∑ A : Matrix ι κ (ZMod q), ∑ v : ι → ZMod q,
        |((Finset.univ.filter fun r : κ → Bool => A *ᵥ enc q r = v).card : ℝ)
            / 2 ^ Fintype.card κ - 1 / (q : ℝ) ^ Fintype.card ι|
      ≤ (Fintype.card (Matrix ι κ (ZMod q)) : ℝ)
        * Real.sqrt ((q : ℝ) ^ Fintype.card ι / 2 ^ Fintype.card κ) := by
  set Qn : ℝ := (q : ℝ) ^ Fintype.card ι with hQn
  set T : ℝ := (2 : ℝ) ^ Fintype.card κ with hT
  set N : ℝ := (Fintype.card (Matrix ι κ (ZMod q)) : ℝ) with hN
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hQpos : 0 < Qn := by positivity
  have hTpos : 0 < T := by positivity
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set c : Matrix ι κ (ZMod q) → (ι → ZMod q) → ℕ :=
    fun A v => (Finset.univ.filter fun r : κ → Bool => A *ᵥ enc q r = v).card with hc
  -- ∑_v c A v = 2^|κ|
  have hsum1 : ∀ A, ∑ v, (c A v : ℝ) = T := by
    intro A
    have h := Finset.card_eq_sum_card_fiberwise (f := fun r : κ → Bool => A *ᵥ enc q r)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool] at h
    have h' : ((2 ^ Fintype.card κ : ℕ) : ℝ) = ((∑ v, c A v : ℕ) : ℝ) := by
      rw [h]
    push_cast at h'
    rw [hT, h']
  -- collision bound in ℝ
  have hcoll : Qn * ∑ A, ∑ v, (c A v : ℝ) ^ 2 ≤ T * (Qn * N) + T ^ 2 * N := by
    have h := sum_sq_le (q := q) (ι := ι) (κ := κ)
    have h' := (Nat.cast_le (α := ℝ)).mpr h
    push_cast at h'
    exact h'
  -- per-A second moment
  have hA : ∀ A, ∑ v, ((c A v : ℝ) / T - 1 / Qn) ^ 2 = (∑ v, (c A v : ℝ) ^ 2) / T ^ 2 - 1 / Qn := by
    intro A
    have e : ∀ v, ((c A v : ℝ) / T - 1 / Qn) ^ 2
        = (c A v : ℝ) ^ 2 / T ^ 2 - 2 / (Qn * T) * (c A v : ℝ) + 1 / Qn ^ 2 := by
      intro v; field_simp; ring
    rw [Finset.sum_congr rfl (fun v _ => e v), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsum1, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, ZMod.card, nsmul_eq_mul]
    push_cast
    rw [← hQn]
    field_simp
    ring
  have htot : ∑ x : Matrix ι κ (ZMod q) × (ι → ZMod q), ((c x.1 x.2 : ℝ) / T - 1 / Qn) ^ 2
      ≤ N / T := by
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl (fun A _ => hA A), Finset.sum_sub_distrib,
      ← Finset.sum_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN]
    have h2 : ∑ A, ∑ v, (c A v : ℝ) ^ 2 ≤ (T * (Qn * N) + T ^ 2 * N) / Qn := by
      rw [le_div_iff₀ hQpos, mul_comm]; exact hcoll
    have h3 : (∑ A, ∑ v, (c A v : ℝ) ^ 2) / T ^ 2 ≤ (T * (Qn * N) + T ^ 2 * N) / Qn / T ^ 2 :=
      div_le_div_of_nonneg_right h2 (by positivity)
    have h4 : (T * (Qn * N) + T ^ 2 * N) / Qn / T ^ 2 = N / T + N * (1 / Qn) := by
      field_simp
    linarith
  have hcs := sum_abs_le_sqrt (fun x : Matrix ι κ (ZMod q) × (ι → ZMod q) =>
    (c x.1 x.2 : ℝ) / T - 1 / Qn)
  rw [Fintype.sum_prod_type] at hcs
  refine hcs.trans ?_
  have hcard : (Fintype.card (Matrix ι κ (ZMod q) × (ι → ZMod q)) : ℝ) = N * Qn := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card]; push_cast; rfl
  rw [hcard]
  calc Real.sqrt (N * Qn * ∑ x : Matrix ι κ (ZMod q) × (ι → ZMod q),
          ((c x.1 x.2 : ℝ) / T - 1 / Qn) ^ 2)
      ≤ Real.sqrt (N * Qn * (N / T)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left htot (by positivity))
    _ = N * Real.sqrt (Qn / T) := by
        rw [show N * Qn * (N / T) = N ^ 2 * (Qn / T) by ring, Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq hN0]

end Real

section Product

/-- **Product distributions.** For probability vectors `D`, `U` on `V` and a finite index
type `C`: `∑_y |∏_c D(y c) − ∏_c U(y c)| ≤ |C| · ∑_v |D v − U v|`. -/
theorem prod_dist_le {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (D U : V → ℝ) (hD : ∀ v, 0 ≤ D v) (hU : ∀ v, 0 ≤ U v)
    (hD1 : ∑ v, D v = 1) (hU1 : ∑ v, U v = 1) :
    ∑ y : C → V, |∏ c, D (y c) - ∏ c, U (y c)| ≤ (Fintype.card C : ℝ) * ∑ v, |D v - U v| := by
  set δ := ∑ v, |D v - U v| with hδ
  let hyb : Finset C → (C → V) → ℝ := fun s y => ∏ c, (if c ∈ s then D (y c) else U (y c))
  have step : ∀ (a : C) (s : Finset C), a ∉ s →
      ∑ y : C → V, |hyb (insert a s) y - hyb s y| = δ := by
    intro a s has
    let h : C → V → ℝ := fun c v =>
      if c = a then |D v - U v| else (if c ∈ s then D v else U v)
    have e : ∀ y : C → V, |hyb (insert a s) y - hyb s y| = ∏ c, h c (y c) := by
      intro y
      set P := ∏ c ∈ Finset.univ.erase a, (if c ∈ s then D (y c) else U (y c)) with hP
      have hP0 : 0 ≤ P := Finset.prod_nonneg (fun c _ => by split_ifs <;> [exact hD _; exact hU _])
      have e1 : hyb (insert a s) y = D (y a) * P := by
        simp only [hyb]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
        simp only [Finset.mem_insert, true_or, if_true]
        congr 1
        refine Finset.prod_congr rfl (fun c hc => ?_)
        have : c ≠ a := (Finset.mem_erase.mp hc).1
        simp [this]
      have e2 : hyb s y = U (y a) * P := by
        simp only [hyb]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
        simp [has, hP]
      have e3 : ∏ c, h c (y c) = |D (y a) - U (y a)| * P := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
        simp only [h, if_true]
        congr 1
        refine Finset.prod_congr rfl (fun c hc => ?_)
        have : c ≠ a := (Finset.mem_erase.mp hc).1
        simp [this]
      rw [e1, e2, e3, ← sub_mul, abs_mul, abs_of_nonneg hP0]
    rw [Finset.sum_congr rfl (fun y _ => e y)]
    have := Finset.prod_univ_sum (fun _ : C => (Finset.univ : Finset V)) h
    rw [Fintype.piFinset_univ] at this
    rw [← this]
    have hs : ∀ c, ∑ v, h c v = if c = a then δ else 1 := by
      intro c
      by_cases hca : c = a
      · simp [h, hca, hδ]
      · by_cases hcs : c ∈ s <;> simp [h, hca, hcs, hD1, hU1]
    rw [Finset.prod_congr rfl (fun c _ => hs c)]
    simp
  have ind : ∀ s : Finset C, ∑ y : C → V, |hyb s y - hyb ∅ y| ≤ (s.card : ℝ) * δ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      calc ∑ y : C → V, |hyb (insert a s) y - hyb ∅ y|
          ≤ ∑ y : C → V, (|hyb (insert a s) y - hyb s y| + |hyb s y - hyb ∅ y|) :=
            Finset.sum_le_sum (fun y _ => abs_sub_le _ _ _)
        _ = δ + ∑ y : C → V, |hyb s y - hyb ∅ y| := by
            rw [Finset.sum_add_distrib, step a s has]
        _ ≤ δ + (s.card : ℝ) * δ := by linarith
        _ = ((insert a s).card : ℝ) * δ := by
            rw [Finset.card_insert_of_notMem has]; push_cast; ring
  have := ind Finset.univ
  simpa [hyb, Finset.card_univ] using this

end Product

end LHLZMod

namespace CityRegevSol

open CityRegev Matrix

lemma prob_id {X : Type*} [Fintype X] [DecidableEq X] (x : X) :
    prob (fun y : X => y = x) = 1 / (Fintype.card X : ℝ) := by
  unfold prob
  congr 1
  rw [Finset.card_eq_one.mpr ⟨x, by ext y; simp⟩]
  simp

lemma prob_pair {M S Y : Type*} [Fintype M] [Fintype S] [DecidableEq M] [DecidableEq Y]
    (h : M → S → Y) (A : M) (y : Y) :
    prob (fun p : M × S => (p.1, h p.1 p.2) = (A, y))
      = ((Finset.univ.filter fun s : S => h A s = y).card : ℝ)
          / ((Fintype.card M : ℝ) * (Fintype.card S : ℝ)) := by
  unfold prob
  rw [Fintype.card_prod, Nat.cast_mul]
  congr 2
  refine Finset.card_nbij' Prod.snd (fun s => (A, s)) ?_ ?_ ?_ ?_
  · rintro ⟨A', s⟩ hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Prod.mk.injEq] at hp ⊢
    obtain ⟨rfl, hp⟩ := hp; exact hp
  · intro s hs
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Prod.mk.injEq] at hs ⊢
    exact hs
  · rintro ⟨A', s⟩ hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Prod.mk.injEq] at hp ⊢
    exact ⟨hp.1.symm, trivial⟩
  · intro s _; rfl

/-- transpose as an equivalence. -/
def tE (q k m : ℕ) : Matrix (Fin m) (Fin k) (ZMod q) ≃ Matrix (Fin k) (Fin m) (ZMod q) where
  toFun A := Aᵀ
  invFun A := Aᵀ
  left_inv A := Matrix.transpose_transpose A
  right_inv A := Matrix.transpose_transpose A

theorem lhl' (q k m : ℕ) [NeZero q] :
    sd (fun w : Matrix (Fin m) (Fin k) (ZMod q) × (Fin m → Bool) => (w.1, bvec w.2 ᵥ* w.1))
        (fun w : Matrix (Fin m) (Fin k) (ZMod q) × (Fin k → ZMod q) => w) ≤
      (1 / 2) * Real.sqrt ((q : ℝ) ^ k / 2 ^ m) := by
  set N : ℝ := (Fintype.card (Matrix (Fin m) (Fin k) (ZMod q)) : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hcardV : (Fintype.card (Fin k → ZMod q) : ℝ) = (q : ℝ) ^ k := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; rfl
  have hcardM' : (Fintype.card (Matrix (Fin k) (Fin m) (ZMod q)) : ℝ) = N := by
    rw [hN, Fintype.card_congr (tE q k m)]
  unfold sd
  rw [Fintype.sum_prod_type]
  show (1 / 2) * (∑ A : Matrix (Fin m) (Fin k) (ZMod q), ∑ v : Fin k → ZMod q,
      |prob (fun w : Matrix (Fin m) (Fin k) (ZMod q) × (Fin m → Bool) =>
          (w.1, bvec w.2 ᵥ* w.1) = (A, v))
        - prob (fun w : Matrix (Fin m) (Fin k) (ZMod q) × (Fin k → ZMod q) => w = (A, v))|) ≤ _
  have e : ∀ (A : Matrix (Fin m) (Fin k) (ZMod q)) (v : Fin k → ZMod q),
      |prob (fun w : Matrix (Fin m) (Fin k) (ZMod q) × (Fin m → Bool) =>
          (w.1, bvec w.2 ᵥ* w.1) = (A, v))
        - prob (fun w : Matrix (Fin m) (Fin k) (ZMod q) × (Fin k → ZMod q) => w = (A, v))|
      = (1 / N) * |((Finset.univ.filter fun r : Fin m → Bool =>
            (tE q k m A) *ᵥ LHLZMod.enc q r = v).card : ℝ) / 2 ^ m - 1 / (q : ℝ) ^ k| := by
    intro A v
    rw [prob_pair (fun (A : Matrix (Fin m) (Fin k) (ZMod q)) (r : Fin m → Bool) => bvec r ᵥ* A) A v,
      prob_id, Fintype.card_prod, Nat.cast_mul, hcardV, ← hN,
      ← abs_of_pos (show (0 : ℝ) < 1 / N by positivity), ← abs_mul]
    congr 1
    have hf : (Finset.univ.filter fun r : Fin m → Bool => bvec r ᵥ* A = v)
        = (Finset.univ.filter fun r : Fin m → Bool => (tE q k m A) *ᵥ LHLZMod.enc q r = v) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, tE, Equiv.coe_fn_mk,
        Matrix.mulVec_transpose]
      rfl
    rw [hf, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    field_simp
  simp_rw [e, ← Finset.mul_sum]
  have h := LHLZMod.lhl_core (q := q) (ι := Fin k) (κ := Fin m)
  simp only [Fintype.card_fin] at h
  rw [hcardM'] at h
  have hre : ∑ A : Matrix (Fin m) (Fin k) (ZMod q), ∑ v : Fin k → ZMod q,
        |((Finset.univ.filter fun r : Fin m → Bool =>
            (tE q k m A) *ᵥ LHLZMod.enc q r = v).card : ℝ) / 2 ^ m - 1 / (q : ℝ) ^ k|
      = ∑ A : Matrix (Fin k) (Fin m) (ZMod q), ∑ v : Fin k → ZMod q,
        |((Finset.univ.filter fun r : Fin m → Bool =>
            A *ᵥ LHLZMod.enc q r = v).card : ℝ) / 2 ^ m - 1 / (q : ℝ) ^ k| :=
    Fintype.sum_equiv (tE q k m) _ _ (fun A => rfl)
  rw [hre]
  have h3 : (1 / N) * (∑ A : Matrix (Fin k) (Fin m) (ZMod q), ∑ v : Fin k → ZMod q,
        |((Finset.univ.filter fun r : Fin m → Bool =>
            A *ᵥ LHLZMod.enc q r = v).card : ℝ) / 2 ^ m - 1 / (q : ℝ) ^ k|)
      ≤ Real.sqrt ((q : ℝ) ^ k / 2 ^ m) := by
    rw [one_div, inv_mul_le_iff₀ hNpos]; exact h
  linarith

end CityRegevSol

open CityRegev Matrix in
theorem solution (q k m : ℕ) [NeZero q] :
    sd (fun w : Matrix (Fin m) (Fin k) (ZMod q) × (Fin m → Bool) => (w.1, bvec w.2 ᵥ* w.1))
        (fun w : Matrix (Fin m) (Fin k) (ZMod q) × (Fin k → ZMod q) => w) ≤
      (1 / 2) * Real.sqrt ((q : ℝ) ^ k / 2 ^ m) :=
  CityRegevSol.lhl' q k m
