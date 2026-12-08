-- Prove2me | solution 1 for CityGadget.trapdoor_uniform
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:31:50.994903+00:00
-- url     : https://prove2.me/submissions/4300d70f-ec67-4be2-b388-3ace748a0596

import Mathlib
import Definitions.hex_f0.hex_e3.Def_CityGadget

/-!
# Leftover hash lemma core for `x ↦ A x`, `A` uniform over `ZMod q`, `x` binary

Namespace-agnostic, no probability definitions: everything is stated with `Finset.card` and
real sums, for an arbitrary modulus `q ≥ 1` (`[NeZero q]`, composite allowed) and arbitrary
finite index types `ι` (rows) and `κ` (columns).
-/

namespace LHLCore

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

end LHLCore

namespace CityGadget

open Matrix

/-! ### `pmfOf` / `SD` calculus -/

lemma s_pmf_id {X : Type*} [Fintype X] [DecidableEq X] (x : X) :
    pmfOf (fun y : X => y) x = 1 / (Fintype.card X : ℝ) := by
  simp [pmfOf, Finset.filter_eq']

lemma s_pmf_pair {M S Y : Type*} [Fintype M] [Fintype S] [DecidableEq M] [DecidableEq Y]
    (h : M → S → Y) (A : M) (y : Y) :
    pmfOf (fun p : M × S => (p.1, h p.1 p.2)) (A, y)
      = ((Finset.univ.filter fun s : S => h A s = y).card : ℝ)
          / ((Fintype.card M : ℝ) * (Fintype.card S : ℝ)) := by
  unfold pmfOf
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

lemma s_sd_equiv {Ω X X' : Type*} [Fintype Ω] [Fintype X] [Fintype X'] [DecidableEq X]
    [DecidableEq X'] (F : X ≃ X') (f : Ω → X) :
    SD (fun ω => F (f ω)) (fun x' : X' => x') = SD f (fun x : X => x) := by
  unfold SD
  congr 1
  rw [← F.sum_comp]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [s_pmf_id, s_pmf_id, Fintype.card_congr F]
  congr 2
  unfold pmfOf
  congr 3
  ext ω; simp

/-! ### One column -/

lemma s_enc {k mbar : ℕ} (r : Fin mbar → Bool) :
    castVec k (fun i => bitZ (r i)) = LHLCore.enc (2 ^ k) r := by
  funext i
  cases h : r i <;> simp [castVec, bitZ, LHLCore.enc, h]

/-- conditional distribution of `Ā r` given `Ā`. -/
noncomputable def sD (n k mbar : ℕ) (A : Matrix (Fin n) (Fin mbar) (Zq k)) (v : Fin n → Zq k) : ℝ :=
  ((Finset.univ.filter fun r : Fin mbar → Bool =>
      A *ᵥ castVec k (fun i => bitZ (r i)) = v).card : ℝ) / 2 ^ mbar

lemma s_core (n k mbar : ℕ) :
    ∑ A : Matrix (Fin n) (Fin mbar) (Zq k), ∑ v : Fin n → Zq k,
        |sD n k mbar A v - 1 / ((2 : ℝ) ^ k) ^ n|
      ≤ (Fintype.card (Matrix (Fin n) (Fin mbar) (Zq k)) : ℝ)
        * Real.sqrt (((2 : ℝ) ^ k) ^ n / 2 ^ mbar) := by
  have h := LHLCore.lhl_core (q := 2 ^ k) (ι := Fin n) (κ := Fin mbar)
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h
  simpa only [sD, s_enc] using h

lemma s_sD_nonneg (n k mbar : ℕ) (A : Matrix (Fin n) (Fin mbar) (Zq k)) (v : Fin n → Zq k) :
    0 ≤ sD n k mbar A v := by unfold sD; positivity

lemma s_sD_sum (n k mbar : ℕ) (A : Matrix (Fin n) (Fin mbar) (Zq k)) :
    ∑ v, sD n k mbar A v = 1 := by
  unfold sD
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun r : Fin mbar → Bool => A *ᵥ castVec k (fun i => bitZ (r i)))
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  rw [← h, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  exact div_self (by positivity)

lemma s_cardV (n k : ℕ) : (Fintype.card (Fin n → Zq k) : ℝ) = ((2 : ℝ) ^ k) ^ n := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; rfl

lemma s_cardM_pos (n k mbar : ℕ) :
    (0 : ℝ) < (Fintype.card (Matrix (Fin n) (Fin mbar) (Zq k)) : ℝ) := by
  exact_mod_cast Fintype.card_pos

lemma s_lhl_column (n k mbar : ℕ) :
    SD (fun p : Matrix (Fin n) (Fin mbar) (Zq k) × (Fin mbar → Bool) =>
          (p.1, p.1 *ᵥ castVec k (fun i => bitZ (p.2 i))))
       (fun p : Matrix (Fin n) (Fin mbar) (Zq k) × (Fin n → Zq k) => p)
      ≤ lhlBound n k mbar := by
  set N : ℝ := (Fintype.card (Matrix (Fin n) (Fin mbar) (Zq k)) : ℝ) with hN
  have hNpos : 0 < N := s_cardM_pos n k mbar
  unfold SD lhlBound
  rw [Fintype.sum_prod_type]
  have e : ∀ (A : Matrix (Fin n) (Fin mbar) (Zq k)) (v : Fin n → Zq k),
      |pmfOf (fun p : Matrix (Fin n) (Fin mbar) (Zq k) × (Fin mbar → Bool) =>
          (p.1, p.1 *ᵥ castVec k (fun i => bitZ (p.2 i)))) (A, v)
        - pmfOf (fun p : Matrix (Fin n) (Fin mbar) (Zq k) × (Fin n → Zq k) => p) (A, v)|
      = (1 / N) * |sD n k mbar A v - 1 / ((2 : ℝ) ^ k) ^ n| := by
    intro A v
    rw [s_pmf_pair (fun (A : Matrix (Fin n) (Fin mbar) (Zq k)) (r : Fin mbar → Bool) =>
        A *ᵥ castVec k (fun i => bitZ (r i))) A v, s_pmf_id, Fintype.card_prod, Nat.cast_mul,
      s_cardV, ← hN, ← abs_of_pos (show (0 : ℝ) < 1 / N by positivity), ← abs_mul]
    congr 1
    unfold sD
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    field_simp
  simp_rw [e, ← Finset.mul_sum]
  have h := s_core n k mbar
  rw [← hN] at h
  have : (1 / N) * (∑ A : Matrix (Fin n) (Fin mbar) (Zq k), ∑ v : Fin n → Zq k,
        |sD n k mbar A v - 1 / ((2 : ℝ) ^ k) ^ n|) ≤ Real.sqrt (((2 : ℝ) ^ k) ^ n / 2 ^ mbar) := by
    rw [one_div, inv_mul_le_iff₀ hNpos]; exact h
  linarith

/-! ### All columns -/

lemma s_mul_col {n k mbar : ℕ} {C : Type*} (A : Matrix (Fin n) (Fin mbar) (Zq k))
    (Rb : Matrix (Fin mbar) C Bool) (i : Fin n) (c : C) :
    (A * castMat k (bitMat Rb)) i c = (A *ᵥ castVec k (fun j => bitZ (Rb j c))) i := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, castMat, bitMat, castVec]

lemma s_card_mat {n k mbar : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (A : Matrix (Fin n) (Fin mbar) (Zq k)) (Y : Matrix (Fin n) C (Zq k)) :
    ((Finset.univ.filter fun Rb : Matrix (Fin mbar) C Bool =>
        A * castMat k (bitMat Rb) = Y).card : ℝ) / ((2 : ℝ) ^ mbar) ^ Fintype.card C
      = ∏ c, sD n k mbar A (fun i => Y i c) := by
  unfold sD
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, ← Nat.cast_prod,
    ← Fintype.card_piFinset]
  congr 2
  refine Finset.card_equiv (Equiv.piComm (fun _ _ => Bool)) (fun Rb => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
  constructor
  · intro h c
    funext i
    rw [← h]; exact (s_mul_col A Rb i c).symm
  · intro h
    ext i c
    rw [s_mul_col]; exact congrFun (h c) i

/-- columns of a matrix. -/
def sCols (ι C R : Type) : Matrix ι C R ≃ (C → ι → R) := Equiv.piComm (fun _ _ => R)

lemma s_lhl_matrix_gen (n k mbar : ℕ) (C : Type) [Fintype C] [DecidableEq C] :
    SD (fun p : Matrix (Fin n) (Fin mbar) (Zq k) × Matrix (Fin mbar) C Bool =>
          (p.1, p.1 * castMat k (bitMat p.2)))
       (fun p : Matrix (Fin n) (Fin mbar) (Zq k) × Matrix (Fin n) C (Zq k) => p)
      ≤ (Fintype.card C : ℝ) * lhlBound n k mbar := by
  set N : ℝ := (Fintype.card (Matrix (Fin n) (Fin mbar) (Zq k)) : ℝ) with hN
  have hNpos : 0 < N := s_cardM_pos n k mbar
  set u : ℝ := 1 / ((2 : ℝ) ^ k) ^ n with hu
  have hcardY : (Fintype.card (Matrix (Fin n) C (Zq k)) : ℝ)
      = (((2 : ℝ) ^ k) ^ n) ^ Fintype.card C := by
    rw [Fintype.card_congr (sCols (Fin n) C (Zq k)), Fintype.card_fun,
      Nat.cast_pow, s_cardV]
  have hcardR : (Fintype.card (Matrix (Fin mbar) C Bool) : ℝ)
      = ((2 : ℝ) ^ mbar) ^ Fintype.card C := by
    rw [Fintype.card_congr (sCols (Fin mbar) C Bool), Fintype.card_fun,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast; rfl
  unfold SD lhlBound
  rw [Fintype.sum_prod_type]
  have e : ∀ (A : Matrix (Fin n) (Fin mbar) (Zq k)) (Y : Matrix (Fin n) C (Zq k)),
      |pmfOf (fun p : Matrix (Fin n) (Fin mbar) (Zq k) × Matrix (Fin mbar) C Bool =>
          (p.1, p.1 * castMat k (bitMat p.2))) (A, Y)
        - pmfOf (fun p : Matrix (Fin n) (Fin mbar) (Zq k) × Matrix (Fin n) C (Zq k) => p) (A, Y)|
      = (1 / N) * |∏ c, sD n k mbar A (fun i => Y i c) - ∏ _c : C, u| := by
    intro A Y
    rw [s_pmf_pair (fun (A : Matrix (Fin n) (Fin mbar) (Zq k)) (Rb : Matrix (Fin mbar) C Bool) =>
        A * castMat k (bitMat Rb)) A Y, s_pmf_id, Fintype.card_prod, Nat.cast_mul,
      hcardY, hcardR, ← hN, ← abs_of_pos (show (0 : ℝ) < 1 / N by positivity), ← abs_mul]
    congr 1
    have := s_card_mat A Y
    rw [← this, Finset.prod_const, Finset.card_univ, hu, _root_.one_div_pow]
    field_simp
  simp_rw [e, ← Finset.mul_sum]
  have hA : ∀ A : Matrix (Fin n) (Fin mbar) (Zq k),
      ∑ Y : Matrix (Fin n) C (Zq k),
        |∏ c, sD n k mbar A (fun i => Y i c) - ∏ _c : C, u|
      ≤ (Fintype.card C : ℝ) * ∑ v : Fin n → Zq k, |sD n k mbar A v - u| := by
    intro A
    rw [Fintype.sum_equiv (sCols (Fin n) C (Zq k))
      (fun Y : Matrix (Fin n) C (Zq k) => |∏ c, sD n k mbar A (fun i => Y i c) - ∏ _c : C, u|)
      (fun y : C → Fin n → Zq k => |∏ c, sD n k mbar A (y c) - ∏ _c : C, u|) (fun Y => rfl)]
    refine LHLCore.prod_dist_le (C := C) (sD n k mbar A) (fun _ => u) (s_sD_nonneg n k mbar A)
      (fun _ => by positivity) (s_sD_sum n k mbar A) ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, s_cardV, hu]
    field_simp
  have h := s_core n k mbar
  rw [← hN, ← hu] at h
  have h2 : ∑ A : Matrix (Fin n) (Fin mbar) (Zq k), ∑ Y : Matrix (Fin n) C (Zq k),
        |∏ c, sD n k mbar A (fun i => Y i c) - ∏ _c : C, u|
      ≤ (Fintype.card C : ℝ) * (N * Real.sqrt (((2 : ℝ) ^ k) ^ n / 2 ^ mbar)) := by
    calc _ ≤ ∑ A : Matrix (Fin n) (Fin mbar) (Zq k),
          (Fintype.card C : ℝ) * ∑ v : Fin n → Zq k, |sD n k mbar A v - u| :=
          Finset.sum_le_sum (fun A _ => hA A)
      _ = (Fintype.card C : ℝ) * ∑ A : Matrix (Fin n) (Fin mbar) (Zq k),
          ∑ v : Fin n → Zq k, |sD n k mbar A v - u| := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
  have h3 : (1 / N) * (∑ A : Matrix (Fin n) (Fin mbar) (Zq k), ∑ Y : Matrix (Fin n) C (Zq k),
        |∏ c, sD n k mbar A (fun i => Y i c) - ∏ _c : C, u|)
      ≤ (Fintype.card C : ℝ) * Real.sqrt (((2 : ℝ) ^ k) ^ n / 2 ^ mbar) := by
    rw [one_div, inv_mul_le_iff₀ hNpos]
    calc _ ≤ _ := h2
      _ = _ := by ring
  calc _ ≤ 1 / 2 * ((Fintype.card C : ℝ) * Real.sqrt (((2 : ℝ) ^ k) ^ n / 2 ^ mbar)) :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ = _ := by ring

lemma s_lhl_matrix (n k mbar : ℕ) :
    SD (fun p : Matrix (Fin n) (Fin mbar) (Zq k) × Matrix (Fin mbar) (Fin n × Fin k) Bool =>
          (p.1, p.1 * castMat k (bitMat p.2)))
       (fun p : Matrix (Fin n) (Fin mbar) (Zq k) × Matrix (Fin n) (Fin n × Fin k) (Zq k) => p)
      ≤ (n * k : ℝ) * lhlBound n k mbar := by
  have h := s_lhl_matrix_gen n k mbar (Fin n × Fin k)
  simpa [Fintype.card_prod] using h

/-- the bijection `(Ā, X) ↦ [Ā | H·G − X]`. -/
def sF (n k mbar : ℕ) (H : Matrix (Fin n) (Fin n) (Zq k)) :
    Matrix (Fin n) (Fin mbar) (Zq k) × Matrix (Fin n) (Fin n × Fin k) (Zq k) ≃
      Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin k)) (Zq k) where
  toFun p := Matrix.fromCols p.1 (H * G n k - p.2)
  invFun U := (U.toCols₁, H * G n k - U.toCols₂)
  left_inv p := by simp
  right_inv U := by simp

lemma s_trapdoor_uniform (n k mbar : ℕ) (H : Matrix (Fin n) (Fin n) (Zq k)) :
    SD (fun p : Matrix (Fin n) (Fin mbar) (Zq k) × Matrix (Fin mbar) (Fin n × Fin k) Bool =>
          trapA p.1 (bitMat p.2) H)
       (fun U : Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin k)) (Zq k) => U)
      ≤ (n * k : ℝ) * lhlBound n k mbar := by
  have h := s_sd_equiv (sF n k mbar H)
    (fun p : Matrix (Fin n) (Fin mbar) (Zq k) × Matrix (Fin mbar) (Fin n × Fin k) Bool =>
          (p.1, p.1 * castMat k (bitMat p.2)))
  have h2 : (fun p : Matrix (Fin n) (Fin mbar) (Zq k) × Matrix (Fin mbar) (Fin n × Fin k) Bool =>
      trapA p.1 (bitMat p.2) H) = (fun ω => sF n k mbar H ((fun p :
        Matrix (Fin n) (Fin mbar) (Zq k) × Matrix (Fin mbar) (Fin n × Fin k) Bool =>
          (p.1, p.1 * castMat k (bitMat p.2))) ω)) := rfl
  rw [h2, h]
  exact s_lhl_matrix n k mbar

end CityGadget

open CityGadget Matrix in
theorem solution (n k mbar : ℕ) (H : Matrix (Fin n) (Fin n) (Zq k)) :
    SD (fun p : Matrix (Fin n) (Fin mbar) (Zq k) × Matrix (Fin mbar) (Fin n × Fin k) Bool =>
          trapA p.1 (bitMat p.2) H)
       (fun U : Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin k)) (Zq k) => U)
      ≤ (n * k : ℝ) * lhlBound n k mbar :=
  CityGadget.s_trapdoor_uniform n k mbar H
