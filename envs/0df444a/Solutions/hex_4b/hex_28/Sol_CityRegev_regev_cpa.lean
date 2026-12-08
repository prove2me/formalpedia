-- Prove2me | solution 1 for CityRegev.regev_cpa
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:31:49.97792+00:00
-- url     : https://prove2.me/submissions/1773eb91-9bb2-4777-ac0b-6825cd8d92ba

import Mathlib
import Definitions.hex_39.hex_38.Def_CityRegev

namespace CityRegevSol

open CityRegev Matrix

lemma prob_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = (∑ ω, if E ω then (1 : ℝ) else 0) / (Fintype.card Ω : ℝ) := by
  unfold prob
  rw [Finset.sum_boole]
  congr!

lemma prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (F : Ω → Prop)
    (E : Ω' → Prop) (h : ∀ ω, F ω ↔ E (e ω)) : prob F = prob E := by
  classical
  rw [prob_eq_sum, prob_eq_sum, Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun ω => by simp [h ω])

lemma prob_congr {Ω : Type*} [Fintype Ω] (F E : Ω → Prop) (h : ∀ ω, F ω ↔ E ω) :
    prob F = prob E := by
  have : F = E := funext fun ω => propext (h ω)
  rw [this]

lemma prob_guess {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Bool → Ω → Bool) :
    prob (fun w : Bool × Ω => (f w.1 w.2 == w.1) = true) =
      1 / 2 + (prob (fun ω => f true ω = true) - prob (fun ω => f false ω = true)) / 2 := by
  classical
  simp only [prob_eq_sum, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.card_prod,
    Fintype.card_bool]
  have h : ∀ ω, (if (f false ω == false) = true then (1 : ℝ) else 0)
      = 1 - (if f false ω = true then 1 else 0) := by
    intro ω; cases f false ω <;> simp
  have h' : ∀ ω, (if (f true ω == true) = true then (1 : ℝ) else 0)
      = (if f true ω = true then 1 else 0) := by
    intro ω; cases f true ω <;> simp
  simp only [h, h', Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  have hN : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  push_cast
  field_simp
  ring

/-- guessing lemma with a reindexing of the coin space. -/
lemma prob_guess' {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [Nonempty Ω'] (e : Ω ≃ Bool × Ω')
    (F : Ω → Prop) (f : Bool → Ω' → Bool)
    (h : ∀ ω, F ω ↔ (f (e ω).1 (e ω).2 == (e ω).1) = true) :
    prob F = 1 / 2 + (prob (fun ω => f true ω = true) - prob (fun ω => f false ω = true)) / 2 := by
  rw [← prob_guess f]
  exact prob_equiv e F _ h

lemma sum_fiber {Ω Z : Type*} [Fintype Ω] [Fintype Z] [DecidableEq Z] (X : Ω → Z) (g : Z → ℝ) :
    ∑ ω, g (X ω) = ∑ z, g z * (∑ ω, if X ω = z then (1 : ℝ) else 0) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  simp

lemma sum_prob_eq_one {Ω Z : Type*} [Fintype Ω] [Nonempty Ω] [Fintype Z] (X : Ω → Z) :
    ∑ z, prob (fun ω => X ω = z) = 1 := by
  classical
  simp_rw [prob_eq_sum]
  rw [← Finset.sum_div]
  have h := sum_fiber X (fun _ => (1 : ℝ))
  simp only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  rw [← h]
  have hN : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact div_self hN

lemma prob_test {Γ Ω Z : Type*} [Fintype Γ] [Fintype Ω] [Fintype Z] (X : Ω → Z)
    (D : Γ → Z → Bool) :
    prob (fun w : Γ × Ω => D w.1 (X w.2) = true)
      = (∑ γ, ∑ z, (if D γ z = true then (1 : ℝ) else 0) * prob (fun ω => X ω = z))
          / (Fintype.card Γ : ℝ) := by
  classical
  rw [prob_eq_sum, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_comm, ← div_div]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  dsimp only
  rw [sum_fiber X (fun z => if D γ z = true then (1 : ℝ) else 0), Finset.sum_div]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [prob_eq_sum, mul_div_assoc]

lemma half_bound {Z : Type*} [Fintype Z] (g d : Z → ℝ) (hg0 : ∀ z, 0 ≤ g z) (hg1 : ∀ z, g z ≤ 1)
    (hd : ∑ z, d z = 0) : |∑ z, g z * d z| ≤ (1 / 2) * ∑ z, |d z| := by
  have h1 : |∑ z, g z * d z| ≤ ∑ z, g z * |d z| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [abs_mul, abs_of_nonneg (hg0 z)]
  have h2 : |∑ z, (1 - g z) * d z| ≤ ∑ z, (1 - g z) * |d z| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [abs_mul, abs_of_nonneg (by linarith [hg1 z])]
  have h3 : ∑ z, (1 - g z) * d z = -∑ z, g z * d z := by
    simp_rw [sub_mul, one_mul]
    rw [Finset.sum_sub_distrib, hd]; ring
  rw [h3, abs_neg] at h2
  have h4 : ∑ z, g z * |d z| + ∑ z, (1 - g z) * |d z| = ∑ z, |d z| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun z _ => by ring)
  linarith

lemma sd_nonneg {Ω₁ Ω₂ Z : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype Z]
    (X : Ω₁ → Z) (Y : Ω₂ → Z) : 0 ≤ sd X Y := by
  unfold sd
  have : 0 ≤ ∑ z, |prob (fun ω => X ω = z) - prob (fun ω => Y ω = z)| :=
    Finset.sum_nonneg (fun z _ => abs_nonneg _)
  linarith

theorem adv_le_sd' {Ω₁ Ω₂ Γ Z : Type*} [Fintype Ω₁] [Nonempty Ω₁] [Fintype Ω₂] [Nonempty Ω₂]
    [Fintype Γ] [Fintype Z] (X : Ω₁ → Z) (Y : Ω₂ → Z) (D : Γ → Z → Bool) :
    |prob (fun w : Γ × Ω₁ => D w.1 (X w.2) = true) -
        prob (fun w : Γ × Ω₂ => D w.1 (Y w.2) = true)| ≤ sd X Y := by
  classical
  rw [prob_test X D, prob_test Y D, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
    Nat.abs_cast]
  have hγ : ∀ γ, |∑ z, (if D γ z = true then (1 : ℝ) else 0) * prob (fun ω => X ω = z)
      - ∑ z, (if D γ z = true then (1 : ℝ) else 0) * prob (fun ω => Y ω = z)| ≤ sd X Y := by
    intro γ
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    unfold sd
    refine half_bound _ _ (fun z => by split_ifs <;> norm_num) (fun z => by split_ifs <;> norm_num) ?_
    rw [Finset.sum_sub_distrib, sum_prob_eq_one, sum_prob_eq_one, sub_self]
  by_cases hG : (Fintype.card Γ : ℝ) = 0
  · rw [hG, div_zero]; exact sd_nonneg X Y
  · have hpos : (0 : ℝ) < Fintype.card Γ := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hG)
    rw [div_le_iff₀ hpos]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _γ : Γ, sd X Y := Finset.sum_le_sum (fun γ _ => hγ γ)
      _ = sd X Y * Fintype.card Γ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

end CityRegevSol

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

namespace CityRegevSol

open CityRegev Matrix

/-! ### reindexing tools -/

def snocF {X : Type*} {k : ℕ} (f : Fin k → X) (x : X) : Fin (k + 1) → X :=
  fun i => if h : (i : ℕ) < k then f ⟨i, h⟩ else x

@[simp] lemma snocF_castSucc {X : Type*} {k : ℕ} (f : Fin k → X) (x : X) (j : Fin k) :
    snocF f x (Fin.castSucc j) = f j := by
  simp [snocF]

@[simp] lemma snocF_last {X : Type*} {k : ℕ} (f : Fin k → X) (x : X) :
    snocF f x (Fin.last k) = x := by
  simp [snocF]

lemma snocF_init {X : Type*} {k : ℕ} (g : Fin (k + 1) → X) :
    snocF (fun j => g (Fin.castSucc j)) (g (Fin.last k)) = g := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

/-- split off the last entry. -/
def snocE (X : Type*) (k : ℕ) : (Fin (k + 1) → X) ≃ (Fin k → X) × X where
  toFun g := (fun j => g (Fin.castSucc j), g (Fin.last k))
  invFun p := snocF p.1 p.2
  left_inv g := snocF_init g
  right_inv p := by
    refine Prod.ext (funext fun j => ?_) ?_ <;> simp

/-- split off the last column. -/
def colE (R : Type*) (m k : ℕ) :
    Matrix (Fin m) (Fin (k + 1)) R ≃ Matrix (Fin m) (Fin k) R × (Fin m → R) where
  toFun B := (fun i j => B i (Fin.castSucc j), fun i => B i (Fin.last k))
  invFun p := fun i => snocF (p.1 i) (p.2 i)
  left_inv B := by
    funext i
    exact snocF_init (B i)
  right_inv p := by
    refine Prod.ext (funext fun i => funext fun j => ?_) (funext fun i => ?_) <;> simp

def reA (α γ δ : Type*) : ((α × Bool × γ) × δ) ≃ Bool × (α × δ × γ) where
  toFun w := (w.1.2.1, (w.1.1, w.2, w.1.2.2))
  invFun v := ((v.2.1, v.1, v.2.2.2), v.2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def reB (α δ : Type*) : ((α × Bool) × δ) ≃ Bool × (α × δ) where
  toFun w := (w.1.2, (w.1.1, w.2))
  invFun v := ((v.2.1, v.1), v.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def reC (α β γ : Type*) : (α × β × γ) ≃ (α × γ) × β where
  toFun w := ((w.1, w.2.2), w.2.1)
  invFun v := (v.1.1, v.2, v.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {q : ℕ} [NeZero q]

/-! ### the uniform world of a bit-guessing reduction -/

lemma shift_eq {Γ Γ₂ : Type*} [Fintype Γ] [Fintype Γ₂] (k : ℕ) (g : Γ → Γ₂ → CTk q k → Bool) :
    prob (fun v : Γ × Γ₂ × (Fin (k + 1) → ZMod q) =>
        g v.1 v.2.1 (fun j => v.2.2 (Fin.castSucc j), v.2.2 (Fin.last k) + encBit q true) = true)
      = prob (fun v : Γ × Γ₂ × (Fin (k + 1) → ZMod q) =>
        g v.1 v.2.1 (fun j => v.2.2 (Fin.castSucc j), v.2.2 (Fin.last k) + encBit q false) = true) := by
  set dl : Fin (k + 1) → ZMod q := snocF (fun _ => 0) (half q) with hdl
  have hc : ∀ c : Fin (k + 1) → ZMod q,
      ((fun j => (c + dl) (Fin.castSucc j), (c + dl) (Fin.last k) + encBit q false) : CTk q k)
        = (fun j => c (Fin.castSucc j), c (Fin.last k) + encBit q true) := by
    intro c
    refine Prod.ext (funext fun j => ?_) ?_ <;> simp [hdl, encBit]
  refine prob_equiv (Equiv.prodCongr (Equiv.refl Γ)
    (Equiv.prodCongr (Equiv.refl Γ₂) (Equiv.addRight dl))) _ _ (fun v => ?_)
  exact Iff.of_eq (congrArg (fun C => g v.1 v.2.1 C = true) (hc v.2.2).symm)

lemma half_world {Ω Γ Γ₂ : Type*} [Fintype Ω] [Fintype Γ] [Fintype Γ₂] [Nonempty Γ] [Nonempty Γ₂]
    (k : ℕ) (e : Ω ≃ Bool × (Γ × Γ₂ × (Fin (k + 1) → ZMod q))) (F : Ω → Prop)
    (g : Γ → Γ₂ → CTk q k → Bool)
    (h : ∀ ω, F ω ↔ (g (e ω).2.1 (e ω).2.2.1 (fun j => (e ω).2.2.2 (Fin.castSucc j),
        (e ω).2.2.2 (Fin.last k) + encBit q (e ω).1) == (e ω).1) = true) :
    prob F = 1 / 2 := by
  have h1 := prob_guess' e F (fun μ v => g v.1 v.2.1 (fun j => v.2.2 (Fin.castSucc j),
        v.2.2 (Fin.last k) + encBit q μ)) h
  have h2 := shift_eq k g
  rw [h1, h2]
  ring

/-! ### final arithmetic -/

lemma fin_dual (P1 P0 P1' P0' R U s : ℝ) (h1 : |P1 - P1'| ≤ 1 / 2 * s)
    (h0 : |P0 - P0'| ≤ 1 / 2 * s) (hR : R = 1 / 2 + (P1' - P0') / 2) (hU : U = 1 / 2) :
    |P1 - P0| ≤ 2 * |R - U| + s := by
  have a1 := abs_le.mp h1
  have a0 := abs_le.mp h0
  have e : R - U = (P1' - P0') / 2 := by rw [hR, hU]; ring
  rw [e, abs_le]
  have b1 := le_abs_self ((P1' - P0') / 2)
  have b2 := neg_abs_le ((P1' - P0') / 2)
  constructor <;> linarith

lemma fin_regev (P1 P0 R U Q1 Q0 W1 W0 s : ℝ) (hR : R = 1 / 2 + (P1 - P0) / 2)
    (hU : U = 1 / 2 + (Q1 - Q0) / 2) (h1 : |Q1 - W1| ≤ 1 / 2 * s) (h0 : |Q0 - W0| ≤ 1 / 2 * s)
    (hW : W1 = W0) : |P1 - P0| ≤ 2 * |R - U| + s := by
  have a1 := abs_le.mp h1
  have a0 := abs_le.mp h0
  have e : R - U = ((P1 - P0) - (Q1 - Q0)) / 2 := by rw [hR, hU]; ring
  rw [e, abs_le]
  have b1 := le_abs_self (((P1 - P0) - (Q1 - Q0)) / 2)
  have b2 := neg_abs_le (((P1 - P0) - (Q1 - Q0)) / 2)
  constructor <;> linarith

lemma fin_lp (P1 P0 R1 U1 R2 U2 : ℝ) (h1 : R1 = 1 / 2 + (P1 - P0) / 2) (h2 : R2 = U1)
    (h3 : U2 = 1 / 2) : |P1 - P0| ≤ 2 * |R1 - U1| + 2 * |R2 - U2| := by
  rw [abs_le]
  have b1 := le_abs_self (R1 - U1)
  have b2 := neg_abs_le (R1 - U1)
  have b3 := le_abs_self (R2 - U2)
  have b4 := neg_abs_le (R2 - U2)
  constructor <;> linarith

/-! ### Lindner–Peikert -/

omit [NeZero q] in
lemma lp_ct {n m : ℕ} (M : Matrix (Fin (n + 1)) (Fin m) (ZMod q)) (rv : Fin m → ZMod q)
    (ev : Fin (n + 1) → ZMod q) (μ : Bool) :
    ((fun j : Fin n => (M *ᵥ rv + ev) (Fin.castSucc j),
        (M *ᵥ rv + ev) (Fin.last n) + encBit q μ) : CTk q n)
      = lpEnc ((fun i j => M (Fin.castSucc j) i : Matrix (Fin m) (Fin n) (ZMod q)),
          M (Fin.last n)) μ rv (fun j => ev (Fin.castSucc j)) (ev (Fin.last n)) := by
  unfold lpEnc
  refine Prod.ext (funext fun j => ?_) ?_ <;>
    simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]

def lpE (α X : Type) (n m : ℕ) :
    ((α × Bool) × Matrix (Fin (n + 1)) (Fin m) (ZMod q) × (Fin m → X) × (Fin (n + 1) → X)) ≃
      ((α × Bool × (Fin m → X) × (Fin n → X) × X) ×
        Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q)) where
  toFun w := ((w.1.1, w.1.2, w.2.2.1, (snocE X n w.2.2.2).1, (snocE X n w.2.2.2).2),
    (fun i j => (snocE (Fin m → ZMod q) n w.2.1).1 j i), (snocE (Fin m → ZMod q) n w.2.1).2)
  invFun v := ((v.1.1, v.1.2.1), (snocE (Fin m → ZMod q) n).symm ((fun j i => v.2.1 i j), v.2.2),
    v.1.2.2.1, (snocE X n).symm (v.1.2.2.2.1, v.1.2.2.2.2))
  left_inv w := Prod.ext rfl (Prod.ext ((snocE (Fin m → ZMod q) n).symm_apply_apply w.2.1)
    (Prod.ext rfl ((snocE X n).symm_apply_apply w.2.2.2)))
  right_inv v := by simp

theorem lp_cpa' (n m : ℕ) (χk χe : Samp q) (A : CPAAdv (PKmn q n m) (CTk q n)) :
    advCPA (lp n m χk χe) A ≤
      2 * advLWE χk χk (lpRed1 χe A) + 2 * advLWE χe χe (lpRed2 A) := by
  have hR1 := prob_guess'
    (reA A.Ω ((Fin m → χe.Ω) × (Fin n → χe.Ω) × χe.Ω)
      (Matrix (Fin m) (Fin n) (ZMod q) × (Fin n → χk.Ω) × (Fin m → χk.Ω)))
    (fun w => (lpRed1 χe A).run w.1 w.2.1 (w.2.1 *ᵥ χk.vec w.2.2.1 + χk.vec w.2.2.2) = true)
    (fun μ w => A.run w.1 ((lp n m χk χe).keygen w.2.1).1
      ((lp n m χk χe).enc ((lp n m χk χe).keygen w.2.1).1 μ w.2.2))
    (fun w => Iff.rfl)
  have hR2 : prob (fun w : (lpRed2 A).Ω × Matrix (Fin (n + 1)) (Fin m) (ZMod q) ×
        (Fin m → χe.Ω) × (Fin (n + 1) → χe.Ω) =>
        (lpRed2 A).run w.1 w.2.1 (w.2.1 *ᵥ χe.vec w.2.2.1 + χe.vec w.2.2.2) = true)
      = prob (fun w : (lpRed1 χe A).Ω × Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q) =>
        (lpRed1 χe A).run w.1 w.2.1 w.2.2 = true) := by
    refine prob_equiv (lpE A.Ω χe.Ω n m) _ _ (fun w => ?_)
    exact Iff.of_eq (congrArg (fun C => (A.run w.1.1
      ((fun i j => w.2.1 (Fin.castSucc j) i : Matrix (Fin m) (Fin n) (ZMod q)),
          w.2.1 (Fin.last n)) C == w.1.2) = true)
      (lp_ct w.2.1 (χe.vec w.2.2.1) (χe.vec w.2.2.2) w.1.2))
  have hU2 := half_world n
    (reB A.Ω (Matrix (Fin (n + 1)) (Fin m) (ZMod q) × (Fin (n + 1) → ZMod q)))
    (fun w => (lpRed2 A).run w.1 w.2.1 w.2.2 = true)
    (fun γ M c => A.run γ ((fun i j => M (Fin.castSucc j) i : Matrix (Fin m) (Fin n) (ZMod q)),
          M (Fin.last n)) c)
    (fun w => Iff.rfl)
  exact fin_lp _ _ _ _ _ _ hR1 hR2 hU2

/-! ### Regev -/

theorem regev_cpa' (n m : ℕ) (χ : Samp q) (A : CPAAdv (PKmn q n m) (CTk q n)) :
    advCPA (regev n m χ) A ≤
      2 * advLWE (Samp.unif q) χ (regevRed A) + Real.sqrt ((q : ℝ) ^ (n + 1) / 2 ^ m) := by
  have hR := prob_guess'
    (reA A.Ω (Fin m → Bool) (Matrix (Fin m) (Fin n) (ZMod q) × (Fin n → ZMod q) × (Fin m → χ.Ω)))
    (fun w => (regevRed A).run w.1 w.2.1
      (w.2.1 *ᵥ (Samp.unif q).vec w.2.2.1 + χ.vec w.2.2.2) = true)
    (fun μ w => A.run w.1 ((regev n m χ).keygen w.2.1).1
      ((regev n m χ).enc ((regev n m χ).keygen w.2.1).1 μ w.2.2))
    (fun w => Iff.rfl)
  have hU := prob_guess'
    (reA A.Ω (Fin m → Bool) (Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q)))
    (fun w => (regevRed A).run w.1 w.2.1 w.2.2 = true)
    (fun μ v => A.run v.1 v.2.1 (regevEnc v.2.1 μ v.2.2))
    (fun w => Iff.rfl)
  -- the statistical step
  have hQ : ∀ μ : Bool,
      prob (fun w : A.Ω × (Matrix (Fin m) (Fin (n + 1)) (ZMod q) × (Fin m → Bool)) =>
          (fun (γ : A.Ω) (p : Matrix (Fin m) (Fin (n + 1)) (ZMod q) × (Fin (n + 1) → ZMod q)) =>
            A.run γ (colE (ZMod q) m n p.1)
              (fun j => p.2 (Fin.castSucc j), p.2 (Fin.last n) + encBit q μ)) w.1
            ((fun w : Matrix (Fin m) (Fin (n + 1)) (ZMod q) × (Fin m → Bool) =>
              (w.1, bvec w.2 ᵥ* w.1)) w.2) = true)
        = prob (fun v : A.Ω × (Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q)) ×
            (Fin m → Bool) => A.run v.1 v.2.1 (regevEnc v.2.1 μ v.2.2) = true) := by
    intro μ
    exact prob_equiv (Equiv.prodCongr (Equiv.refl A.Ω)
      (Equiv.prodCongr (colE (ZMod q) m n) (Equiv.refl (Fin m → Bool)))) _ _ (fun w => Iff.rfl)
  have hsd : ∀ μ : Bool, _ := fun μ => (adv_le_sd'
    (fun w : Matrix (Fin m) (Fin (n + 1)) (ZMod q) × (Fin m → Bool) => (w.1, bvec w.2 ᵥ* w.1))
    (fun w : Matrix (Fin m) (Fin (n + 1)) (ZMod q) × (Fin (n + 1) → ZMod q) => w)
    (fun (γ : A.Ω) (p : Matrix (Fin m) (Fin (n + 1)) (ZMod q) × (Fin (n + 1) → ZMod q)) =>
            A.run γ (colE (ZMod q) m n p.1)
              (fun j => p.2 (Fin.castSucc j), p.2 (Fin.last n) + encBit q μ))).trans
    (lhl' q (n + 1) m)
  have h1 := hsd true
  have h0 := hsd false
  rw [hQ true] at h1
  rw [hQ false] at h0
  have hW := shift_eq n (fun (γ : A.Ω) (B : Matrix (Fin m) (Fin (n + 1)) (ZMod q)) c =>
    A.run γ (colE (ZMod q) m n B) c)
  exact fin_regev _ _ _ _ _ _ _ _ _ hR hU h1 h0 hW

/-! ### dual Regev -/

def dualE (α X : Type) (n m : ℕ) :
    ((α × Bool) × Matrix (Fin (m + 1)) (Fin n) (ZMod q) × (Fin n → ZMod q) × (Fin (m + 1) → X)) ≃
      Bool × ((α × (Fin n → ZMod q) × (Fin m → X) × X) ×
        (Matrix (Fin m) (Fin n) (ZMod q) × (Fin n → ZMod q))) where
  toFun w := (w.1.2, ((w.1.1, w.2.2.1, (snocE X m w.2.2.2).1, (snocE X m w.2.2.2).2),
    snocE (Fin n → ZMod q) m w.2.1))
  invFun v := ((v.2.1.1, v.1), (snocE (Fin n → ZMod q) m).symm v.2.2, v.2.1.2.1,
    (snocE X m).symm (v.2.1.2.2.1, v.2.1.2.2.2))
  left_inv w := Prod.ext rfl (Prod.ext ((snocE (Fin n → ZMod q) m).symm_apply_apply w.2.1)
    (Prod.ext rfl ((snocE X m).symm_apply_apply w.2.2.2)))
  right_inv v := by
    simp
    exact Prod.ext rfl (Prod.ext rfl ((snocE (Fin n → ZMod q) m).apply_symm_apply v.2.2))

theorem dual_cpa' (n m : ℕ) (χ : Samp q) (A : CPAAdv (DualPK q n m) (CTk q m)) :
    advCPA (dualRegev n m χ) A ≤
      2 * advLWE (Samp.unif q) χ (dualRed A) + Real.sqrt ((q : ℝ) ^ n / 2 ^ m) := by
  have hP : ∀ μ : Bool,
      prob (fun w : A.Ω × (Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → Bool)) ×
          ((Fin n → ZMod q) × (Fin m → χ.Ω) × χ.Ω) =>
          A.run w.1 ((dualRegev n m χ).keygen w.2.1).1
            ((dualRegev n m χ).enc ((dualRegev n m χ).keygen w.2.1).1 μ w.2.2) = true)
        = prob (fun w : (A.Ω × ((Fin n → ZMod q) × (Fin m → χ.Ω) × χ.Ω)) ×
            (Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → Bool)) =>
          (fun (γ : A.Ω × ((Fin n → ZMod q) × (Fin m → χ.Ω) × χ.Ω)) (pk : DualPK q n m) =>
            A.run γ.1 pk (dualEnc pk μ γ.2.1 (χ.vec γ.2.2.1) (χ.samp γ.2.2.2))) w.1
            ((fun w : Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → Bool) =>
              (w.1, bvec w.2 ᵥ* w.1)) w.2) = true) := by
    intro μ
    exact prob_equiv (reC A.Ω (Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → Bool))
      ((Fin n → ZMod q) × (Fin m → χ.Ω) × χ.Ω)) _ _ (fun w => Iff.rfl)
  have hsd : ∀ μ : Bool, _ := fun μ => (adv_le_sd'
    (fun w : Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → Bool) => (w.1, bvec w.2 ᵥ* w.1))
    (fun w : Matrix (Fin m) (Fin n) (ZMod q) × (Fin n → ZMod q) => w)
    (fun (γ : A.Ω × ((Fin n → ZMod q) × (Fin m → χ.Ω) × χ.Ω)) (pk : DualPK q n m) =>
            A.run γ.1 pk (dualEnc pk μ γ.2.1 (χ.vec γ.2.2.1) (χ.samp γ.2.2.2)))).trans
    (lhl' q n m)
  have h1 := hsd true
  have h0 := hsd false
  rw [← hP true] at h1
  rw [← hP false] at h0
  have hR := prob_guess' (dualE A.Ω χ.Ω n m)
    (fun w => (dualRed A).run w.1 w.2.1
      (w.2.1 *ᵥ (Samp.unif q).vec w.2.2.1 + χ.vec w.2.2.2) = true)
    (fun μ (w : (A.Ω × ((Fin n → ZMod q) × (Fin m → χ.Ω) × χ.Ω)) ×
            (Matrix (Fin m) (Fin n) (ZMod q) × (Fin n → ZMod q))) =>
      A.run w.1.1 w.2 (dualEnc w.2 μ w.1.2.1 (χ.vec w.1.2.2.1) (χ.samp w.1.2.2.2)))
    (fun w => Iff.rfl)
  have hU := half_world m
    (reB A.Ω (Matrix (Fin (m + 1)) (Fin n) (ZMod q) × (Fin (m + 1) → ZMod q)))
    (fun w => (dualRed A).run w.1 w.2.1 w.2.2 = true)
    (fun γ M c => A.run γ ((fun i => M (Fin.castSucc i) : Matrix (Fin m) (Fin n) (ZMod q)),
          M (Fin.last m)) c)
    (fun w => Iff.rfl)
  exact fin_dual _ _ _ _ _ _ _ h1 h0 hR hU

end CityRegevSol

open CityRegev Matrix in
theorem solution {q : ℕ} [NeZero q] (n m : ℕ) (χ : Samp q)
    (A : CPAAdv (PKmn q n m) (CTk q n)) :
    advCPA (regev n m χ) A ≤
      2 * advLWE (Samp.unif q) χ (regevRed A) + Real.sqrt ((q : ℝ) ^ (n + 1) / 2 ^ m) :=
  CityRegevSol.regev_cpa' n m χ A
