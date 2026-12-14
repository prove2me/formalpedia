-- Prove2me | solution 1 for SimpleOmega94.matMulExp_le_formalOmega_square
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T06:50:10.381472+00:00
-- url     : https://prove2.me/submissions/a114346f-f839-41ee-8424-7577fac4fa58

import Definitions.hex_07.hex_5d.Def_OAI_SpectralBooks_MatrixExponent
import Definitions.hex_f6.hex_7f.Def_mme_omega

set_option autoImplicit false

universe u

open OAI.MatrixMultiplication.Arithmetic OAI.LinearAlgebra.SpectralBooks
open MvPolynomial PiTensorProduct BigOperators

namespace SimpleOmega94.Homogenization

section BilinPart

variable {F : Type u} [Field F] {a b c : ℕ}

private abbrev MI (a b c : ℕ) := MatrixInput a b c

private noncomputable def constPart (p : MvPolynomial (MI a b c) F) : F :=
  p.coeff 0

private noncomputable def linL (p : MvPolynomial (MI a b c) F) (x : Fin a × Fin b) : F :=
  p.coeff (Finsupp.single (Sum.inl x) 1)

private noncomputable def linR (p : MvPolynomial (MI a b c) F) (y : Fin b × Fin c) : F :=
  p.coeff (Finsupp.single (Sum.inr y) 1)

private noncomputable def bilinPart (p : MvPolynomial (MI a b c) F)
    (x : Fin a × Fin b) (y : Fin b × Fin c) : F :=
  p.coeff (Finsupp.single (Sum.inl x) 1 + Finsupp.single (Sum.inr y) 1)

private lemma bilinPart_C (c₀ : F) (x : Fin a × Fin b) (y : Fin b × Fin c) :
    bilinPart (C c₀ : MvPolynomial (MI a b c) F) x y = 0 := by
  unfold bilinPart
  rw [MvPolynomial.coeff_C]
  have hne : (0 : MI a b c →₀ ℕ) ≠
      Finsupp.single (Sum.inl x : MI a b c) 1 + Finsupp.single (Sum.inr y : MI a b c) 1 := by
    intro h
    have := congrArg (fun f : MI a b c →₀ ℕ => f (Sum.inl x)) h
    simp at this
  simp [hne]

private lemma bilinPart_X (i : MI a b c) (x : Fin a × Fin b) (y : Fin b × Fin c) :
    bilinPart (X i : MvPolynomial (MI a b c) F) x y = 0 := by
  unfold bilinPart
  rw [MvPolynomial.coeff_X]
  have hne : Finsupp.single i (1 : ℕ) ≠
      Finsupp.single (Sum.inl x : MI a b c) 1 + Finsupp.single (Sum.inr y : MI a b c) 1 := by
    intro h
    cases i with
    | inl x' =>
      have := congrArg (fun f : MI a b c →₀ ℕ => f (Sum.inr y)) h
      simp at this
    | inr y' =>
      have := congrArg (fun f : MI a b c →₀ ℕ => f (Sum.inl x)) h
      simp at this
  simp [hne]

private lemma bilinPart_add (p q : MvPolynomial (MI a b c) F)
    (x : Fin a × Fin b) (y : Fin b × Fin c) :
    bilinPart (p + q) x y = bilinPart p x y + bilinPart q x y := by
  simp [bilinPart, MvPolynomial.coeff_add]

private lemma bilinPart_sub (p q : MvPolynomial (MI a b c) F)
    (x : Fin a × Fin b) (y : Fin b × Fin c) :
    bilinPart (p - q) x y = bilinPart p x y - bilinPart q x y := by
  simp [bilinPart, MvPolynomial.coeff_sub]

private lemma antidiagonal_single_add_single (x : Fin a × Fin b) (y : Fin b × Fin c) :
    let sx : MI a b c →₀ ℕ := Finsupp.single (Sum.inl x) 1
    let sy : MI a b c →₀ ℕ := Finsupp.single (Sum.inr y) 1
    Finset.HasAntidiagonal.antidiagonal (sx + sy) =
      ({(0, sx + sy), (sx + sy, 0), (sx, sy), (sy, sx)} :
        Finset ((MI a b c →₀ ℕ) × (MI a b c →₀ ℕ))) := by
  intro sx sy
  ext ⟨u, v⟩
  simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq]
  constructor
  · intro huv
    have hother : ∀ z : MI a b c, z ≠ Sum.inl x → z ≠ Sum.inr y → u z = 0 := by
      intro z hzx hzy
      have hz := congrArg (fun f : MI a b c →₀ ℕ => f z) huv
      simp only [Finsupp.add_apply, sx, sy, Finsupp.single_apply, if_neg hzx.symm,
        if_neg hzy.symm, add_zero] at hz
      omega
    have hx : u (Sum.inl x) ≤ 1 := by
      have h := congrArg (fun f : MI a b c →₀ ℕ => f (Sum.inl x)) huv
      simp only [Finsupp.add_apply, sx, sy, Finsupp.single_apply, ↓reduceIte,
        show (Sum.inr y : MI a b c) ≠ Sum.inl x by simp, add_zero] at h
      omega
    have hy : u (Sum.inr y) ≤ 1 := by
      have h := congrArg (fun f : MI a b c →₀ ℕ => f (Sum.inr y)) huv
      simp only [Finsupp.add_apply, sx, sy, Finsupp.single_apply, ↓reduceIte,
        show (Sum.inl x : MI a b c) ≠ Sum.inr y by simp, zero_add] at h
      omega
    have hv_of : ∀ u' v' : MI a b c →₀ ℕ, u = u' → u' + v' = sx + sy → u = u' ∧ v = v' := by
      intro u' v' hu' hsum
      refine ⟨hu', ?_⟩
      subst hu'
      exact add_left_cancel (huv.trans hsum.symm)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx with hx0 | hx1 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hy with hy0 | hy1
    · left
      refine hv_of 0 (sx + sy) ?_ (zero_add _)
      ext z
      by_cases hzx : z = Sum.inl x
      · subst hzx; simpa using hx0
      · by_cases hzy : z = Sum.inr y
        · subst hzy; simpa using hy0
        · simpa using hother z hzx hzy
    · right; right; right
      refine hv_of sy sx ?_ (add_comm sy sx)
      ext z
      by_cases hzx : z = Sum.inl x
      · subst hzx; simp [sy, hx0]
      · by_cases hzy : z = Sum.inr y
        · subst hzy; simp [sy, hy1]
        · rw [hother z hzx hzy]
          simp [sy, Ne.symm hzy]
    · right; right; left
      refine hv_of sx sy ?_ rfl
      ext z
      by_cases hzx : z = Sum.inl x
      · subst hzx; simp [sx, hx1]
      · by_cases hzy : z = Sum.inr y
        · subst hzy; simp [sx, hy0]
        · rw [hother z hzx hzy]
          simp [sx, Ne.symm hzx]
    · right; left
      refine hv_of (sx + sy) 0 ?_ (add_zero _)
      ext z
      by_cases hzx : z = Sum.inl x
      · subst hzx; simp [sx, sy, hx1]
      · by_cases hzy : z = Sum.inr y
        · subst hzy; simp [sx, sy, hy1]
        · rw [hother z hzx hzy]
          simp [sx, sy, Ne.symm hzx, Ne.symm hzy]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact zero_add _
    · exact add_zero _
    · rfl
    · exact add_comm _ _

private lemma bilinPart_mul (p q : MvPolynomial (MI a b c) F)
    (x : Fin a × Fin b) (y : Fin b × Fin c) :
    bilinPart (p * q) x y =
      constPart p * bilinPart q x y + bilinPart p x y * constPart q +
      linL p x * linR q y + linR p y * linL q x := by
  unfold bilinPart constPart linL linR
  rw [MvPolynomial.coeff_mul]
  set sx : MI a b c →₀ ℕ := Finsupp.single (Sum.inl x) 1
  set sy : MI a b c →₀ ℕ := Finsupp.single (Sum.inr y) 1
  rw [antidiagonal_single_add_single x y]
  have h01 : (0 : MI a b c →₀ ℕ) ≠ sx + sy := by
    intro h; have := congrArg (fun f => f (Sum.inl x)) h; simp [sx, sy] at this
  have h02 : (0 : MI a b c →₀ ℕ) ≠ sx := by
    intro h; have := congrArg (fun f => f (Sum.inl x)) h; simp [sx] at this
  have h03 : (0 : MI a b c →₀ ℕ) ≠ sy := by
    intro h; have := congrArg (fun f => f (Sum.inr y)) h; simp [sy] at this
  have h12 : sx + sy ≠ sx := by
    intro h; have := congrArg (fun f => f (Sum.inr y)) h; simp [sx, sy] at this
  have h13 : sx + sy ≠ sy := by
    intro h; have := congrArg (fun f => f (Sum.inl x)) h; simp [sx, sy] at this
  have h23 : sx ≠ sy := by
    intro h; have := congrArg (fun f => f (Sum.inl x)) h; simp [sx, sy] at this
  have hm3 : (sx, sy) ∉ ({(sy, sx)} : Finset _) := by
    simp only [Finset.mem_singleton, Prod.mk.injEq]; rintro ⟨h, _⟩; exact h23 h
  have hm2 : (sx + sy, (0 : MI a b c →₀ ℕ)) ∉ ({(sx, sy), (sy, sx)} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rintro (⟨h, _⟩ | ⟨h, _⟩); exact h12 h; exact h13 h
  have hm1 : ((0 : MI a b c →₀ ℕ), sx + sy) ∉ ({(sx + sy, 0), (sx, sy), (sy, sx)} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩); exact h01 h; exact h02 h; exact h03 h
  rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3, Finset.sum_singleton]
  ring

private lemma bilinPart_X_mul_X (x₁ x : Fin a × Fin b) (y₁ y : Fin b × Fin c) :
    bilinPart ((X (Sum.inl x₁) : MvPolynomial (MI a b c) F) * X (Sum.inr y₁)) x y =
      if x = x₁ ∧ y = y₁ then 1 else 0 := by
  rw [bilinPart_mul]
  have hcL : constPart (X (Sum.inl x₁) : MvPolynomial (MI a b c) F) = 0 := by
    unfold constPart; rw [MvPolynomial.coeff_X]
    have : Finsupp.single (Sum.inl x₁ : MI a b c) 1 ≠ 0 := by
      intro h; have := congrArg (fun f => f (Sum.inl x₁)) h; simp at this
    simp [this]
  have hcR : constPart (X (Sum.inr y₁) : MvPolynomial (MI a b c) F) = 0 := by
    unfold constPart; rw [MvPolynomial.coeff_X]
    have : Finsupp.single (Sum.inr y₁ : MI a b c) 1 ≠ 0 := by
      intro h; have := congrArg (fun f => f (Sum.inr y₁)) h; simp at this
    simp [this]
  have hlinRL : linR (X (Sum.inl x₁) : MvPolynomial (MI a b c) F) y = 0 := by
    unfold linR; rw [MvPolynomial.coeff_X]
    have : Finsupp.single (Sum.inl x₁ : MI a b c) 1 ≠ Finsupp.single (Sum.inr y) 1 := by
      intro h; have := congrArg (fun f => f (Sum.inl x₁)) h; simp at this
    simp [this]
  have hlinL : linL (X (Sum.inl x₁) : MvPolynomial (MI a b c) F) x = if x = x₁ then 1 else 0 := by
    unfold linL; rw [MvPolynomial.coeff_X]
    by_cases h : x = x₁
    · subst h; simp
    · have hne : Finsupp.single (Sum.inl x₁ : MI a b c) 1 ≠ Finsupp.single (Sum.inl x) 1 := by
        intro heq
        have := congrArg (fun f => f (Sum.inl x₁)) heq
        simp [Ne.symm h] at this
      simp [h, hne]
  have hlinR : linR (X (Sum.inr y₁) : MvPolynomial (MI a b c) F) y = if y = y₁ then 1 else 0 := by
    unfold linR; rw [MvPolynomial.coeff_X]
    by_cases h : y = y₁
    · subst h; simp
    · have hne : Finsupp.single (Sum.inr y₁ : MI a b c) 1 ≠ Finsupp.single (Sum.inr y) 1 := by
        intro heq
        have := congrArg (fun f => f (Sum.inr y₁)) heq
        simp [Ne.symm h] at this
      simp [h, hne]
  rw [hcL, hcR, hlinRL, hlinL, hlinR]
  by_cases hx : x = x₁ <;> by_cases hy : y = y₁ <;> simp [hx, hy]

private lemma bilinPart_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (MI a b c) F)
    (x : Fin a × Fin b) (y : Fin b × Fin c) :
    bilinPart (∑ i ∈ s, f i) x y = ∑ i ∈ s, bilinPart (f i) x y := by
  simp [bilinPart, MvPolynomial.coeff_sum]

private def snoc2 {α : Type*} {k : ℕ} (f : Fin k → α) (a₁ a₂ : α) : Fin (k + 2) → α :=
  Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α) f a₁) a₂

private lemma sum_fin_mul_snoc2 {k : ℕ}
    (w : Fin k → F) (w1 w2 : F)
    (u : Fin k → (Fin a × Fin b → F)) (u1 u2 : Fin a × Fin b → F)
    (v : Fin k → (Fin b × Fin c → F)) (v1 v2 : Fin b × Fin c → F)
    (x : Fin a × Fin b) (y : Fin b × Fin c) :
    (∑ t : Fin (k + 2), snoc2 w w1 w2 t * snoc2 u u1 u2 t x * snoc2 v v1 v2 t y) =
    (∑ t : Fin k, w t * u t x * v t y) + w1 * u1 x * v1 y + w2 * u2 x * v2 y := by
  unfold snoc2
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_last, Fin.snoc_castSucc]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_last, Fin.snoc_castSucc]

/-- Induction on a division-free straight-line program: all degree-(1,1) parts lie in the
linear span of at most `2 * prog.cost` rank-one bilinear forms. -/
private lemma program_bilin_factorization :
    ∀ {r : ℕ} (prog : Program F (MI a b c) r),
      ∃ (u : Fin (2 * prog.cost) → (Fin a × Fin b → F))
        (v : Fin (2 * prog.cost) → (Fin b × Fin c → F)),
        ∀ idx : Fin r, ∃ w : Fin (2 * prog.cost) → F,
          ∀ x y, bilinPart (registerPolynomial prog idx) x y =
            ∑ t : Fin (2 * prog.cost), w t * u t x * v t y
  | 0, .nil => ⟨Fin.elim0, Fin.elim0, fun idx => Fin.elim0 idx⟩
  | _ + 1, .step p g => by
    obtain ⟨u, v, ih⟩ := program_bilin_factorization p
    cases g with
    | constant c₀ =>
      refine ⟨u, v, fun idx => ?_⟩
      refine Fin.cases ?_ ih idx
      refine ⟨0, fun x y => ?_⟩
      simp [registerPolynomial, gatePolynomial, bilinPart_C]
    | input inp =>
      refine ⟨u, v, fun idx => ?_⟩
      refine Fin.cases ?_ ih idx
      refine ⟨0, fun x y => ?_⟩
      simp [registerPolynomial, gatePolynomial, bilinPart_X]
    | add i j =>
      change ∃ (u' : Fin (2 * p.cost + 2) → (Fin a × Fin b → F))
        (v' : Fin (2 * p.cost + 2) → (Fin b × Fin c → F)),
        ∀ idx, ∃ w : Fin (2 * p.cost + 2) → F,
          ∀ x y, bilinPart (registerPolynomial (.step p (.add i j)) idx) x y =
            ∑ t : Fin (2 * p.cost + 2), w t * u' t x * v' t y
      refine ⟨snoc2 u 0 0, snoc2 v 0 0, fun idx => ?_⟩
      refine Fin.cases ?_ ?_ idx
      · obtain ⟨wi, hwi⟩ := ih i
        obtain ⟨wj, hwj⟩ := ih j
        refine ⟨snoc2 (wi + wj) 0 0, fun x y => ?_⟩
        simp only [registerPolynomial, Fin.cases_zero, gatePolynomial, bilinPart_add, hwi, hwj]
        rw [sum_fin_mul_snoc2]
        simp only [zero_mul, add_zero, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      · intro k
        obtain ⟨wk, hwk⟩ := ih k
        refine ⟨snoc2 wk 0 0, fun x y => ?_⟩
        simp only [registerPolynomial, Fin.cases_succ, hwk]
        rw [sum_fin_mul_snoc2]
        simp only [zero_mul, add_zero]
    | sub i j =>
      change ∃ (u' : Fin (2 * p.cost + 2) → (Fin a × Fin b → F))
        (v' : Fin (2 * p.cost + 2) → (Fin b × Fin c → F)),
        ∀ idx, ∃ w : Fin (2 * p.cost + 2) → F,
          ∀ x y, bilinPart (registerPolynomial (.step p (.sub i j)) idx) x y =
            ∑ t : Fin (2 * p.cost + 2), w t * u' t x * v' t y
      refine ⟨snoc2 u 0 0, snoc2 v 0 0, fun idx => ?_⟩
      refine Fin.cases ?_ ?_ idx
      · obtain ⟨wi, hwi⟩ := ih i
        obtain ⟨wj, hwj⟩ := ih j
        refine ⟨snoc2 (wi - wj) 0 0, fun x y => ?_⟩
        simp only [registerPolynomial, Fin.cases_zero, gatePolynomial, bilinPart_sub, hwi, hwj]
        rw [sum_fin_mul_snoc2]
        simp only [zero_mul, add_zero, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      · intro k
        obtain ⟨wk, hwk⟩ := ih k
        refine ⟨snoc2 wk 0 0, fun x y => ?_⟩
        simp only [registerPolynomial, Fin.cases_succ, hwk]
        rw [sum_fin_mul_snoc2]
        simp only [zero_mul, add_zero]
    | mul i j =>
      change ∃ (u' : Fin (2 * p.cost + 2) → (Fin a × Fin b → F))
        (v' : Fin (2 * p.cost + 2) → (Fin b × Fin c → F)),
        ∀ idx, ∃ w : Fin (2 * p.cost + 2) → F,
          ∀ x y, bilinPart (registerPolynomial (.step p (.mul i j)) idx) x y =
            ∑ t : Fin (2 * p.cost + 2), w t * u' t x * v' t y
      let pi := registerPolynomial p i
      let pj := registerPolynomial p j
      refine ⟨snoc2 u (linL pi) (linL pj), snoc2 v (linR pj) (linR pi), fun idx => ?_⟩
      refine Fin.cases ?_ ?_ idx
      · obtain ⟨wi, hwi⟩ := ih i
        obtain ⟨wj, hwj⟩ := ih j
        refine ⟨snoc2 (fun t => constPart pi * wj t + constPart pj * wi t) 1 1, fun x y => ?_⟩
        simp only [registerPolynomial, Fin.cases_zero, gatePolynomial]
        change bilinPart (pi * pj) x y = _
        rw [bilinPart_mul, hwi, hwj, sum_fin_mul_snoc2]
        simp only [one_mul]
        rw [Finset.mul_sum, Finset.sum_mul]
        have hsum : ∑ t : Fin (2 * p.cost),
            (constPart pi * wj t + constPart pj * wi t) * u t x * v t y =
          (∑ t : Fin (2 * p.cost), constPart pi * (wj t * u t x * v t y)) +
          (∑ t : Fin (2 * p.cost), wi t * u t x * v t y * constPart pj) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => by ring
        rw [hsum]
        ring
      · intro k
        obtain ⟨wk, hwk⟩ := ih k
        refine ⟨snoc2 wk 0 0, fun x y => ?_⟩
        simp only [registerPolynomial, Fin.cases_succ, hwk]
        rw [sum_fin_mul_snoc2]
        simp only [zero_mul, add_zero]

private def mkMMVec (u : Fin a × Fin b → F) (v : Fin b × Fin c → F)
    (w : Fin c × Fin a → F) : ∀ s : Fin 3, MME.MMSpace F a b c s
  | ⟨0, _⟩ => u
  | ⟨1, _⟩ => v
  | ⟨2, _⟩ => w

/-- Expansion of a pure 3-tensor in `MMSpace F a b c` in the standard coordinate basis. -/
private lemma tprod_MMSpace_expand (u : Fin a × Fin b → F) (v : Fin b × Fin c → F)
    (w : Fin c × Fin a → F) :
    tprod F (mkMMVec u v w) =
    ∑ p₁ : Fin a × Fin b, ∑ p₂ : Fin b × Fin c, ∑ p₃ : Fin c × Fin a,
      (u p₁ * v p₂ * w p₃) •
        tprod F (mkMMVec (Pi.single p₁ 1) (Pi.single p₂ 1) (Pi.single p₃ 1)) := by
  have hu : u = ∑ p₁ : Fin a × Fin b, u p₁ • (Pi.single p₁ 1 : Fin a × Fin b → F) := by
    ext p; simp [Pi.single_apply]
  have hv : v = ∑ p₂ : Fin b × Fin c, v p₂ • (Pi.single p₂ 1 : Fin b × Fin c → F) := by
    ext p; simp [Pi.single_apply]
  have hw : w = ∑ p₃ : Fin c × Fin a, w p₃ • (Pi.single p₃ 1 : Fin c × Fin a → F) := by
    ext p; simp [Pi.single_apply]
  let f := mkMMVec u v w
  have step0 : tprod F f = ∑ p₁ : Fin a × Fin b, u p₁ • tprod F
      (Function.update f 0 (Pi.single p₁ 1 : Fin a × Fin b → F)) := by
    have hf0 : f = Function.update f 0 (∑ p₁ : Fin a × Fin b, u p₁ • (Pi.single p₁ 1 : Fin a × Fin b → F)) := by
      funext s; fin_cases s
      · simpa [f, mkMMVec] using hu
      · simp [f, mkMMVec]
      · simp [f, mkMMVec]
    conv_lhs => rw [hf0]
    rw [MultilinearMap.map_update_sum]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [MultilinearMap.map_update_smul]
  rw [step0]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  let f₁ := Function.update f 0 (Pi.single p₁ 1 : Fin a × Fin b → F)
  have step1 : tprod F f₁ = ∑ p₂ : Fin b × Fin c, v p₂ • tprod F
      (Function.update f₁ 1 (Pi.single p₂ 1 : Fin b × Fin c → F)) := by
    have hf1 : f₁ = Function.update f₁ 1 (∑ p₂ : Fin b × Fin c, v p₂ • (Pi.single p₂ 1 : Fin b × Fin c → F)) := by
      funext s; fin_cases s
      · simp [f₁]
      · simpa [f₁, f, mkMMVec] using hv
      · simp [f₁]
    conv_lhs => rw [hf1]
    rw [MultilinearMap.map_update_sum]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [MultilinearMap.map_update_smul]
  rw [step1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p₂ _ => ?_
  let f₂ := Function.update f₁ 1 (Pi.single p₂ 1 : Fin b × Fin c → F)
  have step2 : tprod F f₂ = ∑ p₃ : Fin c × Fin a, w p₃ • tprod F
      (Function.update f₂ 2 (Pi.single p₃ 1 : Fin c × Fin a → F)) := by
    have hf2 : f₂ = Function.update f₂ 2 (∑ p₃ : Fin c × Fin a, w p₃ • (Pi.single p₃ 1 : Fin c × Fin a → F)) := by
      funext s; fin_cases s
      · simp [f₂]
      · simp [f₂]
      · simpa [f₂, f₁, f, mkMMVec] using hw
    conv_lhs => rw [hf2]
    rw [MultilinearMap.map_update_sum]
    refine Finset.sum_congr rfl fun p₃ _ => ?_
    rw [MultilinearMap.map_update_smul]
  rw [step2, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p₃ _ => ?_
  rw [smul_smul, smul_smul]
  congr 1
  congr 1
  funext s
  fin_cases s <;> simp [f₂, f₁, mkMMVec]

/-- Homogenization bound: any formally correct division-free straight-line program
for `a × b` by `b × c` matrix multiplication yields a tensor decomposition of rank at most `2 * P.cost`. -/
theorem tensorRank_MMTensor_le_two_mul_cost (P : MatrixAlgorithm F a b c) (hP : FormalCorrect P) :
    MME.tensorRank (MME.MMTensor F a b c) ≤ 2 * P.cost := by
  obtain ⟨u, v, hw⟩ := program_bilin_factorization P.program
  choose w hweq using fun (ik : Fin a × Fin c) => hw (P.output ik.1 ik.2)
  let f : Fin (2 * P.cost) → ∀ s : Fin 3, MME.MMSpace F a b c s := fun t =>
    mkMMVec (u t) (v t) (fun ki => w (ki.2, ki.1) t)
  apply Nat.sInf_le
  refine ⟨f, ?_⟩
  have hsum_t : ∑ t : Fin (2 * P.cost), tprod F (f t) =
      ∑ p₁ : Fin a × Fin b, ∑ p₂ : Fin b × Fin c, ∑ p₃ : Fin c × Fin a,
        (∑ t : Fin (2 * P.cost), u t p₁ * v t p₂ * w (p₃.2, p₃.1) t) •
          tprod F (mkMMVec (Pi.single p₁ 1) (Pi.single p₂ 1) (Pi.single p₃ 1)) := by
    have h1 : ∀ t : Fin (2 * P.cost), tprod F (f t) =
        ∑ p₁ : Fin a × Fin b, ∑ p₂ : Fin b × Fin c, ∑ p₃ : Fin c × Fin a,
          (u t p₁ * v t p₂ * w (p₃.2, p₃.1) t) •
            tprod F (mkMMVec (Pi.single p₁ 1) (Pi.single p₂ 1) (Pi.single p₃ 1)) :=
      fun t => tprod_MMSpace_expand (u t) (v t) (fun ki => w (ki.2, ki.1) t)
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₃ _ => ?_
    rw [← Finset.sum_smul]
  rw [hsum_t]
  have hcoeff : ∀ (p₁ : Fin a × Fin b) (p₂ : Fin b × Fin c) (p₃ : Fin c × Fin a),
      (∑ t : Fin (2 * P.cost), u t p₁ * v t p₂ * w (p₃.2, p₃.1) t) =
        if p₁.1 = p₃.2 ∧ p₁.2 = p₂.1 ∧ p₂.2 = p₃.1 then 1 else 0 := by
    intro p₁ p₂ p₃
    have hmul : (∑ t : Fin (2 * P.cost), u t p₁ * v t p₂ * w (p₃.2, p₃.1) t) =
        ∑ t : Fin (2 * P.cost), w (p₃.2, p₃.1) t * u t p₁ * v t p₂ :=
      Finset.sum_congr rfl fun t _ => by ring
    have hweq' : bilinPart (registerPolynomial P.program (P.output p₃.2 p₃.1)) p₁ p₂ =
        ∑ t : Fin (2 * P.cost), w (p₃.2, p₃.1) t * u t p₁ * v t p₂ :=
      hweq (p₃.2, p₃.1) p₁ p₂
    rw [hmul, ← hweq', hP p₃.2 p₃.1, bilinPart_sum]
    simp_rw [bilinPart_X_mul_X]
    by_cases hcond : p₁.1 = p₃.2 ∧ p₁.2 = p₂.1 ∧ p₂.2 = p₃.1
    · rcases hcond with ⟨h1, h2, h3⟩
      rw [if_pos ⟨h1, h2, h3⟩]
      rw [Finset.sum_eq_single p₁.2]
      · rw [if_pos ⟨Prod.ext h1 rfl, Prod.ext h2.symm h3⟩]
      · intro j _ hj
        rw [if_neg]
        rintro ⟨hp1, _⟩
        exact hj (congrArg Prod.snd hp1).symm
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hcond]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg]
      rintro ⟨hp1, hp2⟩
      apply hcond
      refine ⟨congrArg Prod.fst hp1, ?_, congrArg Prod.snd hp2⟩
      have h12 : p₁.2 = j := congrArg Prod.snd hp1
      have h21 : p₂.1 = j := congrArg Prod.fst hp2
      exact h12.trans h21.symm
  simp_rw [hcoeff]
  rw [MME.MMTensor]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single i]
      · simp only [and_self, ↓reduceIte, one_smul]
        rfl
      · intro i' _ hi'; simp [Ne.symm hi']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k' _ hk'
      refine Finset.sum_eq_zero fun i' _ => ?_
      simp [Ne.symm hk']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j' _ hj'
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun p₃ _ => ?_
    simp [Ne.symm hj']
  · intro h; exact absurd (Finset.mem_univ _) h

end BilinPart

/-! ## Schoolbook algorithm (proving `FormalAdmissibleExponent F 1 1 1 3`) -/

section Schoolbook

private structure ProgState (F : Type u) (I : Type*) where
  regs : ℕ
  prog : Program F I regs

private def pushGate {F : Type u} {I : Type*} (s : ProgState F I) (g : Gate F I (Fin s.regs)) :
    ProgState F I :=
  ⟨s.regs + 1, .step s.prog g⟩

private lemma pushGate_cost {F : Type u} {I : Type*} (s : ProgState F I)
    (g : Gate F I (Fin s.regs)) :
    (pushGate s g).prog.cost = s.prog.cost + g.cost := rfl

private def pushZero {F : Type u} {I : Type*} (s : ProgState F I) (g : Gate F I (Fin s.regs)) :
    Fin (pushGate s g).regs :=
  (0 : Fin (s.regs + 1))

private def pushSucc {F : Type u} {I : Type*} (s : ProgState F I) (g : Gate F I (Fin s.regs))
    (k : Fin s.regs) : Fin (pushGate s g).regs :=
  k.succ

private lemma pushGate_reg_zero {F : Type u} [Field F] {I : Type*}
    (s : ProgState F I) (g : Gate F I (Fin s.regs)) :
    registerPolynomial (pushGate s g).prog (pushZero s g) =
      gatePolynomial g (registerPolynomial s.prog) := rfl

private lemma pushGate_reg_succ {F : Type u} [Field F] {I : Type*}
    (s : ProgState F I) (g : Gate F I (Fin s.regs)) (k : Fin s.regs) :
    registerPolynomial (pushGate s g).prog (pushSucc s g k) = registerPolynomial s.prog k := rfl

private structure DotRes (F : Type u) (a b c : ℕ) where
  state : ProgState F (MatrixInput a b c)
  out : Fin state.regs

/-- Build a schoolbook inner product `∑ j : Fin m, X (inl (i, j)) * X (inr (j, k))`
on top of an existing program state, adding at most `2 * m` to the cost. -/
private lemma exists_buildDot {F : Type u} [Field F] {a b c : ℕ} (i : Fin a) (k : Fin c) :
    ∀ (m : ℕ) (hm : m ≤ b) (s : ProgState F (MatrixInput a b c)),
    ∃ (res : DotRes F a b c),
      res.state.prog.cost ≤ s.prog.cost + 2 * m ∧
      (∀ idx : Fin s.regs, ∃ idx' : Fin res.state.regs,
        registerPolynomial res.state.prog idx' = registerPolynomial s.prog idx) ∧
      registerPolynomial res.state.prog res.out =
        ∑ j : Fin m, X (Sum.inl (i, ⟨j.1, lt_of_lt_of_le j.2 hm⟩)) *
          X (Sum.inr (⟨j.1, lt_of_lt_of_le j.2 hm⟩, k)) := by
  intro m
  induction m with
  | zero =>
    intro _ s
    let s1 := pushGate s (.constant 0)
    refine ⟨⟨s1, pushZero s (.constant 0)⟩,
      by simp [s1, pushGate_cost, Gate.cost],
      fun idx => ⟨pushSucc s _ idx, rfl⟩,
      by simp [s1, pushGate_reg_zero, gatePolynomial]⟩
  | succ m ih =>
    intro hm s
    obtain ⟨⟨s1, accReg⟩, hcost, hemb, hprev⟩ := ih (Nat.le_of_succ_le hm) s
    dsimp only at hcost hemb hprev
    let jLast : Fin b := ⟨m, hm⟩
    let s2 := pushGate s1 (.input (Sum.inl (i, jLast)))
    let x2 : Fin s2.regs := pushZero s1 (.input (Sum.inl (i, jLast)))
    let acc2 : Fin s2.regs := pushSucc s1 (.input (Sum.inl (i, jLast))) accReg
    let s3 := pushGate s2 (.input (Sum.inr (jLast, k)))
    let y3 : Fin s3.regs := pushZero s2 (.input (Sum.inr (jLast, k)))
    let x3 : Fin s3.regs := pushSucc s2 (.input (Sum.inr (jLast, k))) x2
    let acc3 : Fin s3.regs := pushSucc s2 (.input (Sum.inr (jLast, k))) acc2
    let s4 := pushGate s3 (.mul x3 y3)
    let p4 : Fin s4.regs := pushZero s3 (.mul x3 y3)
    let acc4 : Fin s4.regs := pushSucc s3 (.mul x3 y3) acc3
    let s5 := pushGate s4 (.add acc4 p4)
    refine ⟨⟨s5, pushZero s4 (.add acc4 p4)⟩, ?_, ?_, ?_⟩
    · simp only [s5, s4, s3, s2, pushGate_cost, Gate.cost]
      omega
    · intro idx
      obtain ⟨idx', hidx'⟩ := hemb idx
      exact ⟨pushSucc s4 _ (pushSucc s3 _ (pushSucc s2 _ (pushSucc s1 _ idx'))), hidx'⟩
    · have hreg2 : registerPolynomial s2.prog x2 = X (Sum.inl (i, jLast)) := rfl
      have hreg3_y : registerPolynomial s3.prog y3 = X (Sum.inr (jLast, k)) := rfl
      have hreg3_x : registerPolynomial s3.prog x3 = X (Sum.inl (i, jLast)) := hreg2
      have hreg4_p : registerPolynomial s4.prog p4 =
          X (Sum.inl (i, jLast)) * X (Sum.inr (jLast, k)) := by
        rw [pushGate_reg_zero]; simp only [gatePolynomial, hreg3_x, hreg3_y]
      have hreg4_acc : registerPolynomial s4.prog acc4 = registerPolynomial s1.prog accReg := rfl
      have hreg5 : registerPolynomial s5.prog (pushZero s4 (.add acc4 p4)) =
          registerPolynomial s1.prog accReg +
            X (Sum.inl (i, jLast)) * X (Sum.inr (jLast, k)) := by
        rw [pushGate_reg_zero]; simp only [gatePolynomial, hreg4_p, hreg4_acc]
      rw [hreg5, hprev, Fin.sum_univ_castSucc]
      rfl

/-- Build all outputs for `l : List (Fin a × Fin c)` via schoolbook dot products. -/
private lemma exists_buildEntries {F : Type u} [Field F] {a b c : ℕ} :
    ∀ (l : List (Fin a × Fin c)) (s : ProgState F (MatrixInput a b c)),
    ∃ (res : ProgState F (MatrixInput a b c)),
      res.prog.cost ≤ s.prog.cost + 2 * b * l.length ∧
      (∀ idx : Fin s.regs, ∃ idx' : Fin res.regs,
        registerPolynomial res.prog idx' = registerPolynomial s.prog idx) ∧
      ∀ p ∈ l, ∃ idx : Fin res.regs,
        registerPolynomial res.prog idx =
          ∑ j : Fin b, X (Sum.inl (p.1, j)) * X (Sum.inr (j, p.2)) := by
  intro l
  induction l with
  | nil => intro s; exact ⟨s, by simp, fun idx => ⟨idx, rfl⟩, by simp⟩
  | cons p ps ih =>
    intro s
    obtain ⟨step, h1, hemb1, hout1⟩ := exists_buildDot p.1 p.2 b (le_refl b) s
    obtain ⟨rest, h2, hemb2, hout2⟩ := ih step.state
    refine ⟨rest, ?_, ?_, ?_⟩
    · simp only [List.length_cons]
      have : 2 * b * (ps.length + 1) = 2 * b + 2 * b * ps.length := by ring
      omega
    · intro idx
      obtain ⟨idx1, hidx1⟩ := hemb1 idx
      obtain ⟨idx2, hidx2⟩ := hemb2 idx1
      exact ⟨idx2, hidx2.trans hidx1⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · obtain ⟨idx2, hidx2⟩ := hemb2 step.out
        refine ⟨idx2, hidx2.trans ?_⟩
        simpa using hout1
      · exact hout2 q hq'

private lemma exists_schoolbook_algorithm {F : Type u} [Field F] (a b c : ℕ) :
    ∃ P : MatrixAlgorithm F a b c, FormalCorrect P ∧ P.cost ≤ 2 * a * b * c := by
  let allPairs : List (Fin a × Fin c) := (Finset.univ : Finset (Fin a × Fin c)).toList
  obtain ⟨built, hcost, _, hbuilt⟩ := exists_buildEntries (F := F) (a := a) (b := b) (c := c)
    allPairs ⟨0, .nil⟩
  have hmem : ∀ i k, (i, k) ∈ allPairs := fun i k => by
    simp [allPairs]
  have hlen : allPairs.length = a * c := by
    simp [allPairs]
  choose out hout using fun (i : Fin a) (k : Fin c) => hbuilt (i, k) (hmem i k)
  refine ⟨⟨built.regs, built.prog, out⟩, hout, ?_⟩
  change built.prog.cost ≤ 2 * a * b * c
  have h0 : (Program.nil : Program F (MatrixInput a b c) 0).cost = 0 := rfl
  rw [h0, zero_add, hlen] at hcost
  calc built.prog.cost ≤ 2 * b * (a * c) := hcost
    _ = 2 * a * b * c := by ring

private lemma wireDimension_one (N : ℕ) : wireDimension N 1 = N := by
  simp [wireDimension]

private lemma formalAdmissible_three {F : Type u} [Field F] :
    FormalAdmissibleExponent F 1 1 1 3 := by
  intro ε hε
  refine ⟨2, by norm_num, fun N hN => ?_⟩
  rw [wireDimension_one N]
  obtain ⟨P, hP, hcost⟩ := exists_schoolbook_algorithm (F := F) N N N
  refine ⟨P, hP, ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpow : (N : ℝ) ^ (3 : ℝ) ≤ (N : ℝ) ^ (3 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have h3 : ((N * N * N : ℕ) : ℝ) = (N : ℝ) ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast; ring
  have hcast : (P.cost : ℝ) ≤ 2 * ((N * N * N : ℕ) : ℝ) := by
    have : P.cost ≤ 2 * (N * N * N) := by
      calc P.cost ≤ 2 * N * N * N := hcost
        _ = 2 * (N * N * N) := by ring
    exact_mod_cast this
  linarith

end Schoolbook

/-! ## Nonvanishing of `tensorRank (MMTensor F n n n)` for `n ≥ 1` -/

private lemma one_le_tensorRank_MMTensor {F : Type u} [Field F] {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ MME.tensorRank (MME.MMTensor F n n n) := by
  by_contra h
  have h0 : MME.tensorRank (MME.MMTensor F n n n) = 0 := by omega
  have hne : { r | ∃ f : Fin r → ∀ i, MME.MMSpace F n n n i,
      MME.MMTensor F n n n = ∑ j, tprod F (f j) }.Nonempty := by
    let e : Fin (n * n * n) ≃ (Fin n × Fin n) × Fin n :=
      finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))
    let G : (Fin n × Fin n) × Fin n → ∀ s : Fin 3, MME.MMSpace F n n n s := fun idx =>
      mkMMVec (Pi.single (idx.1.1, idx.1.2) 1) (Pi.single (idx.1.2, idx.2) 1)
        (Pi.single (idx.2, idx.1.1) 1)
    refine ⟨n * n * n, fun idx => G (e idx), ?_⟩
    rw [Equiv.sum_comp e (fun p => tprod F (G p)), MME.MMTensor,
      ← Finset.sum_product', ← Finset.sum_product', Finset.univ_product_univ,
      Finset.univ_product_univ]
    rfl
  have hmem0 : 0 ∈ { r | ∃ f : Fin r → ∀ i, MME.MMSpace F n n n i,
      MME.MMTensor F n n n = ∑ j, tprod F (f j) } := by
    rw [← h0]; exact Nat.sInf_mem hne
  obtain ⟨f, hf⟩ := hmem0
  simp only [Fin.sum_univ_zero] at hf
  let z0 : Fin n := ⟨0, hn⟩
  let proj : ∀ s : Fin 3, MME.MMSpace F n n n s →ₗ[F] F := fun s =>
    match s with
    | ⟨0, _⟩ => LinearMap.proj (z0, z0)
    | ⟨1, _⟩ => LinearMap.proj (z0, z0)
    | ⟨2, _⟩ => LinearMap.proj (z0, z0)
  let φ : PiTensorProduct F (MME.MMSpace F n n n) →ₗ[F] F :=
    (constantBaseRingEquiv (Fin 3) F).toLinearMap ∘ₗ PiTensorProduct.map proj
  have hval0 : φ (MME.MMTensor F n n n) = 0 := by
    rw [hf, map_zero]
  have hval1 : φ (MME.MMTensor F n n n) = 1 := by
    rw [MME.MMTensor, map_sum]
    simp_rw [map_sum]
    rw [Finset.sum_eq_single z0]
    · rw [Finset.sum_eq_single z0]
      · rw [Finset.sum_eq_single z0]
        · simp only [φ, LinearMap.comp_apply, PiTensorProduct.map_tprod,
            AlgEquiv.toLinearMap_apply, constantBaseRingEquiv_tprod, Fin.prod_univ_three]
          simp [proj]
        · intro k _ hk
          simp only [φ, LinearMap.comp_apply, PiTensorProduct.map_tprod,
            AlgEquiv.toLinearMap_apply, constantBaseRingEquiv_tprod, Fin.prod_univ_three]
          have h1 : proj 1 (Pi.single (z0, k) (1 : F)) = 0 := by simp [proj, Ne.symm hk]
          change proj 0 _ * proj 1 (Pi.single (z0, k) 1) * proj 2 _ = 0
          rw [h1]; ring
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j _ hj
        refine Finset.sum_eq_zero fun k _ => ?_
        simp only [φ, LinearMap.comp_apply, PiTensorProduct.map_tprod,
          AlgEquiv.toLinearMap_apply, constantBaseRingEquiv_tprod, Fin.prod_univ_three]
        have h0' : proj 0 (Pi.single (z0, j) (1 : F)) = 0 := by simp [proj, Ne.symm hj]
        change proj 0 (Pi.single (z0, j) 1) * proj 1 _ * proj 2 _ = 0
        rw [h0']; ring
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
      simp only [φ, LinearMap.comp_apply, PiTensorProduct.map_tprod,
        AlgEquiv.toLinearMap_apply, constantBaseRingEquiv_tprod, Fin.prod_univ_three]
      have h0' : proj 0 (Pi.single (i, j) (1 : F)) = 0 := by simp [proj, Ne.symm hi]
      change proj 0 (Pi.single (i, j) 1) * proj 1 _ * proj 2 _ = 0
      rw [h0']; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  exact one_ne_zero (hval1.symm.trans hval0)

end SimpleOmega94.Homogenization

theorem solution (F : Type u) [Field F] :
    MME.matMulExp F ≤ OAI.LinearAlgebra.SpectralBooks.formalOmega F 1 1 1 := by
  unfold OAI.LinearAlgebra.SpectralBooks.formalOmega
  apply le_csInf ⟨3, SimpleOmega94.Homogenization.formalAdmissible_three⟩
  intro τ hτ
  by_contra hlt
  push Not at hlt
  set δ : ℝ := MME.matMulExp F - τ with hδ_def
  have hδ_pos : 0 < δ := by linarith
  obtain ⟨C, hC_pos, hC⟩ := hτ (δ / 2) (by linarith)
  have hN_exists : ∃ N : ℕ, 2 ≤ N ∧ Real.log (2 * C) / Real.log (N : ℝ) < δ / 2 := by
    let B : ℝ := max 2 (Real.exp (2 * |Real.log (2 * C)| / δ) + 1)
    obtain ⟨N, hNB⟩ := exists_nat_gt B
    have hN2_real : (2 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hNB
    have hN2 : 2 ≤ N := by
      have : (2 : ℕ) < N := by exact_mod_cast hN2_real
      omega
    have hN_exp : Real.exp (2 * |Real.log (2 * C)| / δ) < (N : ℝ) := by
      have : Real.exp (2 * |Real.log (2 * C)| / δ) + 1 ≤ B := le_max_right _ _
      linarith
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
    have hlogN_gt : 2 * |Real.log (2 * C)| / δ < Real.log (N : ℝ) := by
      calc 2 * |Real.log (2 * C)| / δ
          = Real.log (Real.exp (2 * |Real.log (2 * C)| / δ)) := (Real.log_exp _).symm
        _ < Real.log (N : ℝ) := Real.log_lt_log (Real.exp_pos _) hN_exp
    refine ⟨N, hN2, ?_⟩
    rw [div_lt_iff₀ hlogN_pos]
    have habs : Real.log (2 * C) ≤ |Real.log (2 * C)| := le_abs_self _
    have hmul : 2 * |Real.log (2 * C)| < δ * Real.log (N : ℝ) := by
      have h1 := (div_lt_iff₀ hδ_pos).mp hlogN_gt
      linarith
    linarith
  obtain ⟨N, hN2, hlog_small⟩ := hN_exists
  have hCN := hC N (by omega)
  rw [show wireDimension N 1 = N from by simp [wireDimension]] at hCN
  obtain ⟨P, hP, hcost⟩ := hCN
  have hrank_le : MME.tensorRank (MME.MMTensor F N N N) ≤ 2 * P.cost :=
    SimpleOmega94.Homogenization.tensorRank_MMTensor_le_two_mul_cost P hP
  have hrank_ge1 : 1 ≤ MME.tensorRank (MME.MMTensor F N N N) :=
    SimpleOmega94.Homogenization.one_le_tensorRank_MMTensor (by omega)
  have hrank_pos : (0 : ℝ) < (MME.tensorRank (MME.MMTensor F N N N) : ℝ) := by
    exact_mod_cast (by omega : 0 < MME.tensorRank (MME.MMTensor F N N N))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hbound : (MME.tensorRank (MME.MMTensor F N N N) : ℝ) ≤
      (2 * C) * (N : ℝ) ^ (τ + δ / 2) := by
    have h1 : (MME.tensorRank (MME.MMTensor F N N N) : ℝ) ≤ 2 * (P.cost : ℝ) := by
      exact_mod_cast hrank_le
    linarith
  have hlog_le : Real.log (MME.tensorRank (MME.MMTensor F N N N) : ℝ) ≤
      Real.log (2 * C) + (τ + δ / 2) * Real.log (N : ℝ) := by
    have h2C_pos : 0 < 2 * C := by positivity
    have hrpow_pos : 0 < (N : ℝ) ^ (τ + δ / 2) := Real.rpow_pos_of_pos hN_pos _
    calc Real.log (MME.tensorRank (MME.MMTensor F N N N) : ℝ)
        ≤ Real.log ((2 * C) * (N : ℝ) ^ (τ + δ / 2)) := Real.log_le_log hrank_pos hbound
      _ = Real.log (2 * C) + Real.log ((N : ℝ) ^ (τ + δ / 2)) :=
          Real.log_mul (ne_of_gt h2C_pos) (ne_of_gt hrpow_pos)
      _ = Real.log (2 * C) + (τ + δ / 2) * Real.log (N : ℝ) := by
          rw [Real.log_rpow hN_pos]
  have hdiv_le : Real.log (MME.tensorRank (MME.MMTensor F N N N) : ℝ) / Real.log (N : ℝ) ≤
      Real.log (2 * C) / Real.log (N : ℝ) + (τ + δ / 2) := by
    rw [div_le_iff₀ hlogN_pos]
    calc Real.log (MME.tensorRank (MME.MMTensor F N N N) : ℝ)
        ≤ Real.log (2 * C) + (τ + δ / 2) * Real.log (N : ℝ) := hlog_le
      _ = (Real.log (2 * C) / Real.log (N : ℝ) + (τ + δ / 2)) * Real.log (N : ℝ) := by
          field_simp [ne_of_gt hlogN_pos]
  have hbnd : BddBelow (Set.range (fun m : ℕ =>
      if 1 < m then Real.log (MME.tensorRank (MME.MMTensor F m m m) : ℝ) / Real.log (m : ℝ) else 3)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨m, rfl⟩
    dsimp only
    split_ifs with hm
    · apply div_nonneg
      · exact Real.log_nonneg (by exact_mod_cast SimpleOmega94.Homogenization.one_le_tensorRank_MMTensor (by omega))
      · exact le_of_lt (Real.log_pos (by exact_mod_cast hm))
    · norm_num
  have hexp_le : MME.matMulExp F ≤
      Real.log (MME.tensorRank (MME.MMTensor F N N N) : ℝ) / Real.log (N : ℝ) := by
    have h := ciInf_le hbnd N
    simpa [MME.matMulExp, show 1 < N by omega] using h
  linarith
