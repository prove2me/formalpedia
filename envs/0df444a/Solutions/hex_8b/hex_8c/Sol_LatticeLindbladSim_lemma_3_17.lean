-- Prove2me | solution 1 for LatticeLindbladSim.lemma_3_17
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:47:40.602759+00:00
-- url     : https://prove2.me/submissions/5daa6da2-4e73-4e41-8137-4bda6fb96179

import Mathlib
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model

set_option autoImplicit false

open Matrix
open scoped Matrix

open LatticeLindbladSim
/-- **Lemma 3.17** (arXiv:2609.36203v1, pp. 19–21). Let `H_2` have the orthonormal basis `X`
(with `|0⟩_{H_2} = |x₀⟩`), `H_1` the basis `ι` and `H_A` the basis `α` (with `|0⟩_{H_A} = |a₀⟩`).
Let `O = ∑_{x,y} f(x,y) O_{x,y} ⊗ |x⟩⟨y|` with `f > 0` symmetric, `W = ∑_{x,y} O_{y,x} ⊗ |x,y⟩⟨x,y|` on
`H_1 ⊗ H_2^{⊗2}`, `g ≥ 0` with `g(x,y) g(y,x) = f(x,y)²`, `Z > max_x ∑_y g(x,y)`, and `U_in` a unitary on
`H_2^{⊗2} ⊗ H_A` with `U_in|x⟩|0⟩|0⟩ = Z^{−1/2} ∑_y √g(x,y) |x⟩|y⟩|0⟩ + |⊥_x⟩`,
`(I ⊗ I ⊗ |0⟩⟨0|)|⊥_x⟩ = 0`. Then the circuit of Eq. (83) — `U_in` on the two `H_2` registers and the
second `H_A` register, `W` on `H_1` and the two `H_2` registers, the swap of the two `H_2` registers,
`U_in†` on the two `H_2` registers and the first `H_A` register, with the second `H_2` register and both
`H_A` registers prepared in and projected onto `|0⟩` — equals `O/Z`. Registers are ordered
`(H_1, H_2, H_2, H_A, H_A)`. -/
theorem solution {ι X α : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    [Fintype α] [DecidableEq α] (x₀ : X) (a₀ : α) (O : X → X → Op ι) (f g : X → X → ℝ)
    (hf : ∀ x y, 0 < f x y) (hfs : ∀ x y, f x y = f y x) (hg : ∀ x y, 0 ≤ g x y)
    (hgf : ∀ x y, g x y * g y x = f x y ^ 2) (Z : ℝ) (hZ : ∀ x, ∑ y, g x y < Z)
    (Uin : Op ((X × X) × α)) (hU : Uin ∈ Matrix.unitaryGroup ((X × X) × α) ℂ)
    (hUin : ∀ x x' y, Uin ((x', y), a₀) ((x, x₀), a₀) =
      if x' = x then ((Real.sqrt (g x y / Z) : ℝ) : ℂ) else 0) :
    let Wm : Op (ι × X × X × α × α) := fun r c =>
      if r.2.1 = c.2.1 ∧ r.2.2.1 = c.2.2.1 ∧ r.2.2.2 = c.2.2.2 then O r.2.2.1 r.2.1 r.1 c.1 else 0
    let Uin2 : Op (ι × X × X × α × α) := fun r c =>
      if r.1 = c.1 ∧ r.2.2.2.1 = c.2.2.2.1 then
        Uin ((r.2.1, r.2.2.1), r.2.2.2.2) ((c.2.1, c.2.2.1), c.2.2.2.2) else 0
    let UinDag1 : Op (ι × X × X × α × α) := fun r c =>
      if r.1 = c.1 ∧ r.2.2.2.2 = c.2.2.2.2 then
        Uinᴴ ((r.2.1, r.2.2.1), r.2.2.2.1) ((c.2.1, c.2.2.1), c.2.2.2.1) else 0
    let swap : Op (ι × X × X × α × α) := fun r c =>
      if r.1 = c.1 ∧ r.2.1 = c.2.2.1 ∧ r.2.2.1 = c.2.1 ∧ r.2.2.2 = c.2.2.2 then 1 else 0
    ∀ (i i' : ι) (x x' : X),
      (UinDag1 * swap * Wm * Uin2) (i, x, x₀, a₀, a₀) (i', x', x₀, a₀, a₀) =
        ((f x x' / Z : ℝ) : ℂ) * O x x' i i'  := by
  intro Wm Uin2 UinDag1 swap i i' x x'
  have hZpos : 0 < Z := by
    have h1 := hZ x₀
    have h2 : 0 ≤ ∑ y, g x₀ y := Finset.sum_nonneg (fun y _ => hg x₀ y)
    linarith
  -- the column `(Wm * Uin2)(·, C)`
  have h1 : ∀ m : ι × X × X × α × α, (Wm * Uin2) m (i', x', x₀, a₀, a₀) =
      if m.2.2.2.1 = a₀ then O m.2.2.1 m.2.1 m.1 i' * Uin ((m.2.1, m.2.2.1), m.2.2.2.2) ((x', x₀), a₀)
      else 0 := by
    intro m
    rw [Matrix.mul_apply, Finset.sum_eq_single (i', m.2.1, m.2.2.1, m.2.2.2)]
    · simp only [Wm, Uin2, and_self, if_true, true_and]
      split_ifs <;> simp
    · intro c _ hc
      simp only [Wm, Uin2]
      by_cases hw : m.2.1 = c.2.1 ∧ m.2.2.1 = c.2.2.1 ∧ m.2.2.2 = c.2.2.2
      · rw [if_pos hw]
        have hci : c.1 ≠ i' := by
          intro h
          apply hc
          obtain ⟨c1, c2, c3, c4⟩ := c
          simp only at hw h
          obtain ⟨e1, e2, e3⟩ := hw
          subst e1 e2 e3 h
          rfl
        rw [if_neg (fun h => hci h.1), mul_zero]
      · rw [if_neg hw, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  -- the column `(swap * (Wm * Uin2))(·, C)`
  have h2 : ∀ m : ι × X × X × α × α, (swap * (Wm * Uin2)) m (i', x', x₀, a₀, a₀) =
      (Wm * Uin2) (m.1, m.2.2.1, m.2.1, m.2.2.2) (i', x', x₀, a₀, a₀) := by
    intro m
    rw [Matrix.mul_apply, Finset.sum_eq_single (m.1, m.2.2.1, m.2.1, m.2.2.2)]
    · simp [swap]
    · intro c _ hc
      simp only [swap]
      rw [if_neg, zero_mul]
      rintro ⟨e1, e2, e3, e4⟩
      apply hc
      obtain ⟨c1, c2, c3, c4⟩ := c
      simp only at e1 e2 e3 e4
      subst e1 e2 e3 e4
      rfl
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply,
    Finset.sum_eq_single (i, x, x', a₀, a₀)]
  · rw [h2, h1]
    simp only [UinDag1, and_self, if_true, Matrix.conjTranspose_apply]
    rw [hUin x x x', hUin x' x' x]
    simp only [if_true]
    have hsq : Real.sqrt (g x x' / Z) * Real.sqrt (g x' x / Z) = f x x' / Z := by
      rw [← Real.sqrt_mul (div_nonneg (hg x x') hZpos.le)]
      have e : g x x' / Z * (g x' x / Z) = (f x x' / Z) ^ 2 := by
        rw [div_pow, ← hgf x x']
        field_simp
      rw [e, Real.sqrt_sq (div_nonneg (hf x x').le hZpos.le)]
    rw [Complex.star_def, Complex.conj_ofReal]
    rw [show ((Real.sqrt (g x x' / Z) : ℝ) : ℂ) * (O x x' i i' * ((Real.sqrt (g x' x / Z) : ℝ) : ℂ)) =
      (((Real.sqrt (g x x' / Z) * Real.sqrt (g x' x / Z) : ℝ)) : ℂ) * O x x' i i' by
        push_cast
        ring]
    rw [hsq]
  · intro m _ hm
    rw [h2, h1]
    simp only [UinDag1, Matrix.conjTranspose_apply]
    by_cases hA : i = m.1 ∧ a₀ = m.2.2.2.2
    · rw [if_pos hA]
      by_cases hB : m.2.2.2.1 = a₀
      · rw [if_pos hB]
        obtain ⟨m1, m2, m3, m4, m5⟩ := m
        simp only at hA hB ⊢
        obtain ⟨e1, e2⟩ := hA
        subst e1 e2 hB
        by_cases hx : m2 = x
        · have hx' : m3 ≠ x' := by
            intro h
            apply hm
            rw [hx, h]
          rw [hUin x' m3 m2, if_neg hx', mul_zero, mul_zero]
        · rw [hUin x m2 m3, if_neg hx, star_zero, zero_mul]
      · rw [if_neg hB, mul_zero]
    · rw [if_neg hA, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h
