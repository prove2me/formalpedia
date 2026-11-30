-- Prove2me | solution 1 for FermionModewise.clifford
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-11-30T04:24:39.109778+00:00
-- url     : https://prove2.me/submissions/fbabfecc-5df5-4f89-bad2-8f74ac680fab

import Mathlib
import Definitions.hex_c7.hex_6c.Def_FermionModewise_IsCAR
import Definitions.hex_53.hex_ea.Def_FermionModewise_majorana

open Matrix

open FermionModewise

/-! The quadratures are `majorana b (i, 0) = b i + b iᴴ` and
`majorana b (i, 1) = I • (b i − b iᴴ)`. The Clifford part is proved by
expanding these four combinations per mode against the CAR
`{b i, b j} = 0`, `{b i, b jᴴ} = δ_ij` (and their adjoints); the
backward direction rewrites `b i` as `(γ_(i,0) − I γ_(i,1))/2` and
expands. Each case below is one such combination. -/

namespace P2MHole01_27c2114d
theorem solution {ι μ : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] [inst_2 : DecidableEq μ]
  (b : μ → Matrix ι ι ℂ) (p : μ × Fin (2 : ℕ)) (hp : p.2 = (0 : Fin (2 : ℕ))) : (majorana b p)ᴴ = majorana b p := by
  have h : majorana b p = b p.1 + (b p.1)ᴴ := by
    simp [majorana, hp]
  rw [h]
  rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm]
end P2MHole01_27c2114d

/-- The parity-0 quadrature `γ_(p,0) = b + bᴴ` is Hermitian (adjoint is an involution,
`add_comm`). -/
theorem clifford_herm_0 {ι μ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq μ]
    (b : μ → Matrix ι ι ℂ) (p : μ × Fin 2) (hp : p.2 = 0) :
    (majorana b p)ᴴ = majorana b p := by
  (first | exact P2MHole01_27c2114d.solution b p hp | (apply P2MHole01_27c2114d.solution <;> assumption))

namespace P2MHole02_1982bbb8
theorem solution {ι μ : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] [inst_2 : DecidableEq μ]
  (b : μ → Matrix ι ι ℂ) (p : μ × Fin (2 : ℕ)) (hp : ¬p.2 = (0 : Fin (2 : ℕ))) : (majorana b p)ᴴ = majorana b p := by
  have hM : majorana b p = Complex.I • (b p.1 - (b p.1)ᴴ) := by
    simp [majorana, hp]
  rw [hM]
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply]
  simp [Complex.conj_I]
  ring
end P2MHole02_1982bbb8

/-- The parity-1 quadrature `γ_(p,1) = I • (b − bᴴ)` is Hermitian (uses `Iᴴ = −I` and
`I • −X = −I • X`). -/
theorem clifford_herm_1 {ι μ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq μ]
    (b : μ → Matrix ι ι ℂ) (p : μ × Fin 2) (hp : ¬ p.2 = 0) :
    (majorana b p)ᴴ = majorana b p := by
  (first | exact P2MHole02_1982bbb8.solution b p hp | (apply P2MHole02_1982bbb8.solution <;> assumption))

namespace P2MHole03_f9e92436
/-- Taking the adjoint of `{A, B} = 0` gives `{Aᴴ, Bᴴ} = 0`. -/
theorem anticommutator_adj_zero {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (h : A * B + B * A = 0) :
    Aᴴ * Bᴴ + Bᴴ * Aᴴ = 0 := by
  calc
    Aᴴ * Bᴴ + Bᴴ * Aᴴ = Bᴴ * Aᴴ + Aᴴ * Bᴴ := by rw [add_comm]
    _ = (A * B + B * A)ᴴ := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    _ = 0 := by simp [h]

theorem solution {ι μ : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] [inst_2 : DecidableEq μ]
  (b : μ → Matrix ι ι ℂ) (h : IsCAR b) (p q : μ × Fin (2 : ℕ)) (hp : p.2 = (0 : Fin (2 : ℕ)))
  (hq : q.2 = (0 : Fin (2 : ℕ))) :
  majorana b p * majorana b q + majorana b q * majorana b p =
    (if p = q then (2 : ℂ) else (0 : ℂ)) • (1 : Matrix ι ι ℂ) := by
  set A : Matrix ι ι ℂ := b p.1 with hA
  set B : Matrix ι ι ℂ := b q.1 with hB
  have hmp : majorana b p = A + Aᴴ := by
    dsimp [majorana]
    rw [if_pos hp]
  have hmq : majorana b q = B + Bᴴ := by
    dsimp [majorana]
    rw [if_pos hq]
  have h1 : A * B + B * A = 0 := h.1 p.1 q.1
  have h2 : A * Bᴴ + Bᴴ * A = if p.1 = q.1 then (1 : Matrix ι ι ℂ) else 0 := h.2 p.1 q.1
  have h3 : Aᴴ * B + B * Aᴴ = if q.1 = p.1 then (1 : Matrix ι ι ℂ) else 0 := by
    rw [add_comm]
    exact h.2 q.1 p.1
  have h4 : Aᴴ * Bᴴ + Bᴴ * Aᴴ = 0 := anticommutator_adj_zero A B (h.1 p.1 q.1)
  by_cases hpq : p.1 = q.1
  · have hpq' : p = q := by
      apply Prod.ext
      · exact hpq
      · simp [hp, hq]
    have hiff1 : (if p = q then (2 : ℂ) else (0 : ℂ)) = (2 : ℂ) := by
      simp [hpq']
    calc
      majorana b p * majorana b q + majorana b q * majorana b p
        = (A + Aᴴ) * (B + Bᴴ) + (B + Bᴴ) * (A + Aᴴ) := by rw [hmp, hmq]
      _ = (A * B + B * A) + (A * Bᴴ + Bᴴ * A) + (Aᴴ * B + B * Aᴴ) + (Aᴴ * Bᴴ + Bᴴ * Aᴴ) := by
        simp [add_mul, mul_add]
        abel
      _ = 0 + (if p.1 = q.1 then (1 : Matrix ι ι ℂ) else 0) +
          (if q.1 = p.1 then (1 : Matrix ι ι ℂ) else 0) + 0 := by
        simp [h1, h2, h3, h4]
      _ = (if p = q then (2 : ℂ) else (0 : ℂ)) • (1 : Matrix ι ι ℂ) := by
        simp [hpq, hiff1, two_smul]
  · have hne : p ≠ q := by
      intro hne'
      exact hpq (by simp [hne'])
    have hne1 : q.1 ≠ p.1 := fun h => hpq h.symm
    calc
      majorana b p * majorana b q + majorana b q * majorana b p
        = (A + Aᴴ) * (B + Bᴴ) + (B + Bᴴ) * (A + Aᴴ) := by rw [hmp, hmq]
      _ = (A * B + B * A) + (A * Bᴴ + Bᴴ * A) + (Aᴴ * B + B * Aᴴ) + (Aᴴ * Bᴴ + Bᴴ * Aᴴ) := by
        simp [add_mul, mul_add]
        abel
      _ = 0 := by
        simp [h1, h2, h3, h4, hpq, hne1]
      _ = (if p = q then (2 : ℂ) else (0 : ℂ)) • (1 : Matrix ι ι ℂ) := by
        simp [hne, zero_smul]
end P2MHole03_f9e92436

/-- Forward, same mode parity 0: expanding `b i + b iᴴ` against the CAR gives
`{γ_(p,0), γ_(q,0)} = 2` for `p.1 = q.1` and `0` otherwise. -/
-- riskiest
theorem clifford_fwd_00 {ι μ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq μ]
    (b : μ → Matrix ι ι ℂ) (h : IsCAR b) (p q : μ × Fin 2)
    (hp : p.2 = 0) (hq : q.2 = 0) :
    majorana b p * majorana b q + majorana b q * majorana b p =
      (if p = q then (2 : ℂ) else 0) • (1 : Matrix ι ι ℂ) := by
  (first | exact P2MHole03_f9e92436.solution b h p q hp hq | (apply P2MHole03_f9e92436.solution <;> assumption))

namespace P2MHole04_b8adf6d5
/-- A scalar factors through a matrix product:
`(c • X) * (d • Y) = (c * d) • (X * Y)` for complex matrices. -/
theorem smul_smul_mul_matrix {ι : Type} [Fintype ι] [DecidableEq ι] (c d : ℂ) (X Y : Matrix ι ι ℂ) :
    (c • X) * (d • Y) = (c * d) • (X * Y) := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.mul_apply]
  calc
    _ = ∑ x, (c * d) * (X i x * Y x j) := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = (c * d) * ∑ x, X i x * Y x j := by rw [Finset.mul_sum]

/-- In `Fin 2`, "not zero" means "one". -/
theorem fin2_ne_zero_is_one (n : Fin 2) (hn : ¬n = 0) : n = 1 := by
  have hnz : n.1 ≠ 0 := by
    intro heq
    exact hn (Fin.ext heq)
  have : n.1 = 1 := by
    have hlt : n.1 < 2 := n.isLt
    omega
  exact Fin.ext this

/-- `{b_i†, b_j†} = 0`, the adjoint of the first CAR clause. -/
theorem iscar_anti_dag {ι μ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq μ]
    (b : μ → Matrix ι ι ℂ) (h : IsCAR b) (i j : μ) :
    (b i)ᴴ * (b j)ᴴ + (b j)ᴴ * (b i)ᴴ = 0 := by
  have h1 : b i * b j + b j * b i = 0 := h.1 i j
  have : (b i * b j + b j * b i)ᴴ = (0 : Matrix ι ι ℂ) := by
    rw [h1]
    simp
  simpa [star_add, star_mul, add_comm] using this

/-- `(b_i)† b_j + (b_j) (b_i)† = δ_ij 1`, the adjoint of the second CAR clause. -/
theorem iscar_dag {ι μ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq μ]
    (b : μ → Matrix ι ι ℂ) (h : IsCAR b) (i j : μ) :
    (b i)ᴴ * (b j) + (b j) * (b i)ᴴ =
      (if i = j then (1 : Matrix ι ι ℂ) else (0 : Matrix ι ι ℂ)) := by
  have h2 : b i * (b j)ᴴ + (b j)ᴴ * b i =
      (if i = j then (1 : Matrix ι ι ℂ) else (0 : Matrix ι ι ℂ)) := h.2 i j
  have : (b i * (b j)ᴴ + (b j)ᴴ * b i)ᴴ =
      ((if i = j then (1 : Matrix ι ι ℂ) else (0 : Matrix ι ι ℂ)))ᴴ := by rw [h2]
  have hstar : ((if i = j then (1 : Matrix ι ι ℂ) else (0 : Matrix ι ι ℂ)))ᴴ =
      (if i = j then (1 : Matrix ι ι ℂ) else (0 : Matrix ι ι ℂ)) := by
    split_ifs <;> simp
  simp at this
  rw [hstar] at this
  simpa [add_comm] using this

/-- Expansion of the anticommutator of two anti-Hermitian parts. -/
theorem anticommutator_expand {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    (A - Aᴴ) * (B - Bᴴ) + (B - Bᴴ) * (A - Aᴴ) =
      (A * B + B * A) + (Aᴴ * Bᴴ + Bᴴ * Aᴴ) - (A * Bᴴ + Bᴴ * A) - (Aᴴ * B + B * Aᴴ) := by
  simp only [sub_mul, mul_sub]
  abel

/-- The anticommutator of the anti-Hermitian parts of two CAR modes:
`{b_i - b_i†, b_j - b_j†} = -(δ_ij 1 + δ_ij 1)`. -/
theorem anticomm_antihermitian {ι μ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq μ]
    (b : μ → Matrix ι ι ℂ) (h : IsCAR b) (i j : μ) :
    (b i - (b i)ᴴ) * (b j - (b j)ᴴ) + (b j - (b j)ᴴ) * (b i - (b i)ᴴ) =
      -((if i = j then (1 : Matrix ι ι ℂ) else (0 : Matrix ι ι ℂ)) +
        (if i = j then (1 : Matrix ι ι ℂ) else (0 : Matrix ι ι ℂ))) := by
  have hA : b i * b j + b j * b i = 0 := h.1 i j
  have hA2 : (b i)ᴴ * (b j)ᴴ + (b j)ᴴ * (b i)ᴴ = 0 := iscar_anti_dag b h i j
  have hB : b i * (b j)ᴴ + (b j)ᴴ * b i =
      (if i = j then (1 : Matrix ι ι ℂ) else (0 : Matrix ι ι ℂ)) := h.2 i j
  have hB2 : (b i)ᴴ * (b j) + (b j) * (b i)ᴴ =
      (if i = j then (1 : Matrix ι ι ℂ) else (0 : Matrix ι ι ℂ)) := iscar_dag b h i j
  calc
    _ = (b i * b j + b j * b i) +
        ((b i)ᴴ * (b j)ᴴ + (b j)ᴴ * (b i)ᴴ) -
        (b i * (b j)ᴴ + (b j)ᴴ * b i) -
        ((b i)ᴴ * (b j) + (b j) * (b i)ᴴ) := by
      rw [anticommutator_expand]
    _ = 0 + 0 - (if i = j then (1 : Matrix ι ι ℂ) else (0 : Matrix ι ι ℂ)) -
        (if i = j then (1 : Matrix ι ι ℂ) else (0 : Matrix ι ι ℂ)) := by
      rw [hA, hA2, hB, hB2]
    _ = -((if i = j then (1 : Matrix ι ι ℂ) else (0 : Matrix ι ι ℂ)) +
          (if i = j then (1 : Matrix ι ι ℂ) else (0 : Matrix ι ι ℂ))) := by
      abel

theorem solution {ι μ : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] [inst_2 : DecidableEq μ]
  (b : μ → Matrix ι ι ℂ) (h : IsCAR b) (p q : μ × Fin (2 : ℕ)) (hp : ¬p.2 = (0 : Fin (2 : ℕ)))
  (hq : ¬q.2 = (0 : Fin (2 : ℕ))) :
  majorana b p * majorana b q + majorana b q * majorana b p =
    (if p = q then (2 : ℂ) else (0 : ℂ)) • (1 : Matrix ι ι ℂ) := by
  -- p.2 = q.2 = 1, so both labels pick the second quadrature
  have hp2 : p.2 = (1 : Fin 2) := fin2_ne_zero_is_one p.2 hp
  have hq2 : q.2 = (1 : Fin 2) := fin2_ne_zero_is_one q.2 hq
  have hp1 : majorana b p = Complex.I • (b p.1 - (b p.1)ᴴ) := by
    simp [majorana, hp2]
  have hq1 : majorana b q = Complex.I • (b q.1 - (b q.1)ᴴ) := by
    simp [majorana, hq2]
  rw [hp1, hq1]
  let X : Matrix ι ι ℂ := b p.1 - (b p.1)ᴴ
  let Y : Matrix ι ι ℂ := b q.1 - (b q.1)ᴴ
  -- (I • X) * (I • Y) = (-1) • (X * Y), since I^2 = -1
  have hI : Complex.I * Complex.I = (-1 : ℂ) := by simp
  rw [smul_smul_mul_matrix, smul_smul_mul_matrix, hI]
  rw [← smul_add]
  -- CAR computation for the anticommutator of the anti-Hermitian parts
  have hXY : X * Y + Y * X =
      -((if p.1 = q.1 then (1 : Matrix ι ι ℂ) else (0 : Matrix ι ι ℂ)) +
        (if p.1 = q.1 then (1 : Matrix ι ι ℂ) else (0 : Matrix ι ι ℂ))) := by
    dsimp only [X, Y]
    simpa using anticomm_antihermitian b h p.1 q.1
  rw [hXY]
  -- p.2 = q.2, so p = q is decided by p.1 = q.1
  by_cases h1 : p.1 = q.1
  · have h2 : p = q := by
      apply Prod.ext
      · exact h1
      · simp [hp2, hq2]
    rw [if_pos h2]
    simp only [if_pos h1, smul_neg, neg_smul, one_smul, neg_neg]
    simp [two_smul]
  · have h2 : p ≠ q := by
      intro hp
      have : p.1 = q.1 := by rw [hp]
      contradiction
    rw [if_neg h2]
    simp only [if_neg h1]
    simp
end P2MHole04_b8adf6d5

/-- Forward, same mode parity 1: the `I` factors contribute `I² = −1`, giving
`{γ_(p,1), γ_(q,1)} = 2` for `p.1 = q.1` and `0` otherwise. -/
theorem clifford_fwd_11 {ι μ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq μ]
    (b : μ → Matrix ι ι ℂ) (h : IsCAR b) (p q : μ × Fin 2)
    (hp : ¬ p.2 = 0) (hq : ¬ q.2 = 0) :
    majorana b p * majorana b q + majorana b q * majorana b p =
      (if p = q then (2 : ℂ) else 0) • (1 : Matrix ι ι ℂ) := by
  (first | exact P2MHole04_b8adf6d5.solution b h p q hp hq | (apply P2MHole04_b8adf6d5.solution <;> assumption))

namespace P2MHole05_c4145111
theorem solution {ι μ : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] [inst_2 : DecidableEq μ]
  (b : μ → Matrix ι ι ℂ) (h : IsCAR b) (p q : μ × Fin (2 : ℕ)) (hp : p.2 = (0 : Fin (2 : ℕ)))
  (hq : ¬q.2 = (0 : Fin (2 : ℕ))) :
  majorana b p * majorana b q + majorana b q * majorana b p =
    (if p = q then (2 : ℂ) else (0 : ℂ)) • (1 : Matrix ι ι ℂ) := by
  have hne : p ≠ q := by
    intro hpq
    exact hq (hpq ▸ hp)
  set A : Matrix ι ι ℂ := b p.1
  set B : Matrix ι ι ℂ := b q.1
  have hp_maj : majorana b p = A + A.conjTranspose := by rw [majorana, if_pos hp]
  have hq_maj : majorana b q = Complex.I • (B - B.conjTranspose) := by rw [majorana, if_neg hq]
  rw [hp_maj, hq_maj, if_neg hne, zero_smul]
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
  -- goal: I • ((A + Aᴴ) * (B - Bᴴ) + (B - Bᴴ) * (A + Aᴴ)) = 0
  have hinner : (A + A.conjTranspose) * (B - B.conjTranspose) +
      (B - B.conjTranspose) * (A + A.conjTranspose) = 0 := by
    let v2 : Matrix ι ι ℂ := if p.1 = q.1 then (1 : Matrix ι ι ℂ) else (0 : Matrix ι ι ℂ)
    let v3 : Matrix ι ι ℂ := if q.1 = p.1 then (1 : Matrix ι ι ℂ) else (0 : Matrix ι ι ℂ)
    have hab : A * B + B * A = 0 := by simpa [A, B] using h.1 p.1 q.1
    have habH0 : B.conjTranspose * A.conjTranspose + A.conjTranspose * B.conjTranspose = 0 := by
      have h' : (A * B + B * A).conjTranspose = (0 : Matrix ι ι ℂ).conjTranspose := by rw [hab]
      simpa [conjTranspose_add, conjTranspose_mul] using h'
    have habH : A.conjTranspose * B.conjTranspose + B.conjTranspose * A.conjTranspose = 0 := by
      rw [add_comm]; exact habH0
    have habH2 : A * B.conjTranspose + B.conjTranspose * A = v2 := by
      simpa [A, B] using h.2 p.1 q.1
    have habH3 : B * A.conjTranspose + A.conjTranspose * B = v3 := by
      simpa [A, B] using h.2 q.1 p.1
    have hv : v3 = v2 := by
      by_cases hpq : p.1 = q.1
      · simp [v2, v3, if_pos hpq, if_pos hpq.symm]
      · have : ¬q.1 = p.1 := by intro hh; apply hpq; exact hh.symm
        simp [v2, v3, if_neg hpq, if_neg this]
    have h1 : B * A = -(A * B) := (neg_eq_of_add_eq_zero_right hab).symm
    have h4 : B.conjTranspose * A.conjTranspose = -(A.conjTranspose * B.conjTranspose) :=
      (neg_eq_of_add_eq_zero_right habH).symm
    have h2 : B.conjTranspose * A = v2 - A * B.conjTranspose := by
      have : v2 = B.conjTranspose * A + A * B.conjTranspose := by rw [habH2.symm, add_comm]
      exact (sub_eq_of_eq_add this).symm
    have h3 : B * A.conjTranspose = v3 - A.conjTranspose * B := by
      have : v3 = B * A.conjTranspose + A.conjTranspose * B := by rw [habH3.symm, add_comm]
      exact (sub_eq_of_eq_add this).symm
    simp only [add_mul, mul_add, mul_sub, sub_mul]
    rw [h1, h4, h2, h3, hv]
    abel
  rw [hinner, smul_zero]
end P2MHole05_c4145111

/-- Forward, mixed parity `0,1`: every product pairs with an anticommutator
`{b, b}` or `{b, bᴴ}` which is `0`, so `{γ_(p,0), γ_(q,1)} = 0`. -/
theorem clifford_fwd_01 {ι μ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq μ]
    (b : μ → Matrix ι ι ℂ) (h : IsCAR b) (p q : μ × Fin 2)
    (hp : p.2 = 0) (hq : ¬ q.2 = 0) :
    majorana b p * majorana b q + majorana b q * majorana b p =
      (if p = q then (2 : ℂ) else 0) • (1 : Matrix ι ι ℂ) := by
  (first | exact P2MHole05_c4145111.solution b h p q hp hq | (apply P2MHole05_c4145111.solution <;> assumption))

namespace P2MHole06_d5dd9732
theorem solution {ι μ : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] [inst_2 : DecidableEq μ]
  (b : μ → Matrix ι ι ℂ) (h : IsCAR b) (p q : μ × Fin (2 : ℕ)) (hp : ¬p.2 = (0 : Fin (2 : ℕ)))
  (hq : q.2 = (0 : Fin (2 : ℕ))) :
  majorana b p * majorana b q + majorana b q * majorana b p =
    (if p = q then (2 : ℂ) else (0 : ℂ)) • (1 : Matrix ι ι ℂ) := by
  -- p.2 is a Fin 2 which is not 0, hence p.2 = 1, so p ≠ q.
  have hp1 : p.2 = 1 := Fin.eq_one_of_ne_zero p.2 hp
  have hne : p ≠ q := by
    intro h
    apply hp
    simp [hq, h]
  -- Unfold the quadratures: majorana b p = I • (A - Aᴴ), majorana b q = B + Bᴴ,
  -- and the right-hand side becomes 0 (since p ≠ q).
  simp only [majorana, hp1, hq, if_neg hne, zero_smul]
  let A := b p.1
  let B := b q.1
  -- CAR: {A, B} = 0, {A, Bᴴ} = δ, {Aᴴ, B} = δ, {Aᴴ, Bᴴ} = 0.
  have hAB : A * B + B * A = 0 := h.1 p.1 q.1
  have hD1 : A * Bᴴ + Bᴴ * A = (if p.1 = q.1 then (1 : Matrix ι ι ℂ) else 0) := h.2 p.1 q.1
  have hD2 : Aᴴ * B + B * Aᴴ = (if p.1 = q.1 then (1 : Matrix ι ι ℂ) else 0) := by
    rw [add_comm, h.2 q.1 p.1]
    by_cases hij : p.1 = q.1
    · simp [if_pos hij.symm, if_pos hij]
    · have hij' : q.1 ≠ p.1 := fun hEq => hij hEq.symm
      simp [if_neg hij', if_neg hij]
  have hABHc : Aᴴ * Bᴴ + Bᴴ * Aᴴ = 0 := by
    have h : (A * B + B * A)ᴴ = Bᴴ * Aᴴ + Aᴴ * Bᴴ := by
      simp only [conjTranspose_add, conjTranspose_mul]
    rw [add_comm, ← h, hAB]
    exact conjTranspose_zero
  -- {A - Aᴴ, B + Bᴴ} = 0.
  have hXY : (A - Aᴴ) * (B + Bᴴ) + (B + Bᴴ) * (A - Aᴴ) = 0 := by
    calc
      (A - Aᴴ) * (B + Bᴴ) + (B + Bᴴ) * (A - Aᴴ)
          = (A * B + B * A) + (A * Bᴴ + Bᴴ * A) - (Aᴴ * B + B * Aᴴ) - (Aᴴ * Bᴴ + Bᴴ * Aᴴ) := by
        simp only [sub_mul, mul_add, add_mul, sub_eq_add_neg, neg_mul, mul_neg]
        abel
      _ = 0 := by
        rw [hAB, hD1, hD2, hABHc]
        simp
  -- Factor the scalar I out of the products.
  show (Complex.I : ℂ) • (A - Aᴴ) * (B + Bᴴ) + (B + Bᴴ) * Complex.I • (A - Aᴴ) = 0
  calc
    (Complex.I : ℂ) • (A - Aᴴ) * (B + Bᴴ) + (B + Bᴴ) * Complex.I • (A - Aᴴ)
        = Complex.I • ((A - Aᴴ) * (B + Bᴴ)) + Complex.I • ((B + Bᴴ) * (A - Aᴴ)) := by
      rw [smul_mul, Matrix.mul_smul (B + Bᴴ)]
    _ = Complex.I • (((A - Aᴴ) * (B + Bᴴ)) + ((B + Bᴴ) * (A - Aᴴ))) := by
      rw [← smul_add]
    _ = 0 := by
      rw [hXY, smul_zero]
end P2MHole06_d5dd9732

/-- Forward, mixed parity `1,0`: the mirror image of `clifford_fwd_01`,
`{γ_(p,1), γ_(q,0)} = 0`. -/
theorem clifford_fwd_10 {ι μ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq μ]
    (b : μ → Matrix ι ι ℂ) (h : IsCAR b) (p q : μ × Fin 2)
    (hp : ¬ p.2 = 0) (hq : q.2 = 0) :
    majorana b p * majorana b q + majorana b q * majorana b p =
      (if p = q then (2 : ℂ) else 0) • (1 : Matrix ι ι ℂ) := by
  (first | exact P2MHole06_d5dd9732.solution b h p q hp hq | (apply P2MHole06_d5dd9732.solution <;> assumption))

namespace P2MHole07_af2d49a9
/- Expansion of the product that appears in `solution`:
   b_i = (1/2)(γ_(i,0) − I γ_(i,1)), and with I² = −1 the anticommutator of two such
   expressions is {γ_(i,0), γ_(j,0)} − {γ_(i,1), γ_(j,1)} minus the cross terms. -/
theorem ferm_clifford_expand {ι μ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq μ]
    (b : μ → Matrix ι ι ℂ) (i j : μ) :
    (majorana b (i, 0) - Complex.I • majorana b (i, 1)) *
        (majorana b (j, 0) - Complex.I • majorana b (j, 1)) +
    (majorana b (j, 0) - Complex.I • majorana b (j, 1)) *
        (majorana b (i, 0) - Complex.I • majorana b (i, 1)) =
    (majorana b (i, 0) * majorana b (j, 0) + majorana b (j, 0) * majorana b (i, 0)) -
    (majorana b (i, 1) * majorana b (j, 1) + majorana b (j, 1) * majorana b (i, 1)) -
    Complex.I • (majorana b (i, 0) * majorana b (j, 1) + majorana b (i, 1) * majorana b (j, 0) +
      majorana b (j, 0) * majorana b (i, 1) + majorana b (j, 1) * majorana b (i, 0)) := by
  set Ai := majorana b (i, 0)
  set Bi := majorana b (i, 1)
  set Aj := majorana b (j, 0)
  set Bj := majorana b (j, 1)
  have hI : Complex.I • Complex.I • (Bi * Bj) = -(Bi * Bj) := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hI' : Complex.I • Complex.I • (Bj * Bi) = -(Bj * Bi) := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have h1 : (Ai - Complex.I • Bi) * (Aj - Complex.I • Bj) =
        Ai * Aj - Complex.I • (Ai * Bj) - Complex.I • (Bi * Aj) - Bi * Bj := by
    rw [mul_sub, sub_mul, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
    rw [hI]
    abel
  have h2 : (Aj - Complex.I • Bj) * (Ai - Complex.I • Bi) =
        Aj * Ai - Complex.I • (Aj * Bi) - Complex.I • (Bj * Ai) - Bj * Bi := by
    rw [mul_sub, sub_mul, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
    rw [hI']
    abel
  rw [h1, h2]
  simp [add_smul, smul_add]
  abel

/- Factoring the two scalars (1/2) out of the product of matrices. -/
theorem ferm_clifford_scalar {ι : Type} [Fintype ι] [DecidableEq ι]
    (X Y : Matrix ι ι ℂ) :
    (1 / 2 : ℂ) • X * (1 / 2 : ℂ) • Y +
      (1 / 2 : ℂ) • Y * (1 / 2 : ℂ) • X =
    (1 / 4 : ℂ) • (X * Y + Y * X) := by
  ext x y
  simp
  ring

theorem solution {ι μ : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] [inst_2 : DecidableEq μ]
  (b : μ → Matrix ι ι ℂ)
  (hcl :
    ∀ (p q : μ × Fin (2 : ℕ)),
      majorana b p * majorana b q + majorana b q * majorana b p =
        (if p = q then (2 : ℂ) else (0 : ℂ)) • (1 : Matrix ι ι ℂ))
  (i j : μ) : b i * b j + b j * b i = (0 : Matrix ι ι ℂ) := by
  set Ai := majorana b (i, 0)
  set Bi := majorana b (i, 1)
  set Aj := majorana b (j, 0)
  set Bj := majorana b (j, 1)
  -- (6): the quadratures satisfy the Clifford relations.
  have hA : Ai * Aj + Aj * Ai = (if i = j then (2 : ℂ) else (0 : ℂ)) • (1 : Matrix ι ι ℂ) := by
    simpa using hcl (i, 0) (j, 0)
  have hB : Bi * Bj + Bj * Bi = (if i = j then (2 : ℂ) else (0 : ℂ)) • (1 : Matrix ι ι ℂ) := by
    simpa using hcl (i, 1) (j, 1)
  have hX : Ai * Bj + Bj * Ai = (0 : Matrix ι ι ℂ) := by
    have : (i, 0) ≠ (j, 1) := by intro h; simp_all
    simpa using hcl (i, 0) (j, 1)
  have hY : Bi * Aj + Aj * Bi = (0 : Matrix ι ι ℂ) := by
    have : (i, 1) ≠ (j, 0) := by intro h; simp_all
    simpa using hcl (i, 1) (j, 0)
  -- b_i = (γ_(i,0) − I γ_(i,1)) / 2.
  have hb : b i = (1 / 2 : ℂ) • (Ai - Complex.I • Bi) := by
    dsimp [Ai, Bi]
    ext x y
    simp [majorana, ← mul_assoc, Complex.I_mul_I]
    ring
  have hb' : b j = (1 / 2 : ℂ) • (Aj - Complex.I • Bj) := by
    dsimp [Aj, Bj]
    ext x y
    simp [majorana, ← mul_assoc, Complex.I_mul_I]
    ring
  -- The diagonal anticommutators cancel (they have the identical value).
  have hsub : (Ai * Aj + Aj * Ai) - (Bi * Bj + Bj * Bi) = (0 : Matrix ι ι ℂ) := by
    rw [hA, hB]
    simp
  -- The off-diagonal cross terms vanish.
  have hcrossterm :
      Complex.I • (Ai * Bj + Bi * Aj + Aj * Bi + Bj * Ai) = (0 : Matrix ι ι ℂ) := by
    have hc1 : Ai * Bj = -(Bj * Ai) := eq_neg_of_add_eq_zero_left hX
    have hb1 : Bi * Aj = -(Aj * Bi) := eq_neg_of_add_eq_zero_left hY
    have h0 : Ai * Bj + Bi * Aj + Aj * Bi + Bj * Ai = (0 : Matrix ι ι ℂ) := by
      rw [hc1, hb1]
      abel
    rw [h0]
    simp
  rw [hb, hb']
  rw [ferm_clifford_scalar (Ai - Complex.I • Bi) (Aj - Complex.I • Bj),
    ferm_clifford_expand b i j, hsub, hcrossterm]
  simp
end P2MHole07_af2d49a9

/-- Backward, first CAR clause: writing `b i = (γ_(i,0) − I γ_(i,1))/2` and
expanding, `{b i, b j}` is a linear combination of Clifford anticommutators that
vanishes (both when `i = j` and when `i ≠ j`). -/
theorem clifford_bwd_aa {ι μ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq μ]
    (b : μ → Matrix ι ι ℂ)
    (hcl : ∀ p q, majorana b p * majorana b q + majorana b q * majorana b p =
      (if p = q then (2 : ℂ) else 0) • (1 : Matrix ι ι ℂ))
    (i j : μ) :
    b i * b j + b j * b i = 0 := by
  (first | exact P2MHole07_af2d49a9.solution b hcl i j | (apply P2MHole07_af2d49a9.solution <;> assumption))

namespace P2MHole08_c2f36407
/-- `(I • I : ℂ) = -1`, as nested scalar multiplication. -/
lemma iI_neg_one : (Complex.I : ℂ) • (Complex.I : ℂ) = (-1 : ℂ) := by
  norm_num

/-- `(1/2 • 1/2 : ℂ) = 1/4`, as nested scalar multiplication. -/
lemma q14 : (1/2 : ℂ) • (1/2 : ℂ) = (1/4 : ℂ) := by
  ring

/-- `b i` in terms of its two quadratures. -/
lemma hb_halves {ι μ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq μ] (b : μ → Matrix ι ι ℂ) (i : μ) :
    b i = (1/2 : ℂ) • (majorana b (i, 0) - Complex.I • majorana b (i, 1)) := by
  have h0 : majorana b (i, 0) = b i + (b i)ᴴ := by
    rfl
  have h1 : majorana b (i, 1) = Complex.I • (b i - (b i)ᴴ) := by
    rfl
  rw [h0, h1]
  rw [← smul_assoc, iI_neg_one]
  module

/-- `(b j)ᵀ` in terms of its two quadratures. -/
lemma hbH_halves {ι μ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq μ] (b : μ → Matrix ι ι ℂ) (j : μ) :
    (b j)ᴴ = (1/2 : ℂ) • (majorana b (j, 0) + Complex.I • majorana b (j, 1)) := by
  have h0 : majorana b (j, 0) = b j + (b j)ᴴ := by
    rfl
  have h1 : majorana b (j, 1) = Complex.I • (b j - (b j)ᴴ) := by
    rfl
  rw [h0, h1]
  rw [← smul_assoc, iI_neg_one]
  module

/-- The quadrature labels of different components never collide: -/
lemma neq01 {μ : Type} [DecidableEq μ] (i j : μ) : ((i, 0) : μ × Fin 2) ≠ (j, 1) := by
  intro h
  injection h with h1 h2
  exact (by decide : (0 : Fin 2) ≠ 1) h2

/-- `I • (I • X) = -1 • X` for a matrix. -/
lemma iI_smul {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    (Complex.I : ℂ) • (Complex.I • X) = (-1 : ℂ) • X := by
  rw [← smul_assoc, iI_neg_one]

/-- Same, for the other mixed pair: -/
lemma neq10 {μ : Type} [DecidableEq μ] (i j : μ) : ((i, 1) : μ × Fin 2) ≠ (j, 0) := by
  intro h
  injection h with h1 h2
  exact (by decide : (1 : Fin 2) ≠ 0) h2

/-- `b i * (b j)ᵀ + (b j)ᵀ * b i` expanded in the quadratures (pure distributivity): -/
lemma expansion_halves {ι μ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq μ] (b : μ → Matrix ι ι ℂ) (i j : μ) :
    b i * (b j)ᴴ + (b j)ᴴ * b i =
      (1/4 : ℂ) •
        (majorana b (i, 0) * majorana b (j, 0) + majorana b (j, 0) * majorana b (i, 0) +
          Complex.I • (majorana b (i, 0) * majorana b (j, 1) + majorana b (j, 1) * majorana b (i, 0)) -
          Complex.I • (majorana b (i, 1) * majorana b (j, 0) + majorana b (j, 0) * majorana b (i, 1)) -
          (-1 : ℂ) • (majorana b (i, 1) * majorana b (j, 1) + majorana b (j, 1) * majorana b (i, 1))) := by
  rw [hb_halves b i, hbH_halves b j]
  have hXY : (1/2 : ℂ) • (majorana b (i, 0) - Complex.I • majorana b (i, 1)) *
        (1/2 : ℂ) • (majorana b (j, 0) + Complex.I • majorana b (j, 1)) =
      (1/4 : ℂ) • ((majorana b (i, 0) - Complex.I • majorana b (i, 1)) *
        (majorana b (j, 0) + Complex.I • majorana b (j, 1))) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_assoc, q14]
  have hYX : (1/2 : ℂ) • (majorana b (j, 0) + Complex.I • majorana b (j, 1)) *
        (1/2 : ℂ) • (majorana b (i, 0) - Complex.I • majorana b (i, 1)) =
      (1/4 : ℂ) • ((majorana b (j, 0) + Complex.I • majorana b (j, 1)) *
        (majorana b (i, 0) - Complex.I • majorana b (i, 1))) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_assoc, q14]
  rw [hXY, hYX]
  rw [mul_add, sub_mul, sub_mul, add_mul, mul_sub, mul_sub]
  simp [iI_smul]
  module

theorem solution {ι μ : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] [inst_2 : DecidableEq μ]
  (b : μ → Matrix ι ι ℂ)
  (hcl :
    ∀ (p q : μ × Fin (2 : ℕ)),
      majorana b p * majorana b q + majorana b q * majorana b p =
        (if p = q then (2 : ℂ) else (0 : ℂ)) • (1 : Matrix ι ι ℂ))
  (i j : μ) : b i * (b j)ᴴ + (b j)ᴴ * b i = if i = j then (1 : Matrix ι ι ℂ) else (0 : Matrix ι ι ℂ) := by
  rw [expansion_halves b i j]
  rw [hcl ⟨i, 0⟩ ⟨j, 0⟩, hcl ⟨i, 0⟩ ⟨j, 1⟩, hcl ⟨i, 1⟩ ⟨j, 0⟩, hcl ⟨i, 1⟩ ⟨j, 1⟩]
  by_cases hij : i = j
  · rw [if_pos hij]
    have h00 : ((i, 0) : μ × Fin 2) = (j, 0) := by
      simp [hij]
    have h11 : ((i, 1) : μ × Fin 2) = (j, 1) := by
      simp [hij]
    rw [if_pos h00, if_pos h11, if_neg (neq01 i j), if_neg (neq10 i j)]
    module
  · rw [if_neg hij]
    have h00 : ((i, 0) : μ × Fin 2) ≠ (j, 0) := by
      intro h
      exact hij (Prod.ext_iff.mp h).1
    have h11 : ((i, 1) : μ × Fin 2) ≠ (j, 1) := by
      intro h
      exact hij (Prod.ext_iff.mp h).1
    rw [if_neg h00, if_neg h11, if_neg (neq01 i j), if_neg (neq10 i j)]
    module
end P2MHole08_c2f36407

/-- Backward, second CAR clause: `b i = (γ_(i,0) − I γ_(i,1))/2` and
`b iᴴ = (γ_(i,0) + I γ_(i,1))/2`, so `{b i, b jᴴ}` is a linear combination of
Clifford anticommutators equal to `1` for `i = j` and `0` otherwise. -/
theorem clifford_bwd_adj {ι μ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq μ]
    (b : μ → Matrix ι ι ℂ)
    (hcl : ∀ p q, majorana b p * majorana b q + majorana b q * majorana b p =
      (if p = q then (2 : ℂ) else 0) • (1 : Matrix ι ι ℂ))
    (i j : μ) :
    b i * (b j)ᴴ + (b j)ᴴ * b i = (if i = j then (1 : Matrix ι ι ℂ) else 0) := by
  (first | exact P2MHole08_c2f36407.solution b hcl i j | (apply P2MHole08_c2f36407.solution <;> assumption))

/-- **Clifford relations of the quadratures** (Botero–Reznik, arXiv:quant-ph/0404176v3, eq. (5),
p.3, and eq. (6), p.4): the quadratures `γ = majorana b` are Hermitian, and the anticommutation
relations of the modes `b` are equivalent to the Clifford algebra `{γ_α, γ_β} = 2 δ_αβ`.

**Formalization Note.** The page says the anticommutation relations are "a consequence of" (6)
satisfied by the `γ_α`; both directions are stated. Quadratures are indexed by `μ × Fin 2`
(see `majorana`). -/
theorem solution {ι μ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq μ]
    (b : μ → Matrix ι ι ℂ) :
    (∀ p, (majorana b p)ᴴ = majorana b p) ∧
      (IsCAR b ↔ ∀ p q, majorana b p * majorana b q + majorana b q * majorana b p =
        (if p = q then (2 : ℂ) else 0) • (1 : Matrix ι ι ℂ)) := by
  refine ⟨?_, ?_⟩
  · -- the quadratures are Hermitian
    intro p
    by_cases hp : p.2 = 0
    · exact clifford_herm_0 b p hp
    · exact clifford_herm_1 b p hp
  · -- CAR of the modes  ↔  Clifford algebra of the quadratures
    constructor
    · intro h p q
      by_cases hp : p.2 = 0
      · by_cases hq : q.2 = 0
        · exact clifford_fwd_00 b h p q hp hq
        · exact clifford_fwd_01 b h p q hp hq
      · by_cases hq : q.2 = 0
        · exact clifford_fwd_10 b h p q hp hq
        · exact clifford_fwd_11 b h p q hp hq
    · intro hcl
      refine ⟨?_, ?_⟩
      · intro i j
        exact clifford_bwd_aa b hcl i j
      · intro i j
        exact clifford_bwd_adj b hcl i j
