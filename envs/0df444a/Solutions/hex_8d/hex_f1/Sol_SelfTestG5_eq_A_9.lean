-- Prove2me | solution 1 for SelfTestG5.eq_A_9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:16:55.374101+00:00
-- url     : https://prove2.me/submissions/d3ed2aec-1924-488b-b1ea-54903a42955b

import Mathlib
import Definitions.hex_ad.hex_47.Def_SelfTestG5_Game
import Definitions.hex_dc.hex_b8.Def_SelfTestG5_Lalonde

open Matrix
open scoped Kronecker

namespace SelfTestG5Aux

lemma ne_zero_coef {n : Type} [Fintype n] (w : n → ℝ) (hw : w ≠ 0) :
    (Real.sqrt (w ⬝ᵥ w))⁻¹ ≠ 0 := by
  intro h
  have h1 : Real.sqrt (w ⬝ᵥ w) = 0 := inv_eq_zero.mp h
  have h2 : w ⬝ᵥ w ≤ 0 := Real.sqrt_eq_zero'.mp h1
  have h0 : 0 ≤ w ⬝ᵥ w := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  exact hw (dotProduct_self_eq_zero.mp (le_antisymm h2 h0))

lemma key {n : Type} [Fintype n] (M : Matrix n n ℝ) (w w' : n → ℝ) :
    SelfTestG5.normalize w ⬝ᵥ (M *ᵥ SelfTestG5.normalize w') ≠ 0 ↔ w ⬝ᵥ (M *ᵥ w') ≠ 0 := by
  by_cases hw : w = 0
  · simp [hw, SelfTestG5.normalize]
  by_cases hw' : w' = 0
  · simp [hw', SelfTestG5.normalize]
  have h := ne_zero_coef w hw
  have h' := ne_zero_coef w' hw'
  simp only [SelfTestG5.normalize, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, ne_eq, mul_eq_zero, h, h', false_or]

def aQ : Fin 4 → Fin 5 → Fin 5 → ℚ :=
  ![![![(1:ℚ), (-1:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)], ![(1:ℚ), (1:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)], ![(0:ℚ), (0:ℚ), (1:ℚ), (-1:ℚ), (0:ℚ)], ![(0:ℚ), (0:ℚ), (1:ℚ), (1:ℚ), (0:ℚ)], ![(0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (1:ℚ)]],
  ![![(0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (1:ℚ)], ![(1:ℚ), (0:ℚ), (-1:ℚ), (0:ℚ), (0:ℚ)], ![(1:ℚ), (0:ℚ), (1:ℚ), (0:ℚ), (0:ℚ)], ![(0:ℚ), (1:ℚ), (0:ℚ), (-1:ℚ), (0:ℚ)], ![(0:ℚ), (1:ℚ), (0:ℚ), (1:ℚ), (0:ℚ)]],
  ![![(0:ℚ), (1:ℚ), (-1:ℚ), (0:ℚ), (0:ℚ)], ![(0:ℚ), (1:ℚ), (1:ℚ), (0:ℚ), (0:ℚ)], ![(1:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (-1:ℚ)], ![(1:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (1:ℚ)], ![(0:ℚ), (0:ℚ), (0:ℚ), (1:ℚ), (0:ℚ)]],
  ![![(1:ℚ), (0:ℚ), (0:ℚ), (-1:ℚ), (0:ℚ)], ![(1:ℚ), (0:ℚ), (0:ℚ), (1:ℚ), (0:ℚ)], ![(0:ℚ), (0:ℚ), (1:ℚ), (0:ℚ), (-1:ℚ)], ![(0:ℚ), (0:ℚ), (1:ℚ), (0:ℚ), (1:ℚ)], ![(0:ℚ), (1:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)]]]

def bQ : Fin 3 → Fin 5 → Fin 5 → ℚ :=
  ![![![(1:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)], ![(0:ℚ), (1:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)], ![(0:ℚ), (0:ℚ), (1:ℚ), (0:ℚ), (0:ℚ)], ![(0:ℚ), (0:ℚ), (0:ℚ), (1:ℚ), (0:ℚ)], ![(0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (1:ℚ)]],
  ![![(-1/2:ℚ), (-1/2:ℚ), (-1/2:ℚ), (1/2:ℚ), (0:ℚ)], ![(1/2:ℚ), (1/2:ℚ), (-1/2:ℚ), (1/2:ℚ), (0:ℚ)], ![(-1/2:ℚ), (1/2:ℚ), (-1/2:ℚ), (-1/2:ℚ), (1:ℚ)], ![(-1/2:ℚ), (1/2:ℚ), (-1/2:ℚ), (-1/2:ℚ), (-1:ℚ)], ![(1/2:ℚ), (-1/2:ℚ), (-1/2:ℚ), (-1/2:ℚ), (0:ℚ)]],
  ![![(-1/2:ℚ), (1/2:ℚ), (-1/2:ℚ), (1/2:ℚ), (0:ℚ)], ![(1/2:ℚ), (1/2:ℚ), (1/2:ℚ), (1/2:ℚ), (0:ℚ)], ![(1/2:ℚ), (1/2:ℚ), (-1/2:ℚ), (-1/2:ℚ), (1:ℚ)], ![(1/2:ℚ), (1/2:ℚ), (-1/2:ℚ), (-1/2:ℚ), (-1:ℚ)], ![(-1/2:ℚ), (1/2:ℚ), (1/2:ℚ), (-1/2:ℚ), (0:ℚ)]]]

def a6Q : Fin 4 → Fin 6 → Fin 6 → ℚ :=
  ![![![(1:ℚ), (-1:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)], ![(1:ℚ), (1:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)], ![(0:ℚ), (0:ℚ), (1:ℚ), (-1:ℚ), (0:ℚ), (0:ℚ)], ![(0:ℚ), (0:ℚ), (1:ℚ), (1:ℚ), (0:ℚ), (0:ℚ)], ![(0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (1:ℚ), (0:ℚ)], ![(0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (1:ℚ)]],
  ![![(0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (1:ℚ), (0:ℚ)], ![(0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (1:ℚ)], ![(1:ℚ), (0:ℚ), (-1:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)], ![(1:ℚ), (0:ℚ), (1:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)], ![(0:ℚ), (1:ℚ), (0:ℚ), (-1:ℚ), (0:ℚ), (0:ℚ)], ![(0:ℚ), (1:ℚ), (0:ℚ), (1:ℚ), (0:ℚ), (0:ℚ)]],
  ![![(0:ℚ), (1:ℚ), (-1:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)], ![(0:ℚ), (1:ℚ), (1:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)], ![(1:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (-1:ℚ), (0:ℚ)], ![(1:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (1:ℚ), (0:ℚ)], ![(0:ℚ), (0:ℚ), (0:ℚ), (1:ℚ), (0:ℚ), (-1:ℚ)], ![(0:ℚ), (0:ℚ), (0:ℚ), (1:ℚ), (0:ℚ), (1:ℚ)]],
  ![![(1:ℚ), (0:ℚ), (0:ℚ), (-1:ℚ), (0:ℚ), (0:ℚ)], ![(1:ℚ), (0:ℚ), (0:ℚ), (1:ℚ), (0:ℚ), (0:ℚ)], ![(0:ℚ), (0:ℚ), (1:ℚ), (0:ℚ), (-1:ℚ), (0:ℚ)], ![(0:ℚ), (0:ℚ), (1:ℚ), (0:ℚ), (1:ℚ), (0:ℚ)], ![(0:ℚ), (1:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (-1:ℚ)], ![(0:ℚ), (1:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (1:ℚ)]]]

def b6Q : Fin 3 → Fin 6 → Fin 6 → ℚ :=
  ![![![(1:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)], ![(0:ℚ), (1:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)], ![(0:ℚ), (0:ℚ), (1:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)], ![(0:ℚ), (0:ℚ), (0:ℚ), (1:ℚ), (0:ℚ), (0:ℚ)], ![(0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (1:ℚ), (0:ℚ)], ![(0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (1:ℚ)]],
  ![![(-1/2:ℚ), (-1/2:ℚ), (-1/2:ℚ), (1/2:ℚ), (0:ℚ), (0:ℚ)], ![(1/2:ℚ), (1/2:ℚ), (-1/2:ℚ), (1/2:ℚ), (0:ℚ), (0:ℚ)], ![(-1/2:ℚ), (1/2:ℚ), (-1/2:ℚ), (-1/2:ℚ), (1:ℚ), (0:ℚ)], ![(-1/2:ℚ), (1/2:ℚ), (-1/2:ℚ), (-1/2:ℚ), (-1:ℚ), (0:ℚ)], ![(1/2:ℚ), (-1/2:ℚ), (-1/2:ℚ), (-1/2:ℚ), (0:ℚ), (1:ℚ)], ![(1/2:ℚ), (-1/2:ℚ), (-1/2:ℚ), (-1/2:ℚ), (0:ℚ), (-1:ℚ)]],
  ![![(-1/2:ℚ), (1/2:ℚ), (-1/2:ℚ), (1/2:ℚ), (0:ℚ), (0:ℚ)], ![(1/2:ℚ), (1/2:ℚ), (1/2:ℚ), (1/2:ℚ), (0:ℚ), (0:ℚ)], ![(1/2:ℚ), (1/2:ℚ), (-1/2:ℚ), (-1/2:ℚ), (1:ℚ), (0:ℚ)], ![(1/2:ℚ), (1/2:ℚ), (-1/2:ℚ), (-1/2:ℚ), (-1:ℚ), (0:ℚ)], ![(-1/2:ℚ), (1/2:ℚ), (1/2:ℚ), (-1/2:ℚ), (0:ℚ), (1:ℚ)], ![(-1/2:ℚ), (1/2:ℚ), (1/2:ℚ), (-1/2:ℚ), (0:ℚ), (-1:ℚ)]]]

def d5Q : Fin 5 → ℚ := ![2, 2, 2, 2, 1]
def d6Q : Fin 6 → ℚ := ![2, 2, 2, 2, 1, 1]

def rawQ (x : Fin 4) (y : Fin 3) (a b : Fin 5) : ℚ := ∑ i : Fin 5, aQ x a i * (d5Q i * bQ y b i)
def raw6Q (x : Fin 4) (y : Fin 3) (a b : Fin 6) : ℚ := ∑ i : Fin 6, a6Q x a i * (d6Q i * b6Q y b i)

open SelfTestG5

lemma hA (x : Fin 4) (a i : Fin 5) : aliceRaw x a i = ((aQ x a i : ℚ) : ℝ) := by
  fin_cases x <;> fin_cases a <;> fin_cases i <;> simp [aliceRaw, aQ, e5]
lemma hB (y : Fin 3) (b i : Fin 5) : bobRaw y b i = ((bQ y b i : ℚ) : ℝ) := by
  fin_cases y <;> fin_cases b <;> fin_cases i <;>
    simp [bobRaw, bQ, e5, emb5, c0v, c1v, hv, hpv, d0v, d1v, kv, kpv]
lemma hA6 (x : Fin 4) (a i : Fin 6) : aliceRaw6 x a i = ((a6Q x a i : ℚ) : ℝ) := by
  fin_cases x <;> fin_cases a <;> fin_cases i <;> simp [aliceRaw6, a6Q, e6]
lemma hB6 (y : Fin 3) (b i : Fin 6) : bobRaw6 y b i = ((b6Q y b i : ℚ) : ℝ) := by
  fin_cases y <;> fin_cases b <;> fin_cases i <;>
    simp [bobRaw6, b6Q, e6, emb6, c0v, c1v, hv, hpv, d0v, d1v, kv, kpv]
lemma hD (i : Fin 5) : (![2, 2, 2, 2, 1] : Fin 5 → ℝ) i = ((d5Q i : ℚ) : ℝ) := by
  fin_cases i <;> simp [d5Q]
lemma hD6 (i : Fin 6) : (![2, 2, 2, 2, 1, 1] : Fin 6 → ℝ) i = ((d6Q i : ℚ) : ℝ) := by
  fin_cases i <;> simp [d6Q]

lemma win_iff (x : Fin 4) (y : Fin 3) (a b : Fin 5) : win x y a b ↔ rawQ x y a b ≠ 0 := by
  rw [win, wip, u, v, key]
  have : aliceRaw x a ⬝ᵥ (Dmat *ᵥ bobRaw y b) = ((rawQ x y a b : ℚ) : ℝ) := by
    simp only [dotProduct, Dmat, mulVec_diagonal, rawQ, Rat.cast_sum, Rat.cast_mul, hA, hB, hD]
  rw [this, ne_eq, Rat.cast_eq_zero]

lemma win6_iff (x : Fin 4) (y : Fin 3) (a b : Fin 6) : win6 x y a b ↔ raw6Q x y a b ≠ 0 := by
  rw [win6, key]
  have : aliceRaw6 x a ⬝ᵥ (D6 *ᵥ bobRaw6 y b) = ((raw6Q x y a b : ℚ) : ℝ) := by
    simp only [dotProduct, D6, mulVec_diagonal, raw6Q, Rat.cast_sum, Rat.cast_mul, hA6, hB6, hD6]
  rw [this, ne_eq, Rat.cast_eq_zero]

lemma finite_check : ∀ (x : Fin 4) (y : Fin 3) (a b : Fin 5),
    rawQ x y a b ≠ 0 ↔ ∃ α ∈ FA x a, ∃ β ∈ FB y b, raw6Q x y α β ≠ 0 := by
  decide +kernel

end SelfTestG5Aux

open SelfTestG5 in
theorem solution (x : Fin 4) (y : Fin 3) (a b : Fin 5) :
    win x y a b ↔ ∃ α ∈ FA x a, ∃ β ∈ FB y b, win6 x y α β := by
  rw [SelfTestG5Aux.win_iff]
  simp only [SelfTestG5Aux.win6_iff]
  exact SelfTestG5Aux.finite_check x y a b
