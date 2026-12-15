-- Prove2me | solution 1 for QCloneFan.eq_359
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:18:52.383906+00:00
-- url     : https://prove2.me/submissions/6e6fe81e-5565-4d01-94d5-8f6f668e0d3f

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

open Matrix QCloneFan
open scoped Kronecker

theorem solution :
    let rot : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun θ =>
      !![(Real.cos θ : ℂ), -(Real.sin θ : ℂ); (Real.sin θ : ℂ), (Real.cos θ : ℂ)]
    let ϑ₁ : ℝ := Real.arcsin (Real.sqrt (1 / 2 - 1 / (2 * Real.sqrt 3)))
    let ϑ₂ : ℝ := -Real.arcsin (Real.sqrt (1 / 2 - Real.sqrt 3 / 4))
    let ϑ₃ : ℝ := ϑ₁
    let cnot₃₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.of fun p q => if p.2 = q.2 ∧ p.1 = q.1 + q.2 then 1 else 0
    let Id1 : Matrix (Fin 2) (Fin 2) ℂ := 1
    ((rot ϑ₃ ⊗ₖ Id1) * cnot₃₂ * (Id1 ⊗ₖ rot ϑ₂) * gcnot 2 * (rot ϑ₁ ⊗ₖ Id1)) *ᵥ ket (0, 0) =
      fun p => if p = (0, 0) then (1 / Real.sqrt 2 : ℂ) else if p = (1, 1) then 0 else 1 / 2 := by
  intro rot ϑ₁ ϑ₂ ϑ₃ cnot₃₂ Id1
  generalize ha : Real.cos ϑ₁ = a
  generalize hb : Real.sin ϑ₁ = b
  generalize hc : Real.cos ϑ₂ = c
  generalize hd : Real.sin ϑ₂ = d
  have key : ((rot ϑ₃ ⊗ₖ Id1) * cnot₃₂ * (Id1 ⊗ₖ rot ϑ₂) * gcnot 2 * (rot ϑ₁ ⊗ₖ Id1)) *ᵥ ket (0, 0)
      = fun p => if p = (0, 0) then ((a^2*c + b^2*d : ℝ) : ℂ) else if p = (1, 1) then
          ((b^2*c + a^2*d : ℝ) : ℂ) else ((a*b*(c-d) : ℝ) : ℂ) := by
    funext p
    obtain ⟨x, y⟩ := p
    simp only [ϑ₃, rot, Id1, cnot₃₂, ← Matrix.mulVec_mulVec]
    fin_cases x <;> fin_cases y <;>
      simp [Matrix.mulVec, dotProduct, ket, gcnot, Fintype.sum_prod_type, Fin.sum_univ_two,
        ha, hb, hc, hd] <;> ring
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < Real.sqrt 3 := by positivity
  have h2p : 0 < Real.sqrt 2 := by positivity
  have h3lt : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3gt : 1 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hx0 : 0 ≤ 1 / 2 - 1 / (2 * Real.sqrt 3) := by
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hy0 : 0 ≤ 1 / 2 - Real.sqrt 3 / 4 := by linarith
  have hx1 : Real.sqrt (1 / 2 - 1 / (2 * Real.sqrt 3)) ≤ 1 := by
    rw [Real.sqrt_le_one]
    have : 0 < 1 / (2 * Real.sqrt 3) := by positivity
    linarith
  have hy1 : Real.sqrt (1 / 2 - Real.sqrt 3 / 4) ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith
  have hb' : b = Real.sqrt (1 / 2 - 1 / (2 * Real.sqrt 3)) := by
    rw [← hb, Real.sin_arcsin (by linarith [Real.sqrt_nonneg (1 / 2 - 1 / (2 * Real.sqrt 3))]) hx1]
  have ha' : a = Real.sqrt (1 - (1 / 2 - 1 / (2 * Real.sqrt 3))) := by
    rw [← ha, Real.cos_arcsin, Real.sq_sqrt hx0]
  have hd' : d = -Real.sqrt (1 / 2 - Real.sqrt 3 / 4) := by
    rw [← hd, Real.sin_neg, Real.sin_arcsin (by linarith [Real.sqrt_nonneg (1 / 2 - Real.sqrt 3 / 4)]) hy1]
  have hc' : c = Real.sqrt (1 - (1 / 2 - Real.sqrt 3 / 4)) := by
    rw [← hc, Real.cos_neg, Real.cos_arcsin, Real.sq_sqrt hy0]
  have ha0 : 0 ≤ a := ha' ▸ Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := hb' ▸ Real.sqrt_nonneg _
  have ha2 : a ^ 2 = 1 / 2 + 1 / (2 * Real.sqrt 3) := by
    have : 0 < 1 / (2 * Real.sqrt 3) := by positivity
    rw [ha', Real.sq_sqrt (by linarith)]; ring
  have hb2 : b ^ 2 = 1 / 2 - 1 / (2 * Real.sqrt 3) := by
    rw [hb', Real.sq_sqrt hx0]
  have hcc : c = (Real.sqrt 3 + 1) / (2 * Real.sqrt 2) := by
    rw [hc']
    rw [Real.sqrt_eq_iff_mul_self_eq (by linarith) (by positivity)]
    field_simp
    nlinarith
  have hdd : d = -((Real.sqrt 3 - 1) / (2 * Real.sqrt 2)) := by
    rw [hd']
    congr 1
    rw [Real.sqrt_eq_iff_mul_self_eq hy0 (by apply div_nonneg <;> nlinarith)]
    field_simp
    nlinarith
  have hab : a * b = Real.sqrt 2 / (2 * Real.sqrt 3) := by
    have hsq : (a * b) ^ 2 = (Real.sqrt 2 / (2 * Real.sqrt 3)) ^ 2 := by
      rw [mul_pow, ha2, hb2]
      field_simp
      nlinarith
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  rw [key]
  funext p
  have e00 : a ^ 2 * c + b ^ 2 * d = 1 / Real.sqrt 2 := by
    rw [ha2, hb2, hcc, hdd]
    field_simp
    ring
  have e11 : b ^ 2 * c + a ^ 2 * d = 0 := by
    rw [ha2, hb2, hcc, hdd]
    field_simp
    ring
  have e01 : a * b * (c - d) = 1 / 2 := by
    rw [hab, hcc, hdd]
    field_simp
    ring
  split_ifs <;> simp [e00, e11, e01]
