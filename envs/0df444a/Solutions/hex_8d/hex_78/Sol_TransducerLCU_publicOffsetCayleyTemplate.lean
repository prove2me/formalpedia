-- Prove2me | solution 1 for TransducerLCU.publicOffsetCayleyTemplate
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-12-13T13:00:28.697225+00:00
-- url     : https://prove2.me/submissions/a6c1dbc4-5aef-41d0-b871-1da0a7eb321d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_30.hex_ad.Def_TransducerLCU_CayleyTransducer
import Theorems.hex_ca.hex_e4.Thm_TransducerLCU_theorem_4_1
import Theorems.hex_97.hex_db.Thm_TransducerLCU_augmentSharedLCUForCayley
import Theorems.hex_eb.hex_86.Thm_TransducerLCU_padTransducerSelectSandwich

open Matrix TransducerLCU
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 600000 in
theorem solution
    (Sys Sig Ix : Type) [Fintype Sys] [DecidableEq Sys] [Fintype Sig] [DecidableEq Sig]
    [Fintype Ix] [DecidableEq Ix] (sig0 : Sig) (r : ℕ) (D : SharedCircuits (Sig × Sys) Ix r)
    (F : Matrix Sys Sys ℂ) (u : Ix → ℝ) (b : ℝ)
    (hF : Fᴴ = F) (hb : ‖F‖ ≤ b) (hu : ∀ j, 0 ≤ u j) (hD : 1 ≤ D.Cmax)
    (hR : 0 < b + ∑ j, u j) :
    let R : ℝ := b + ∑ j, u j
    let W : ℝ := ∑ j, u j * D.C j
    let O := D.SelIdx × (Sig × Sys)
    ∃ (n m : ℕ) (e : Sys ⊕ Fin n ≃ O × Fin m) (ctrl : Fin m → Bool)
      (W₀ W₁ : Matrix (Sys ⊕ Fin n) (Sys ⊕ Fin n) ℂ),
      W₀ ∈ Matrix.unitaryGroup _ ℂ ∧ W₁ ∈ Matrix.unitaryGroup _ ℂ ∧
      ∀ P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ,
        (∀ i, P i ∈ Matrix.unitaryGroup (Sig × Sys) ℂ) →
        (∀ j, IsHermitianBlockEncoding (D.U P j) sig0 (blockOf (D.U P j) sig0)) →
        let Y := ((4 * R)⁻¹ : ℂ) • (F + ∑ j, (u j : ℂ) • blockOf (D.U P j) sig0)
        let S := W₁ * callOp e false ctrl (D.selQ P) * W₀
        D.selQ P ∈ Matrix.unitaryGroup O ℂ ∧ Yᴴ = Y ∧
        ∃ Γ, IsTransducer S (cayley Y) Γ ∧ IsUnit (1 - tBlock S) ∧
          resolventNorm S ≤ 6 * D.Cmax ∧ wComplexity Γ ≤ 1 + W / (2 * R) := by
  dsimp only
  let R : ℝ := b + ∑ j, u j
  let W : ℝ := ∑ j, u j * D.C j
  let i0 : Ix ⊕ Fin 2 := Sum.inr 0
  let s0 : Bool × Sig := (false, sig0)
  obtain ⟨D', q, Up, slots, hCmax, hq, hq1, hmean, hUp, hUp0, hO, instances⟩ :=
    augmentSharedLCUForCayley Sys Sig Ix sig0 r D F u b hF hb hu hD hR
  have hD' : 1 ≤ D'.Cmax := by rwa [hCmax]
  obtain ⟨⟨G₀, G₁, hG₀, hG₁, hSandwich⟩, realizes⟩ :=
    theorem_4_1 i0 s0 D' hD' q hq hq1 Up hUp hUp0
  letI : DecidableEq (CayRest (Sys := Sys) i0 s0) :=
    inferInstanceAs (DecidableEq {x : (Ix ⊕ Fin 2) × ((Bool × Sig) × Sys) //
      ¬ (x.1 = i0 ∧ x.2.1 = s0)})
  let layout := cayleyEquiv D' i0 s0
  obtain ⟨n, m, e, ctrl, W₀, W₁, hW₀, hW₁, padded⟩ :=
    padTransducerSelectSandwich _ _ _ _ _ _ layout slots hO G₀ G₁ hG₀ hG₁
  refine ⟨n, m, e, ctrl, W₀, W₁, hW₀, hW₁, ?_⟩
  intro P hP hPblock
  let Y : Matrix Sys Sys ℂ :=
    ((4 * R)⁻¹ : ℂ) • (F + ∑ j, (u j : ℂ) • blockOf (D.U P j) sig0)
  obtain ⟨hQ, hY, P', H', hP', hH', hselect, hsum⟩ := instances P hP hPblock
  refine ⟨hQ, hY, ?_⟩
  obtain ⟨Γ, hS, _, hWeight, hInv, hRes⟩ := realizes P' H' hP' hH'
  have hS_Y : IsTransducer (cayleySplit D' i0 s0 Up P') (cayley Y) Γ := by
    simpa only [hsum] using hS
  have hImpl :
      Matrix.reindex layout layout
        (G₁ * Matrix.fromBlocks 1 0 0
          (callOp slots false (fun _ => true) (D.selQ P)) * G₀) =
        cayleySplit D' i0 s0 Up P' := by
    change _ = Matrix.reindex layout layout (cayleyS D' i0 s0 Up P')
    rw [hSandwich P', hselect]
  have hPad := padded (D.selQ P) (cayley Y) Γ
  dsimp only at hPad
  rw [hImpl] at hPad
  obtain ⟨Γ', hS', hInv', hRes', hWeight'⟩ := hPad hS_Y hInv
  have hResD : resolventNorm (cayleySplit D' i0 s0 Up P') ≤ 6 * (D.Cmax : ℝ) := by
    simpa only [hCmax] using hRes
  have hDreal : (1 : ℝ) ≤ D.Cmax := by exact_mod_cast hD
  have hHalf : (1 / 2 : ℝ) ≤ 6 * (D.Cmax : ℝ) := by linarith
  have hmean' : (∑ j, q j * D'.C j) = W / (4 * R) := hmean
  have hEq : 1 + 2 * (W / (4 * R)) = 1 + W / (2 * R) := by
    have hRne : R ≠ 0 := ne_of_gt hR
    field_simp [hRne]
    <;> ring
  have hwΓ : wComplexity Γ ≤ 1 + W / (2 * R) := by
    rw [hmean', hEq] at hWeight
    exact hWeight
  exact ⟨Γ', hS', hInv', hRes'.trans (max_le hResD hHalf), hWeight'.trans hwΓ⟩
