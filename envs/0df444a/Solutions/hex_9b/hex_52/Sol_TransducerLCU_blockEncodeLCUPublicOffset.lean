-- Prove2me | solution 1 for TransducerLCU.blockEncodeLCUPublicOffset
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-12-13T09:31:18.613185+00:00
-- url     : https://prove2.me/submissions/dac33619-9505-4a1d-b3c1-19d9617a302c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_30.hex_ad.Def_TransducerLCU_CayleyTransducer
import Theorems.hex_8d.hex_78.Thm_TransducerLCU_publicOffsetCayleyTemplate
import Theorems.hex_e0.hex_18.Thm_TransducerLCU_blockEncodeFromCayleyTemplate

open Matrix TransducerLCU
open scoped Matrix.Norms.L2Operator

theorem solution :
    ∃ K : ℝ, 0 < K ∧
      ∀ (Sys Sig Ix : Type) [Fintype Sys] [DecidableEq Sys] [Fintype Sig] [DecidableEq Sig]
        [Fintype Ix] [DecidableEq Ix] (sig0 : Sig) (r : ℕ) (D : SharedCircuits (Sig × Sys) Ix r)
        (F : Matrix Sys Sys ℂ) (u : Ix → ℝ) (b a ε : ℝ),
        Fᴴ = F → ‖F‖ ≤ b → (∀ j, 0 ≤ u j) → 1 ≤ D.Cmax →
        0 < a → a ≤ b + ∑ j, u j → 0 < ε →
        ∃ circ : OracleCircuit Unit (fun _ => D.SelIdx × (Sig × Sys)) Sys,
          (circ.queryCount : ℝ) ≤ K * (D.Cmax * ell (1 / ε) +
            (b + (∑ j, u j) + ∑ j, u j * D.C j) / a * ell (1 / ε) ^ 2) ∧
          ∀ P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ,
            (∀ i, P i ∈ Matrix.unitaryGroup (Sig × Sys) ℂ) →
            (∀ j, IsHermitianBlockEncoding (D.U P j) sig0 (blockOf (D.U P j) sig0)) →
            let A := F + ∑ j, (u j : ℂ) • blockOf (D.U P j) sig0
            ‖A‖ ≤ a →
            ∃ A' : Matrix Sys Sys ℂ, circ.IsBlockEncodingAt (fun _ => D.selQ P) 1 0 A' ∧
              ‖A' - ((16 * a)⁻¹ : ℂ) • A‖ ≤ K * ε := by
  classical
  obtain ⟨C, hC, encode⟩ := blockEncodeFromCayleyTemplate
  refine ⟨8 * C, by positivity, ?_⟩
  intro Sys Sig Ix _ _ _ _ _ _ sig0 r D F u b a ε hF hb hu hD ha haR hε
  let R : ℝ := b + ∑ j, u j
  let W : ℝ := ∑ j, u j * D.C j
  let ρ : ℝ := a / (4 * R)
  let w : ℝ := 1 + W / (2 * R)
  let L : ℝ := ell (1 / ε)
  have hR : 0 < R := ha.trans_le haR
  have hW : 0 ≤ W := Finset.sum_nonneg fun j _ => mul_nonneg (hu j) (by positivity)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρmax : ρ ≤ 1 / 4 := by
    change a / (4 * R) ≤ 1 / 4
    apply (div_le_iff₀ (show 0 < 4 * R by positivity)).2
    linarith
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hcmax : (1 : ℝ) ≤ D.Cmax := by exact_mod_cast hD
  have hK : 1 ≤ 6 * (D.Cmax : ℝ) := by linarith
  have hL : 0 ≤ L := (show (0 : ℝ) ≤ 1 by norm_num).trans (le_max_left _ _)
  obtain ⟨n, m, e, ctrl, W₀, W₁, hW₀, hW₁, models⟩ :=
    publicOffsetCayleyTemplate Sys Sig Ix sig0 r D F u b hF hb hu hD hR
  obtain ⟨circ, hcount, correct⟩ :=
    encode Sys (D.SelIdx × (Sig × Sys)) n m e ctrl W₀ W₁ hW₀ hW₁
      (6 * D.Cmax) w ρ ε hK hw hρ hρmax hε
  have hwρ : (1 + w) / ρ = (8 * R + 2 * W) / a := by
    dsimp only [w, ρ]
    field_simp [hR.ne', ha.ne']
    <;> ring
  have hratio : (1 + w) / ρ ≤ 8 * ((R + W) / a) := by
    rw [hwρ, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) ha.le
  have hcost : 6 * (D.Cmax : ℝ) * L + (1 + w) / ρ * L ^ 2 ≤
      8 * ((D.Cmax : ℝ) * L + (R + W) / a * L ^ 2) := by
    have hs := mul_le_mul_of_nonneg_right hratio (sq_nonneg L)
    have ht : 0 ≤ (D.Cmax : ℝ) * L := mul_nonneg (by positivity) hL
    nlinarith
  refine ⟨circ, ?_, ?_⟩
  · have hquery := hcount.trans (mul_le_mul_of_nonneg_left hcost hC.le)
    change (circ.queryCount : ℝ) ≤ 8 * C * ((D.Cmax : ℝ) * L + (R + W) / a * L ^ 2)
    simpa only [mul_assoc, mul_left_comm C (8 : ℝ)] using hquery
  · intro P hP hblock
    dsimp only
    intro hA
    let A : Matrix Sys Sys ℂ := F + ∑ j, (u j : ℂ) • blockOf (D.U P j) sig0
    let Y : Matrix Sys Sys ℂ := ((4 * R)⁻¹ : ℂ) • A
    obtain ⟨hQ, hY, Γ, hS, hInv, hRes, hCat⟩ := models P hP hblock
    have hCoef : ((4 * R)⁻¹ : ℂ) = (((4 * R : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast <;> rfl
    have hnormY : ‖Y‖ ≤ ρ := by
      change ‖((4 * R)⁻¹ : ℂ) • A‖ ≤ a / (4 * R)
      rw [hCoef, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hA (by positivity)
    obtain ⟨A', henc, herr⟩ := correct (D.selQ P) Y Γ hQ hY hnormY hS hInv hRes hCat
    have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    have hAc : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hScale : ((16 * ρ)⁻¹ : ℂ) * ((4 * R)⁻¹ : ℂ) = ((16 * a)⁻¹ : ℂ) := by
      dsimp only [ρ]
      push_cast
      field_simp [hRc, hAc]
      <;> ring
    change ‖A' - ((16 * ρ)⁻¹ : ℂ) • (((4 * R)⁻¹ : ℂ) • A)‖ ≤ C * ε at herr
    rw [smul_smul, hScale] at herr
    exact ⟨A', henc, herr.trans (mul_le_mul_of_nonneg_right (by linarith) hε.le)⟩
