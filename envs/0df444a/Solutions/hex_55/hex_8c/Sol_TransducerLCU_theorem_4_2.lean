-- Prove2me | solution 1 for TransducerLCU.theorem_4_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-12-12T17:06:26.587646+00:00
-- url     : https://prove2.me/submissions/a52893e5-1119-4947-ab26-94df8035f425
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_fa.hex_6d.Def_TransducerLCU_BlockEncoding
import Definitions.hex_73.hex_c9.Def_TransducerLCU_OracleCircuit
import Definitions.hex_a8.hex_a4.Def_TransducerLCU_SharedAccess
import Theorems.hex_56.hex_1d.Thm_TransducerLCU_blockEncodeLCUOfWeightedCostLe
import Theorems.hex_60.hex_9f.Thm_TransducerLCU_blockEncodeLCUWithUnitOverhead

open Matrix
open scoped Matrix.Norms.L2Operator
open TransducerLCU

theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Sys Sig Ix : Type) [Fintype Sys] [DecidableEq Sys] [Fintype Sig] [DecidableEq Sig]
        [Fintype Ix] [DecidableEq Ix] (sig0 : Sig) (r : ℕ) (D : SharedCircuits (Sig × Sys) Ix r)
        (c α : Ix → ℝ) (a ε : ℝ),
        (∀ j, 0 < c j) → (∀ j, 0 < α j) → 0 < a → a ≤ ∑ j, c j * α j → 0 < ε →
        ∃ circ : OracleCircuit Unit (fun _ => D.SelIdx × (Sig × Sys)) Sys,
          (circ.queryCount : ℝ) ≤
            C * (D.Cmax * ell (1 / ε) +
              (∑ j, c j * α j) / a * ((∑ j, c j * α j * D.C j) / ∑ j, c j * α j) *
                ell (1 / ε) ^ 2) ∧
          ∀ (P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ) (Am : Ix → Matrix Sys Sys ℂ),
            (∀ i, P i ∈ Matrix.unitaryGroup (Sig × Sys) ℂ) →
            (∀ j, IsHermitianBlockEncoding (D.U P j) sig0 (((α j)⁻¹ : ℂ) • Am j)) →
            ‖∑ j, (c j : ℂ) • Am j‖ ≤ a →
            ∃ A' : Matrix Sys Sys ℂ, circ.IsBlockEncodingAt (fun _ => D.selQ P) 1 0 A' ∧
              ‖A' - ((16 * a)⁻¹ : ℂ) • ∑ j, (c j : ℂ) • Am j‖ ≤ C * ε := by
  obtain ⟨K, hK, construct⟩ := blockEncodeLCUWithUnitOverhead
  refine ⟨2 * (K + 1), by linarith, ?_⟩
  intro Sys Sig Ix _ _ _ _ _ _ sig0 r D c α a ε hc hα ha haLambda hε
  let lambdaTotal : ℝ := ∑ j, c j * α j
  let W : ℝ := ∑ j, c j * α j * D.C j
  let L : ℝ := ell (1 / ε)
  have hLambda : 0 < lambdaTotal := lt_of_lt_of_le ha haLambda
  have hW : 0 ≤ W := by
    dsimp only [W]
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hc j).le (hα j).le) (by positivity)
  have hL : 1 ≤ L := by
    change 1 ≤ max 1 (Real.log (1 / ε))
    exact le_max_left _ _
  have hCm : (0 : ℝ) ≤ D.Cmax := by positivity
  have hmaxTerm : 0 ≤ D.Cmax * L := mul_nonneg hCm (by linarith)
  have hweightTerm : 0 ≤ W / a * L ^ 2 :=
    mul_nonneg (div_nonneg hW ha.le) (sq_nonneg L)
  have hbudget : 0 ≤ D.Cmax * L + W / a * L ^ 2 :=
    add_nonneg hmaxTerm hweightTerm
  have hcancel : lambdaTotal / a * (W / lambdaTotal) = W / a := by
    field_simp [hLambda.ne', ha.ne']
  have hrewrite :
      D.Cmax * L + lambdaTotal / a * (W / lambdaTotal) * L ^ 2 =
        D.Cmax * L + W / a * L ^ 2 := by rw [hcancel]
  by_cases hsmall : W ≤ a
  · obtain ⟨circ, hq, hexact⟩ :=
      blockEncodeLCUOfWeightedCostLe Sys Sig Ix sig0 r D c α a hc hα ha haLambda hsmall
    refine ⟨circ, ?_, ?_⟩
    · change (circ.queryCount : ℝ) ≤
        2 * (K + 1) * (D.Cmax * L + lambdaTotal / a * (W / lambdaTotal) * L ^ 2)
      rw [hrewrite]
      calc
        (circ.queryCount : ℝ) ≤ D.Cmax := hq
        _ ≤ D.Cmax * L := by simpa using mul_le_mul_of_nonneg_left hL hCm
        _ ≤ D.Cmax * L + W / a * L ^ 2 := le_add_of_nonneg_right hweightTerm
        _ ≤ 2 * (K + 1) * (D.Cmax * L + W / a * L ^ 2) := by
          simpa using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * (K + 1) by
            linarith) hbudget
    · intro P Am hP hAm hA
      refine ⟨_, hexact P Am hP hAm hA, ?_⟩
      rw [sub_self, norm_zero]
      exact mul_nonneg (by linarith) hε.le
  · have haW : a < W := lt_of_not_ge hsmall
    have hWpos : 0 < W := ha.trans haW
    obtain ⟨circ, hq, happr⟩ :=
      construct Sys Sig Ix sig0 r D c α a ε hc hα ha haLambda hε hWpos
    have hratio : 1 ≤ W / a := (le_div_iff₀ ha).2 (by simpa using haW.le)
    have hweighted :
        (1 + W / a) * L ^ 2 ≤ 2 * (W / a * L ^ 2) := by
      calc
        _ ≤ (2 * (W / a)) * L ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg L)
        _ = _ := by ring
    have hlarge :
        D.Cmax * L + (1 + W / a) * L ^ 2 ≤
          2 * (D.Cmax * L + W / a * L ^ 2) := by linarith
    refine ⟨circ, ?_, ?_⟩
    · change (circ.queryCount : ℝ) ≤
        2 * (K + 1) * (D.Cmax * L + lambdaTotal / a * (W / lambdaTotal) * L ^ 2)
      rw [hrewrite]
      calc
        (circ.queryCount : ℝ) ≤ K * (D.Cmax * L + (1 + W / a) * L ^ 2) := hq
        _ ≤ K * (2 * (D.Cmax * L + W / a * L ^ 2)) :=
          mul_le_mul_of_nonneg_left hlarge hK.le
        _ = (2 * K) * (D.Cmax * L + W / a * L ^ 2) := by ring
        _ ≤ 2 * (K + 1) * (D.Cmax * L + W / a * L ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hbudget
    · intro P Am hP hAm hA
      obtain ⟨A', hblock, herr⟩ := happr P Am hP hAm hA
      exact ⟨A', hblock, herr.trans (mul_le_mul_of_nonneg_right (by linarith) hε.le)⟩
