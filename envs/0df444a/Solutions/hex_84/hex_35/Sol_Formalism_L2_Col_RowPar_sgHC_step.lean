-- Prove2me | solution 1 for Formalism.L2.Col.RowPar.sgHC_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T07:01:39.441154+00:00
-- url     : https://prove2.me/submissions/ad0e95e6-3493-4544-b9d1-ae1ebe8d15a6

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Theorems.hex_5c.hex_de.Thm_Formalism_L2_Col_RowPar_vb_hi
import Theorems.hex_d1.hex_47.Thm_Formalism_L2_Col_RowPar_gap_be
import Theorems.hex_26.hex_fc.Thm_Formalism_L2_Col_RowPar_gap_eb
import Theorems.hex_75.hex_7b.Thm_Formalism_L2_Col_RowPar_vb_step
import Theorems.hex_46.hex_3a.Thm_Formalism_L2_Col_RowPar_sgHC_lo
import Theorems.hex_49.hex_0d.Thm_Formalism_L2_Col_RowPar_sgHC_b
import Theorems.hex_86.hex_1e.Thm_Formalism_L2_Col_RowPar_sgHC_e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
open Formalism.L2.Col.RowPar
variable {R : Ranks} (P : HCParam R)
namespace Formalism.L2.Col.RowPar
theorem _root_.solution {n : ℕ} (hn : n + 1 < R.N R.m - 1) : (of P).sgHC (n + 1) + 1 ≤ (of P).sgHC n := by
  have hk3 := R.m_add_three_le_k
  have hm2 := R.two_le_m
  have ht5 := R.rank_add_five_le
  have hN : R.N R.m = R.k + R.m * (R.t + 1) := rfl
  rw [hN] at hn
  rcases lt_or_ge n (R.k - 1) with hlo | hhi
  · have hv := vb_step P (n := n) (by omega)
    have e0 : (of P).sgHC n = sh R + (of P).vb n := sgHC_lo (of P) hlo
    have e1 : (of P).sgHC (n + 1) = sh R + (of P).vb (n + 1) := by
      rcases lt_or_ge (n + 1) (R.k - 1) with h' | h'
      · exact sgHC_lo (of P) h'
      · have hn1 : n + 1 = R.k - 1 + 0 * (R.t + 1) := by omega
        rw [hn1, sgHC_b (of P) 0, ← hn1, vb_hi P (n := n + 1) (by omega),
          show n + 1 - (R.k - 1) = 0 by omega]
        ring
    rw [e0, e1]
    linarith
  · obtain ⟨B, ρ, hρ, hnB⟩ : ∃ B ρ : ℕ, ρ < R.t + 1 ∧ n = R.k - 1 + B * (R.t + 1) + ρ :=
      ⟨(n - (R.k - 1)) / (R.t + 1), (n - (R.k - 1)) % (R.t + 1), Nat.mod_lt _ (Nat.succ_pos _), by
        have hdm := Nat.div_add_mod (n - (R.k - 1)) (R.t + 1)
        rw [Nat.mul_comm] at hdm
        omega⟩
    subst hnB
    rcases Nat.eq_zero_or_pos ρ with h0 | hpos
    · subst h0
      have hBm : B < R.m := by
        by_contra hc
        push_neg at hc
        have hmul : R.m * (R.t + 1) ≤ B * (R.t + 1) := Nat.mul_le_mul_right _ hc
        omega
      have e0 : (of P).sgHC (R.k - 1 + B * (R.t + 1) + 0) = sh R - (of P).bAt B := by
        rw [Nat.add_zero]; exact sgHC_b (of P) B
      have e1 : (of P).sgHC (R.k - 1 + B * (R.t + 1) + 0 + 1) =
          sh R - (of P).eAt B + ((R.t : ℚ) - 1) / 2 - (((1 : ℕ) : ℚ) - 1) := by
        rw [Nat.add_zero]; exact sgHC_e (of P) B 1 le_rfl (by omega)
      rw [e0, e1]
      have hg := gap_be P hBm
      push_cast
      linarith
    · rcases lt_or_ge ρ R.t with hlt | hge
      · have e0 := sgHC_e (of P) B ρ hpos hlt.le
        have e1 := sgHC_e (of P) B (ρ + 1) (by omega) hlt
        rw [show R.k - 1 + B * (R.t + 1) + ρ + 1 = R.k - 1 + B * (R.t + 1) + (ρ + 1) by omega, e1, e0]
        push_cast
        linarith
      · have hρt : ρ = R.t := by omega
        subst hρt
        have emul : (B + 1) * (R.t + 1) = B * (R.t + 1) + R.t + 1 := by ring
        have hB1 : B + 1 < R.m := by
          by_contra hc
          push_neg at hc
          have hmul : R.m * (R.t + 1) ≤ (B + 1) * (R.t + 1) := Nat.mul_le_mul_right _ hc
          omega
        have e0 := sgHC_e (of P) B R.t (by omega) le_rfl
        have e1 : (of P).sgHC (R.k - 1 + B * (R.t + 1) + R.t + 1) = sh R - (of P).bAt (B + 1) := by
          rw [show R.k - 1 + B * (R.t + 1) + R.t + 1 = R.k - 1 + (B + 1) * (R.t + 1) by omega]
          exact sgHC_b (of P) (B + 1)
        rw [e1, e0]
        have hg := gap_eb P hB1
        linarith
end Formalism.L2.Col.RowPar
