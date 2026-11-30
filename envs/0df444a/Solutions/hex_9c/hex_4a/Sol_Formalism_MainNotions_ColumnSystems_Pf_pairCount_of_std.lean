-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.pairCount_of_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:47:43.306477+00:00
-- url     : https://prove2.me/submissions/aa12f945-60ca-4ee1-ba0b-b47a1b1a9fdf

import Definitions.hex_4c.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdStandardLarge
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_c7.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairCount
import Theorems.hex_23.hex_7b.Thm_Formalism_MainNotions_ColumnSystems_Pf_pc_count
import Theorems.hex_a4.hex_92.Thm_Formalism_MainNotions_ColumnSystems_Pf_pc_coarseC_mul
import Theorems.hex_98.hex_a7.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_p1
import Theorems.hex_6e.hex_03.Thm_Formalism_MainNotions_ColumnSystems_Pf_base_exponent_le_a
import Theorems.hex_4e.hex_d2.Thm_Formalism_MainNotions_ColumnSystems_Pf_coarseA_mul
import Theorems.hex_c3.hex_5e.Thm_Formalism_MainNotions_ColumnSystems_Pf_dist_pos_lt
import Theorems.hex_3c.hex_a6.Thm_Formalism_MainNotions_ColumnSystems_Pf_pos_mem
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {C0 Cde CE1 CE2 H : ℝ} {X : Loc} (h : Std C0 Cde CE1 CE2 H X) (j : Fin (numSeg X.TT))
    (rz ry : Fin (segS X.TT j) → Fin (X.m + 1) → ℕ) (A : ℕ) (hA : (A : ℝ) ≤ ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ)) :
    ((pairSet X.m A (clA C0 CE1 CE2 X j rz ry) (clC C0 CE1 CE2 X j rz ry)).ncard : ℝ) ≤
      (8 * (X.a : ℝ)) ^ (4 * (X.N1 + 1) ^ 2) := by
  have hp1 : (1 : ℝ) ≤ X.p := h.p1
  have hp0 : (0 : ℝ) < X.p := by linarith
  have hN1 : (1 : ℝ) ≤ X.N1 := by exact_mod_cast h.N1pos
  have hk5 : 5 ≤ X.k := by have := h.N1k; linarith
  have hY := h.Y1
  have hY2 : 1 ≤ X.Y ^ 2 := one_le_pow₀ hY
  have hpk : X.k ^ 2 ≤ X.p := le_trans (by nlinarith [sq_nonneg X.k]) h.pk
  have hb := h.bpos
  have hpb : (X.p : ℝ) * X.b' < X.a := (lt_div_iff₀ hb).mp h.pab
  have hba : X.b' ≤ X.a := by nlinarith
  have hapos : (0 : ℝ) < X.a := by linarith
  have ha1 : (1 : ℝ) ≤ X.a := by
    have : 0 < X.a := by exact_mod_cast hapos
    exact_mod_cast this
  have hbe1 : be X C0 ≤ 1 := by
    have h1 := h.beLe
    have h2 := h.de6
    have h3 : 0 ≤ 18 * (X.N1 : ℝ) * X.La C0 / X.k := by
      have := h.La1
      positivity
    linarith
  have hPp : ∀ i : Fin (segS X.TT j), (X.p : ℝ) ≤
      (X.p : ℝ) ^ ((X.seg C0 CE1 CE2 j).G - (X.seg C0 CE1 CE2 j).d i) := fun i => by
    have hd := dist_pos_lt X.TT j i
    exact le_self_pow₀ hp1 (by show segG X.TT j - (segDists X.TT j).get i ≠ 0; omega)
  set M : ℕ := ⌊2 * (X.a : ℝ) / X.p⌋₊ with hM
  have hAi : ∀ i, clA C0 CE1 CE2 X j rz ry i ≤ M := fun i => by
    apply Nat.le_floor
    rw [le_div_iff₀ hp0]
    have h1 := coarseA_mul X.p (X.seg C0 CE1 CE2 j) (digitBlock rz ry) i
    have h2 : ((X.seg C0 CE1 CE2 j).bTop i : ℝ) ≤ X.b' * (1 + be X C0) := (h.winB _ (pos_mem X.TT j i).1).2
    have h3 : (0 : ℝ) ≤ (coarseA X.p (X.seg C0 CE1 CE2 j) (digitBlock rz ry) i : ℝ) := Nat.cast_nonneg _
    have h4 := mul_le_mul_of_nonneg_left (hPp i) h3
    have h5 : X.b' * (1 + be X C0) ≤ 2 * X.b' := by nlinarith
    show (coarseA X.p (X.seg C0 CE1 CE2 j) (digitBlock rz ry) i : ℝ) * X.p ≤ 2 * X.a
    linarith
  have hCi : ∀ i, clC C0 CE1 CE2 X j rz ry i ≤ M := fun i => by
    apply Nat.le_floor
    rw [le_div_iff₀ hp0]
    have h1 := pc_coarseC_mul X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (digitBlock rz ry) i
    have h2 : ((segATop X.TT X.aT j i : ℕ) : ℝ) ≤ X.a * (1 + 2 / (X.k * X.Y)) := (h.winA _ (pos_mem X.TT j i).1).2
    have h3 : (0 : ℝ) ≤ (coarseC X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (digitBlock rz ry) i : ℝ) :=
      Nat.cast_nonneg _
    have h4 := mul_le_mul_of_nonneg_left (hPp i) h3
    have h6 : 2 / (X.k * X.Y) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    have h5 : (X.a : ℝ) * (1 + 2 / (X.k * X.Y)) ≤ 2 * X.a := by nlinarith
    show (coarseC X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (digitBlock rz ry) i : ℝ) * X.p ≤ 2 * X.a
    linarith
  have hcount := pc_count (r := X.m) (A := A) hAi hCi
  have hs : segS X.TT j ≤ X.N1 := (h.segB j).2
  have hsr : ((segS X.TT j : ℕ) : ℝ) ≤ X.N1 := by exact_mod_cast hs
  have hMr : (M : ℝ) ≤ 2 * (X.a : ℝ) / X.p := Nat.floor_le (by positivity)
  have hAa : (A : ℝ) ≤ X.a := by
    have h1 := base_exponent_le_a X.p (by have := h.p5; omega) (X.seg C0 CE1 CE2 j) h.E0nn
    have h2 : ((X.seg C0 CE1 CE2 j).a : ℝ) / (X.p : ℝ) ^ (X.seg C0 CE1 CE2 j).G ≤ X.a :=
      div_le_self hapos.le (one_le_pow₀ hp1)
    linarith
  have hsM : (2 * ((segS X.TT j : ℕ) : ℝ) + 1) * (M : ℝ) ≤ X.a := by
    have h1 : 2 * ((segS X.TT j : ℕ) : ℝ) + 1 ≤ X.k := by have := h.N1k; linarith
    have h2 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
    have h3 : (2 * ((segS X.TT j : ℕ) : ℝ) + 1) * (M : ℝ) ≤ X.k * (2 * (X.a : ℝ) / X.p) :=
      mul_le_mul h1 hMr h2 (by linarith)
    have h4 : X.k * (2 * (X.a : ℝ) / X.p) ≤ X.a := by
      rw [mul_div_assoc', div_le_iff₀ hp0]
      have hp2k : 2 * X.k ≤ X.p := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hp2k hapos.le]
    linarith
  have hc : ((2 * (A + (2 * segS X.TT j + 1) * M) + 1 : ℕ) : ℝ) ≤ 8 * (X.a : ℝ) := by
    push_cast
    linarith
  have he : (2 * segS X.TT j + 3) * (2 * segS X.TT j + 1) ≤ 4 * (X.N1 + 1) ^ 2 := by nlinarith
  calc ((pairSet X.m A (clA C0 CE1 CE2 X j rz ry) (clC C0 CE1 CE2 X j rz ry)).ncard : ℝ)
      ≤ (((2 * (A + (2 * segS X.TT j + 1) * M) + 1) ^ ((2 * segS X.TT j + 3) * (2 * segS X.TT j + 1)) : ℕ) : ℝ) := by
        exact_mod_cast hcount
    _ = ((2 * (A + (2 * segS X.TT j + 1) * M) + 1 : ℕ) : ℝ) ^ ((2 * segS X.TT j + 3) * (2 * segS X.TT j + 1)) := by
        push_cast; ring
    _ ≤ (8 * (X.a : ℝ)) ^ ((2 * segS X.TT j + 3) * (2 * segS X.TT j + 1)) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hc _
    _ ≤ (8 * (X.a : ℝ)) ^ (4 * (X.N1 + 1) ^ 2) := pow_le_pow_right₀ (by linarith) he
end Formalism.MainNotions.ColumnSystems.Pf
