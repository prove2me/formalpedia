-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.oPlusAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:38:46.20566+00:00
-- url     : https://prove2.me/submissions/b63d4cca-05ba-401f-abcf-b0ad21e2c883

import Definitions.hex_b3.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SymbolFormOfOrthogonality
import Definitions.hex_15.hex_3e.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_OPlusAtOf
import Theorems.hex_13.hex_9a.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_oplus
import Theorems.hex_18.hex_8d.Thm_Formalism_MainNotions_ColumnSystems_Pf_next_mem
import Theorems.hex_26.hex_9e.Thm_Formalism_MainNotions_ColumnSystems_Pf_segHyp_of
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
theorem _root_.solution {C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ}
    (hstd : ∀ X : Loc, D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X → Std C0 Cde CE1 CE2 1 X) :
    OPlusAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc := by
  intro X hD hH hC j b hk
  have St := hstd X hD hH hC
  have hO := (segHyp_of St j).oplus b
  have hk4 := hk.2.2.2

  have hSa : (((X.seg C0 CE1 CE2 j).a : ℕ) : ℝ) = (X.a : ℝ) := rfl
  have hSLa : (X.seg C0 CE1 CE2 j).La = X.La C0 := rfl
  rw [hSa, hSLa] at hO
  set A : ℝ := (X.a : ℝ) with hA
  set P : ℝ := (X.p : ℝ) with hPdef
  set La : ℝ := X.La C0 with hLadef
  set s : ℝ := (segS X.TT j : ℝ) with hsdef
  set q : ℝ := (X.m : ℝ) + 1 with hq
  have hP5 : (5 : ℝ) ≤ P := by
    show (5 : ℝ) ≤ (X.p : ℝ)
    exact_mod_cast St.p5
  have hP : (0 : ℝ) < P := by linarith
  have ha : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hb : 0 < X.b' := St.bpos
  have hbp : X.b' * P < A := by
    have h1 : P < A / X.b' := St.pab
    rw [lt_div_iff₀ hb] at h1
    linarith
  have hY := St.Y1
  have hk2 : X.k ^ 2 ≤ P := by
    have h1 : X.k ^ 2 * X.Y ^ 2 ≤ P := St.pk
    have hY2 : (1 : ℝ) ≤ X.Y ^ 2 := one_le_pow₀ hY
    have h2 : X.k ^ 2 * 1 ≤ X.k ^ 2 * X.Y ^ 2 := mul_le_mul_of_nonneg_left hY2 (sq_nonneg X.k)
    linarith
  have hN1 : (1 : ℝ) ≤ X.N1 := by exact_mod_cast St.N1pos
  have hk5 : 5 ≤ X.k := by linarith [St.N1k]
  have hkP : 5 * X.k ≤ P := by nlinarith
  have hN2 : (2 : ℝ) ≤ X.N := by exact_mod_cast St.N2
  have hLa1 : 1 ≤ La := St.La1
  have hLaN : 2 * X.N * La ≤ X.k := St.LaN
  have hLa : 4 * La ≤ X.k := by nlinarith
  have hsN : s ≤ X.N1 := by
    show ((segS X.TT j : ℕ) : ℝ) ≤ (X.N1 : ℝ)
    exact_mod_cast (St.segB j).2
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have hs2 : 2 * s ≤ X.k := by linarith [St.N1k]
  have hq1 : 1 ≤ q := by rw [hq]; linarith [(Nat.cast_nonneg X.m : (0 : ℝ) ≤ X.m)]

  have e1 : A / P ^ 2 ≤ A / 25 := div_le_div_of_nonneg_left ha (by norm_num) (by nlinarith)
  have e2 : s * (2 * (X.b' / P)) ≤ A / 25 := by
    rw [show s * (2 * (X.b' / P)) = 2 * s * X.b' / P by ring, div_le_div_iff₀ hP (by norm_num)]
    have f1 := mul_le_mul_of_nonneg_right hs2 hb.le
    have f2 := mul_le_mul_of_nonneg_right hkP hb.le
    have f3 := mul_le_mul_of_nonneg_right hP5 ha
    nlinarith
  have e3 : (La / q + 4 / P ^ 2) * (s * (2 * A / P)) ≤ A / 4 + 4 * A / 125 := by
    have hsA : 0 ≤ s * (2 * A / P) := by positivity
    have g1 : (La / q + 4 / P ^ 2) * (s * (2 * A / P)) ≤ (La + 4 / P ^ 2) * (s * (2 * A / P)) :=
      mul_le_mul_of_nonneg_right (by
        have := div_le_self (show (0 : ℝ) ≤ La by linarith) hq1
        linarith) hsA
    have g2 : (La + 4 / P ^ 2) * (s * (2 * A / P)) = 2 * La * s * A / P + 8 * s * A / P ^ 3 := by
      field_simp
      ring
    have g3 : 2 * La * s * A / P ≤ A / 4 := by
      rw [div_le_div_iff₀ hP (by norm_num)]
      have hm := mul_le_mul hLa hs2 (by positivity) (by linarith)
      have h8 : 8 * (La * s) ≤ P := by
        have e : X.k * X.k = X.k ^ 2 := by ring
        linarith
      have h9 := mul_le_mul_of_nonneg_right h8 ha
      linarith
    have g4 : 8 * s * A / P ^ 3 ≤ 4 * A / 125 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : 8 * s ≤ 4 * P / 5 := by linarith
      have h2 : (25 : ℝ) ≤ P ^ 2 := by
        have := mul_le_mul hP5 hP5 (by norm_num) hP.le
        rw [sq]
        linarith
      have h3 : 8 * s * A * 125 ≤ 100 * P * A := by
        have := mul_le_mul_of_nonneg_right h1 ha
        linarith
      have h4 : 100 * P * A ≤ 4 * A * P ^ 3 := by
        have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * A * P)
        have e : 4 * A * P * P ^ 2 = 4 * A * P ^ 3 := by ring
        linarith
      linarith
    linarith
  have e4 : 2 * (La * X.b' / q) ≤ A / 10 := by
    have g1 : La * X.b' / q ≤ La * X.b' := div_le_self (by positivity) hq1
    have g2 : 20 * (La * X.b') ≤ A := by
      have f1 := mul_le_mul_of_nonneg_right hLa hb.le
      have f2 := mul_le_mul_of_nonneg_right hkP hb.le
      linarith
    linarith
  have hwin := ((St.winA _ (next_mem X.TT j).1).1)
  have hfin : (b.oPlus : ℝ) ≤ (X.aT (segNext X.TT j) : ℝ) := by
    have := hO
    linarith
  unfold segAPlus
  exact_mod_cast hfin
end Formalism.MainNotions.ColumnSystems.Pf
