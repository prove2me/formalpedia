-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JSL.jnt_sizes_slopes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:08:43.023421+00:00
-- url     : https://prove2.me/submissions/721d3bc7-f021-4b43-9505-270afc16b835

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_42.hex_b1.Thm_Formalism_MainNotions_GlobalTheoryTheory_JSL_jnt_rpow_le_pow
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.JSL
open Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.GlobalTheoryTheory.JSL
theorem _root_.solution (D : D7) (L : SizeData₂ D) (hS : SizesAt L) (hx2 : 2 ≤ L.sc.x)
    (hX : L.sc.x ^ 14 ≤ L.sc.X') :
    Real.log (D.R.k : ℝ) ≤ 5 * Real.log L.sc.x ∧
    (D.R.f : ℝ) * D.R.k * (L.sc.b' + L.Sc) ≤ D.host.TT.card * L.sc.a ∧
    (D.R.f : ℝ) * (D.R.k : ℝ) ^ 2 ≤ D.host.TT.card * L.sc.a := by
  obtain ⟨hSN, -, hSK, -, -, -, -, hTT, -, -, -, -, -, -, -, -, hDel, -⟩ := hS
  have he0 := L.sc.eps_pos
  have he1 := L.sc.eps_lt
  have hx1 : 1 ≤ L.sc.x := by linarith
  have hx : 0 < L.sc.x := by linarith
  have hb : 0 < L.sc.b := Real.exp_pos _
  have ha : 0 < L.sc.a := mul_pos hx hb
  have hXp : 0 < L.sc.X' := Real.exp_pos _
  have hb' : 0 < L.sc.b' := div_pos ha hXp
  have hSc := L.Sc_pos
  have hn3 : (D.R.n : ℝ) ≤ L.sc.x ^ 3 :=
    hSN.2.trans (jnt_rpow_le_pow hx1 3 (by unfold szTh; push_cast; linarith))
  have hk5 : (D.R.k : ℝ) ≤ L.sc.x ^ 5 :=
    hSK.2.trans (jnt_rpow_le_pow hx1 5 (by unfold szTh; push_cast; linarith))
  have hkN : 5 ≤ D.R.k := by have := D.R.m_add_three_le_k; have := D.R.two_le_m; omega
  have hkR : (5 : ℝ) ≤ D.R.k := by exact_mod_cast hkN
  have hk0 : (0 : ℝ) < D.R.k := by linarith
  have hnpos : (0 : ℝ) < D.R.n := by
    have : 0 < D.R.n := by unfold Ranks.n; positivity
    exact_mod_cast this
  have hn1 : (1 : ℝ) ≤ D.R.n := by
    have : 1 ≤ D.R.n := D.R.toFrame.ord_pos
    exact_mod_cast this
  have hf : (D.R.f : ℝ) = 2 * D.R.n := by unfold Ranks.f; push_cast; ring
  have hnT : (1 : ℝ) ≤ D.host.TT.card := by
    have h0 : (0 : ℝ) < D.host.TT.card :=
      lt_of_lt_of_le (mul_pos (mul_pos (Real.rpow_pos_of_pos hx _) hnpos)
        (Real.rpow_pos_of_pos hx _)) hTT.1
    have : 0 < D.host.TT.card := by exact_mod_cast h0
    exact_mod_cast this
  have hx6 : (64 : ℝ) ≤ L.sc.x ^ 6 := by
    calc (64 : ℝ) = 2 ^ 6 := by norm_num
      _ ≤ L.sc.x ^ 6 := pow_le_pow_left₀ (by norm_num) hx2 6
  have hx8 : 0 < L.sc.x ^ 8 := by positivity
  have hx13 : 0 < L.sc.x ^ 13 := by positivity
  have haT : L.sc.a ≤ D.host.TT.card * L.sc.a := le_mul_of_one_le_left ha.le hnT
  refine ⟨?_, ?_, ?_⟩
  · have := Real.log_le_log hk0 hk5
    rw [Real.log_pow] at this
    push_cast at this
    exact this
  · have hScb : L.Sc ≤ L.sc.b' := by
      have h1 : (D.R.k : ℝ) * L.Sc ≤ L.sc.b' / (L.sc.x * D.R.n) := hDel.2.2.2.1
      have h2 : L.sc.b' / (L.sc.x * D.R.n) ≤ L.sc.b' :=
        div_le_self hb'.le (by nlinarith)
      have h3 : L.Sc ≤ (D.R.k : ℝ) * L.Sc := le_mul_of_one_le_left hSc.le (by linarith)
      linarith
    have h2fk : 2 * ((D.R.f : ℝ) * D.R.k) ≤ L.sc.X' := by
      rw [hf]
      calc 2 * (2 * (D.R.n : ℝ) * D.R.k) = 4 * ((D.R.n : ℝ) * D.R.k) := by ring
        _ ≤ 4 * (L.sc.x ^ 3 * L.sc.x ^ 5) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul hn3 hk5 hk0.le (by positivity)
        _ = 4 * L.sc.x ^ 8 := by ring
        _ ≤ L.sc.x ^ 6 * L.sc.x ^ 8 := mul_le_mul_of_nonneg_right (by linarith) hx8.le
        _ = L.sc.x ^ 14 := by ring
        _ ≤ L.sc.X' := hX
    have hfk0 : 0 ≤ (D.R.f : ℝ) * D.R.k := by positivity
    calc (D.R.f : ℝ) * D.R.k * (L.sc.b' + L.Sc) ≤ (D.R.f : ℝ) * D.R.k * (2 * L.sc.b') :=
          mul_le_mul_of_nonneg_left (by linarith) hfk0
      _ = (2 * ((D.R.f : ℝ) * D.R.k)) * L.sc.b' := by ring
      _ ≤ L.sc.X' * L.sc.b' := mul_le_mul_of_nonneg_right h2fk hb'.le
      _ = L.sc.a := by unfold Scale.b'; field_simp
      _ ≤ _ := haT
  · have hXa : L.sc.X' ≤ L.sc.a := by
      have h1 : L.sc.X' ≤ L.sc.b := by
        unfold Scale.X' Scale.b Scale.L
        exact Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
      have h2 : L.sc.b ≤ L.sc.a := le_mul_of_one_le_left hb.le hx1
      linarith
    rw [hf]
    calc 2 * (D.R.n : ℝ) * (D.R.k : ℝ) ^ 2 ≤ 2 * L.sc.x ^ 3 * (L.sc.x ^ 5) ^ 2 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hn3 (by norm_num))
            (pow_le_pow_left₀ hk0.le hk5 2) (by positivity) (by positivity)
      _ = 2 * L.sc.x ^ 13 := by ring
      _ ≤ L.sc.x * L.sc.x ^ 13 := mul_le_mul_of_nonneg_right hx2 hx13.le
      _ = L.sc.x ^ 14 := by ring
      _ ≤ L.sc.X' := hX
      _ ≤ L.sc.a := hXa
      _ ≤ _ := haT
end Formalism.MainNotions.GlobalTheoryTheory.JSL
