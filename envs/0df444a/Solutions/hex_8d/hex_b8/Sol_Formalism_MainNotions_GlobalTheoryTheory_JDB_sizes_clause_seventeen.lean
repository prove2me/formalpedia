-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JDB.sizes_clause_seventeen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:12:42.16179+00:00
-- url     : https://prove2.me/submissions/47bd3b9f-b292-4c06-b413-c9eca044f599

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_3d.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_rk
import Theorems.hex_81.hex_22.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_pi_le_v
import Theorems.hex_af.hex_0e.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_basic
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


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
open Formalism.MainNotions.GlobalTheoryTheory.JDB
open Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.GlobalTheoryTheory.JDB
theorem _root_.solution {D : D7} (L : SizeData₂ D) (P : ParameterChoice' D L) (S : SizesAt L) (hx : 3 ≤ L.sc.x) :
    Real.pi ≤ D.host.v ∧ Real.log D.host.v ≤ L.sc.L ∧
    (D.R.f : ℝ) ≤ L.sc.x ^ (max 5 (P.CYL + 1)) ∧ (D.R.m : ℝ) ^ 2 * L.sc.L ≤ D.R.k ∧
    (D.R.k : ℝ) ≤ L.sc.x ^ (max 5 (P.CYL + 1)) ∧
    (∀ i : Fin 2, ((D.R.k : ℝ) * L.sc.b) ^ 8 ≤ (D.host.g i : ℝ) ∧
      Real.log (D.host.g i : ℝ) ≤ max 5 (P.CYL + 1) * L.sc.L) ∧
    1 ≤ ((D.s.Del : ℚ) : ℝ) := by
  obtain ⟨hk3, hm2, hkt, hkr, hn1, hf, hmk⟩ := db_rk D
  obtain ⟨hL1, hLx, hb2, hkb, hvb, hlx⟩ := db_basic L S hx
  obtain ⟨hN, -, hK, hKR, -, -, -, -, -, -, -, -, -, -, -, -, hDel, -, -, -, hG, -⟩ := S
  have hx1 : 1 ≤ L.sc.x := by linarith
  have hx0 : 0 < L.sc.x := by linarith
  have he0 := L.sc.eps_pos
  have he1 := L.sc.eps_lt
  have hth : szTh L = L.sc.eps / 100 := rfl
  have h5 : L.sc.x ^ (5 : ℝ) ≤ L.sc.x ^ (max 5 (P.CYL + 1)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left _ _)
  have hpiv := db_pi_le_v D
  refine ⟨hpiv, ?_, ?_, hKR.2.2.2.2.1, ?_, ?_, ?_⟩
  · have h1 := Real.log_le_log (by linarith [Real.pi_pos]) hvb
    rwa [show L.sc.b = Real.exp L.sc.L from rfl, Real.log_exp] at h1
  · have h1 : (D.R.n : ℝ) ≤ L.sc.x ^ (2 + 8 * L.sc.eps + szTh L) := hN.2
    have h2 : L.sc.x ^ (1 : ℝ) * L.sc.x ^ (2 + 8 * L.sc.eps + szTh L) ≤ L.sc.x ^ (5 : ℝ) := by
      rw [← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by rw [hth]; linarith)
    rw [Real.rpow_one] at h2
    have h3 : 0 < L.sc.x ^ (2 + 8 * L.sc.eps + szTh L) := Real.rpow_pos_of_pos hx0 _
    rw [hf]
    nlinarith
  · have h1 : (D.R.k : ℝ) ≤ L.sc.x ^ (9 / 2 + 10 * L.sc.eps + szTh L) := hK.2
    have h2 : L.sc.x ^ (9 / 2 + 10 * L.sc.eps + szTh L) ≤ L.sc.x ^ (5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by rw [hth]; linarith)
    linarith
  · intro i
    refine ⟨(hG i i).1, ?_⟩
    obtain ⟨Y, hY1, -, hY3, hY4⟩ := P.g_Y
    have hY0 : 0 < Y := lt_of_lt_of_le (pow_pos (mul_pos (by linarith) (by linarith)) 8) hY1
    have hg0 : (0 : ℝ) < D.host.g i := lt_of_lt_of_le hY0 (hY4 i).1
    have h1 := Real.log_le_log hg0 (hY4 i).2
    rw [Real.log_mul (by norm_num) hY0.ne'] at h1
    have h2 := Real.log_two_lt_d9
    have h3 : (P.CYL + 1) * L.sc.L ≤ max 5 (P.CYL + 1) * L.sc.L :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
    nlinarith
  · have h1 : (D.R.N D.R.m : ℝ) * (D.R.m : ℝ) ^ 10 ≤ ((D.s.Del : ℚ) : ℝ) := hDel.1
    have h2 : (1 : ℝ) ≤ D.R.N D.R.m := by
      have : 1 ≤ D.R.N D.R.m := by
        unfold Ranks.N
        have := D.R.m_add_three_le_k
        omega
      exact_mod_cast this
    have h3 : (1 : ℝ) ≤ (D.R.m : ℝ) ^ 10 := one_le_pow₀ (by linarith)
    nlinarith
end Formalism.MainNotions.GlobalTheoryTheory.JDB
