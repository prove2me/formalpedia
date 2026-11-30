-- Prove2me | solution 1 for Formalism.MainNotions.J.family_auxiliary_prime_size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:42:28.574122+00:00
-- url     : https://prove2.me/submissions/58405dd4-48f6-4c76-8489-ed96a59fb0cc

import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_10.hex_05.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_LogEightBound_ProgTwo
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_d3.hex_ec.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_FamilyAuxiliaryPrimeSize
import Theorems.hex_68.hex_25.Thm_Formalism_MainNotions_J_auxiliary_prime_size_bound
import Theorems.hex_75.hex_94.Thm_Formalism_MainNotions_J_zPr_pos
import Theorems.hex_c8.hex_c5.Thm_Formalism_MainNotions_J_card_pf_le
import Theorems.hex_16.hex_a4.Thm_Formalism_MainNotions_J_log_rPr_le
import Theorems.hex_a8.hex_4d.Thm_Formalism_MainNotions_J_log_cond_le
import Theorems.hex_88.hex_26.Thm_Formalism_MainNotions_J_log_zPr_le
import Theorems.hex_9c.hex_c8.Thm_Formalism_MainNotions_J_numeric_log_square_estimate
import Theorems.hex_57.hex_47.Thm_Formalism_MainNotions_AbsolutelyIrreducibleSpan_condE_pos
import Theorems.hex_0f.hex_02.Thm_Formalism_MainNotions_AbsolutelyIrreducibleSpan_rPr_mem
import Theorems.hex_ac.hex_92.Thm_Formalism_MainNotions_FamCore_L_ez
import Theorems.hex_bf.hex_2f.Thm_Formalism_MainNotions_FamCore_one_le_J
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
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) :
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (_ : Fm.x1 < x) (i : Fm.Ix x), AbsolutelyIrreducibleSpan.adm9 (Fm.D x i) (Fm.L x i) := by
  have heps : 0 < eps := by
    obtain ⟨i0⟩ := Fm.Ix_zero
    have := (Fm.L 0 i0).sc.eps_pos
    rwa [Fm.L_eps] at this
  obtain ⟨C, hC, h9⟩ := auxiliary_prime_size_bound
  obtain ⟨C₁, hC₁, hr'⟩ := log_rPr_le
  set K0 : ℝ := Fm.PK.getD 21 0 with hK0
  have hK : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), (Fm.params x hx i).CccK = K0 := by
    intro x hx i
    rw [hK0, ← Fm.params_K x hx i]
    rfl
  obtain ⟨x0, h0⟩ := numeric_log_square_estimate eps heps C C₁ (Real.log K0) hC hC₁
  have hez : 0 < Fm.ez := div_pos heps (lt_of_lt_of_le one_pos Fm.one_le_J)
  obtain ⟨x2, h2⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop (by positivity : 0 < Fm.ez / 6)).eventually_ge_atTop (Real.log K0))
  refine ⟨max x0 x2, fun x hx hx1 i => ?_⟩
  have hxa : x0 ≤ x := le_trans (le_max_left _ _) hx
  have hxb : x2 ≤ x := le_trans (le_max_right _ _) hx
  have hLx := Fm.L_x x i hx1
  have hLe := Fm.L_eps x i
  have hS := Fm.sizes x hx1 i
  have hone : 1 < x := by rw [← hLx]; exact (Fm.L x i).sc.one_lt_alt
  have hLL : (Fm.L x i).sc.L = x ^ eps := by unfold Scale.L; rw [hLx, hLe]
  refine h9 (Fm.D x i) (Fm.L x i) ?_ ?_
  · obtain ⟨-, -, -, -, -, -, hQD, -⟩ := hS
    have hq1 := hQD.1
    rw [hLx, Fm.L_ez x i] at hq1
    have hq0 : (0 : ℝ) < ((Fm.D x i).host.q : ℝ) := by exact_mod_cast (Fm.D x i).host.hyp.1.pos
    have hd0 : (0 : ℝ) < ((Fm.D x i).host.d : ℝ) := by exact_mod_cast (Fm.D x i).host.hyp.2.1.pos
    have hKpos : 0 < K0 := by rw [← hK x hx1 i]; exact (Fm.params x hx1 i).CccK_pos
    have hKq : K0 ≤ ((Fm.D x i).host.q : ℝ) :=
      (Real.log_le_log_iff hKpos hq0).1 (le_trans (h2 x hxb) hq1)
    have hN := (Fm.params x hx1 i).ccK_le
    rw [hK x hx1 i] at hN
    have hr : (1 : ℝ) ≤ (AbsolutelyIrreducibleSpan.rPr (Fm.D x i) : ℝ) := by exact_mod_cast (AbsolutelyIrreducibleSpan.rPr_mem (Fm.D x i)).1.one_lt.le
    have hn : (1 : ℝ) ≤ ((Fm.D x i).host.QS : ℝ) := by exact_mod_cast (Fm.D x i).host.QS_pos
    have h3 : (Ideal.absNorm (Fm.D x i).host.ccK : ℝ) ≤
        ((AbsolutelyIrreducibleSpan.rPr (Fm.D x i) * LevelStarExponents.condE (Fm.D x i) : ℕ) : ℝ) := by
      unfold LevelStarExponents.condE
      push_cast
      have h4 : K0 * ((Fm.D x i).host.d : ℝ) ≤ ((Fm.D x i).host.q : ℝ) * (Fm.D x i).host.d :=
        mul_le_mul_of_nonneg_right hKq hd0.le
      have h5 : ((Fm.D x i).host.q : ℝ) * (Fm.D x i).host.d ≤
          (AbsolutelyIrreducibleSpan.rPr (Fm.D x i) : ℝ) * (((Fm.D x i).host.QS : ℝ) * (Fm.D x i).host.q * (Fm.D x i).host.d) := by
        have h6 : (1 : ℝ) ≤ (AbsolutelyIrreducibleSpan.rPr (Fm.D x i) : ℝ) * ((Fm.D x i).host.QS : ℝ) := by nlinarith
        have h7 : 0 < ((Fm.D x i).host.q : ℝ) * (Fm.D x i).host.d := by positivity
        nlinarith
      linarith
    exact_mod_cast h3
  · have hc := log_cond_le (Fm.L x i) hS
    have hz := log_zPr_le (Fm.L x i) (Fm.params x hx1 i) hS
    rw [hLx, hLe] at hc
    rw [hLL, hLx, hLe, hK x hx1 i] at hz
    have hω := card_pf_le (zPr (Fm.D x i)) (zPr_pos (Fm.D x i))
    have hr0 : (0 : ℝ) < (AbsolutelyIrreducibleSpan.rPr (Fm.D x i) : ℝ) := by exact_mod_cast (AbsolutelyIrreducibleSpan.rPr_mem (Fm.D x i)).1.pos
    have hc0 : (0 : ℝ) < (LevelStarExponents.condE (Fm.D x i) : ℝ) := by exact_mod_cast AbsolutelyIrreducibleSpan.condE_pos (Fm.D x i)
    have hM : Real.log ((AbsolutelyIrreducibleSpan.rPr (Fm.D x i) * LevelStarExponents.condE (Fm.D x i) : ℕ) : ℝ) =
        Real.log (AbsolutelyIrreducibleSpan.rPr (Fm.D x i) : ℝ) + Real.log (LevelStarExponents.condE (Fm.D x i) : ℝ) := by
      push_cast
      exact Real.log_mul hr0.ne' hc0.ne'
    have hM1 : (1 : ℝ) ≤ ((AbsolutelyIrreducibleSpan.rPr (Fm.D x i) * LevelStarExponents.condE (Fm.D x i) : ℕ) : ℝ) := by
      have : 1 ≤ AbsolutelyIrreducibleSpan.rPr (Fm.D x i) * LevelStarExponents.condE (Fm.D x i) :=
        Nat.succ_le_of_lt (Nat.mul_pos (AbsolutelyIrreducibleSpan.rPr_mem (Fm.D x i)).1.pos (AbsolutelyIrreducibleSpan.condE_pos (Fm.D x i)))
      exact_mod_cast this
    rw [hLL]
    refine h0 x hxa hone ((zPr (Fm.D x i)).primeFactors.card : ℝ) _ (Nat.cast_nonneg _) (Real.log_nonneg hM1)
      (le_trans hω hz) ?_
    rw [hM]
    exact add_le_add (hr' (Fm.D x i)) hc
end Formalism.MainNotions.J
