-- Prove2me | solution 1 for Formalism.L2.S.Pv.Mom.paramTieG_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:15:57.839117+00:00
-- url     : https://prove2.me/submissions/75f92fc3-c766-432c-b12c-a259b8ba13ad

import Definitions.hex_d6.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchurG
import Definitions.hex_97.hex_67.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NearParameterGap
import Definitions.hex_2a.hex_53.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyFormalDegreeLowerBound
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_b0.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomTie
import Theorems.hex_d8.hex_49.Thm_Formalism_L2_S_Pv_Mom_gapOK_mono
import Theorems.hex_c8.hex_28.Thm_Formalism_L2_S_Pv_Mom_kaS_pos_of_hyp
import Theorems.hex_51.hex_c6.Thm_Formalism_L2_S_Pv_Mom_explicit_gap_le_polynomial
import Theorems.hex_23.hex_b0.Thm_Formalism_L2_S_Pv_Mom_gap_ok_explicit
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_d9.hex_0b.Thm_Formalism_MainNotions_BridgeLemma_szh_gap
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.Mom
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge
namespace Formalism.L2.S.Pv.Mom
theorem _root_.solution {D : D7} {large₂ : SizeData₂ D} {C' Cl Cg cb Cu cT CT : ℝ} (hH : StandingHypotheses D large₂ C' Cl Cg cb Cu cT CT)
    (Cn : ℝ) (hL : 1000 + |Cn| ≤ Cl * large₂.sc.L) : ParamTieG D Cn := by
  have hmf : D.R.m ^ 4 ≤ D.R.f := hH.2.2.1
  have hfk : D.R.f ≤ D.R.k := hH.2.2.2.1
  have hCl : 0 < Cl := hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hk3 : 3 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
  have hm2 : 2 ≤ D.R.m := D.R.two_le_m
  have hrk : D.R.k + 1 ≤ D.R.r := by
    show D.R.k + 1 ≤ D.R.k + D.R.m - 1
    omega
  have hK : (3 : ℝ) ≤ (D.R.k : ℝ) := by exact_mod_cast hk3
  have hM : (2 : ℝ) ≤ (D.R.m : ℝ) := by exact_mod_cast hm2
  have hMF : (D.R.m : ℝ) ^ 4 ≤ (D.R.f : ℝ) := by exact_mod_cast hmf
  have hRK : (D.R.k : ℝ) + 1 ≤ (D.R.r : ℝ) := by exact_mod_cast hrk
  have hR1 : 1 ≤ (D.R.r : ℝ) := by linarith
  have hF1 : 1 ≤ (D.R.f : ℝ) := by
    have : (1 : ℝ) ≤ (D.R.m : ℝ) ^ 4 := one_le_pow₀ (by linarith)
    linarith
  have hX0 : 0 ≤ (D.R.r : ℝ) ^ 19 * (D.R.f : ℝ) ^ 5 := by positivity
  have hX8 : (D.R.r : ℝ) ^ 8 ≤ (D.R.r : ℝ) ^ 19 * (D.R.f : ℝ) ^ 5 := by
    calc (D.R.r : ℝ) ^ 8 ≤ (D.R.r : ℝ) ^ 19 := pow_le_pow_right₀ hR1 (by norm_num)
      _ = (D.R.r : ℝ) ^ 19 * 1 := (mul_one _).symm
      _ ≤ (D.R.r : ℝ) ^ 19 * (D.R.f : ℝ) ^ 5 := by gcongr; exact one_le_pow₀ hF1
  have hX2 : 2 * (D.R.k : ℝ) * (D.R.m : ℝ) ^ 3 ≤ (D.R.r : ℝ) ^ 19 * (D.R.f : ℝ) ^ 5 := by
    have h1 : (D.R.r : ℝ) ^ 2 ≤ (D.R.r : ℝ) ^ 19 := pow_le_pow_right₀ hR1 (by norm_num)
    have h2 : (D.R.f : ℝ) ≤ (D.R.f : ℝ) ^ 5 := by
      calc (D.R.f : ℝ) = (D.R.f : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (D.R.f : ℝ) ^ 5 := pow_le_pow_right₀ hF1 (by norm_num)
    have h3 : (D.R.m : ℝ) ^ 3 ≤ (D.R.m : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h4 : 2 * (D.R.k : ℝ) ≤ (D.R.r : ℝ) ^ 2 := by nlinarith
    calc 2 * (D.R.k : ℝ) * (D.R.m : ℝ) ^ 3 ≤ (D.R.r : ℝ) ^ 2 * (D.R.f : ℝ) :=
          mul_le_mul h4 (h3.trans hMF) (by positivity) (by positivity)
      _ ≤ (D.R.r : ℝ) ^ 19 * (D.R.f : ℝ) ^ 5 := mul_le_mul h1 h2 (by linarith) (by positivity)
  refine ⟨kaS_pos_of_hyp hH, fun τ lam' hd _ => ?_⟩
  refine ⟨Cl * (D.R.r : ℝ) ^ 19 * (D.R.f : ℝ) ^ 5 * large₂.sc.L - 2 * (Cn * (D.R.k : ℝ) * (D.R.m : ℝ) ^ 3), ?_, ?_⟩
  · intro a b hab
    have h1 : Cl * (D.R.r : ℝ) ^ 19 * (D.R.f : ℝ) ^ 5 * large₂.sc.L ≤ |lamD D τ a - lamD D τ b| :=
      Formalism.MainNotions.BridgeLemma.szh_gap hH τ a b hab
    have ha : |lam' a - lamD D τ a| ≤ l1dist lam' (lamD D τ) :=
      Finset.single_le_sum (f := fun i => |lam' i - lamD D τ i|) (fun i _ => abs_nonneg _) (Finset.mem_univ a)
    have hb : |lam' b - lamD D τ b| ≤ l1dist lam' (lamD D τ) :=
      Finset.single_le_sum (f := fun i => |lam' i - lamD D τ i|) (fun i _ => abs_nonneg _) (Finset.mem_univ b)
    have t1 := abs_sub_le (lamD D τ a) (lam' a) (lamD D τ b)
    have t2 := abs_sub_le (lam' a) (lam' b) (lamD D τ b)
    rw [abs_sub_comm (lamD D τ a) (lam' a)] at t1
    linarith
  · refine gapOK_mono (gap_ok_explicit D.R.k D.R.rS (by omega)) ?_
    have hH0 := explicit_gap_le_polynomial D.R.k D.R.rS (by omega)
    rw [Formalism.MainNotions.S.dimS_eq] at hH0
    have hCX : (1000 + |Cn|) * ((D.R.r : ℝ) ^ 19 * (D.R.f : ℝ) ^ 5) ≤ Cl * large₂.sc.L * ((D.R.r : ℝ) ^ 19 * (D.R.f : ℝ) ^ 5) := mul_le_mul_of_nonneg_right hL hX0
    have hCn : Cn * (2 * (D.R.k : ℝ) * (D.R.m : ℝ) ^ 3) ≤ |Cn| * ((D.R.r : ℝ) ^ 19 * (D.R.f : ℝ) ^ 5) :=
      (mul_le_mul_of_nonneg_right (le_abs_self Cn) (by positivity)).trans
        (mul_le_mul_of_nonneg_left hX2 (abs_nonneg Cn))
    have hGX : Cl * (D.R.r : ℝ) ^ 19 * (D.R.f : ℝ) ^ 5 * large₂.sc.L = Cl * large₂.sc.L * ((D.R.r : ℝ) ^ 19 * (D.R.f : ℝ) ^ 5) := by ring
    nlinarith [hH0, hX8, hCX, hCn, hGX]
end Formalism.L2.S.Pv.Mom
