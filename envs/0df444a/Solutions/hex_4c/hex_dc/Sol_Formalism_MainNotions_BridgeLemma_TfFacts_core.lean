-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.TfFacts.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:00:12.449064+00:00
-- url     : https://prove2.me/submissions/e47dd6b1-cf48-4387-bf7e-c14f8cdaf21b

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
import Theorems.hex_b3.hex_cb.Thm_Formalism_MainNotions_BridgeLemma_tf_m_eq
import Theorems.hex_62.hex_4f.Thm_Formalism_MainNotions_BridgeLemma_five_le_k_real
import Theorems.hex_8c.hex_75.Thm_Formalism_MainNotions_BridgeLemma_one_le_scale_base_alt
import Theorems.hex_f1.hex_7d.Thm_Formalism_MainNotions_BridgeLemma_tf_logk
import Theorems.hex_8a.hex_29.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_aEff_bd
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt Formalism.MainNotions.S.UnitaryVolumeMass Formalism.MainNotions.S.Bridge
variable {D : D7} {large₂ : SizeData₂ D} {C' Cl Cu C0 : ℝ}
namespace Formalism.MainNotions.BridgeLemma
namespace TfFacts
theorem _root_.solution (F : TfFacts D large₂ C' Cl Cu C0) {C3 : ℝ} (hCl : 4 ≤ Cl) (hC3 : 2 * C3 ≤ D.R.m)
    (hCu : Cu * large₂.sc.L ≤ (D.R.m : ℝ) - 1) (u : D.what₂.Word) (τ : D.what₂.Tau) :
    Real.pi ^ (2 * D.R.rS + 1) * (D.R.k : ℝ) ^ (3 * D.R.rS) ≤
      (∏ j ∈ Finset.Icc 1 D.R.m, bOne D τ j) * (D.R.k : ℝ) ^ (-C3) / aEff D u τ := by
  obtain ⟨ha0, ha1⟩ := F.aEff_bd hCl u τ
  have hK := five_le_k_real D
  have hK0 : (0 : ℝ) < D.R.k := by linarith
  have hK1 : (1 : ℝ) ≤ D.R.k := by linarith
  have hm := tf_m_eq D
  have hmR : (D.R.m : ℝ) = 2 * (D.R.rS : ℝ) + 2 := by rw [hm]; push_cast; ring

  have hP : ∏ j ∈ Finset.Icc 1 D.R.m, bOne D τ j = bOne D τ 1 * ∏ j ∈ Finset.Ioc 1 D.R.m, bOne D τ j := by
    rw [Finset.Icc_eq_cons_Ioc (by omega : 1 ≤ D.R.m), Finset.prod_cons]
  have hQ : ((D.R.k : ℝ) ^ 4) ^ (2 * D.R.rS + 1) ≤ ∏ j ∈ Finset.Ioc 1 D.R.m, bOne D τ j := by
    have hc : (Finset.Ioc 1 D.R.m).card = 2 * D.R.rS + 1 := by rw [Nat.card_Ioc]; omega
    rw [← hc, ← Finset.prod_const]
    refine Finset.prod_le_prod (fun j _ => by positivity) (fun j hj => ?_)
    rw [Finset.mem_Ioc] at hj
    refine le_trans ?_ (F.hbk τ j (by omega) hj.2)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hK1 (by exact_mod_cast hCl)
  have hb0 : 0 < bOne D τ 1 := by
    have h1 : 0 < large₂.sc.b ^ Cu := Real.rpow_pos_of_pos (by linarith [one_le_scale_base_alt large₂]) _
    by_contra hneg
    have : bOne D τ 1 * large₂.sc.b ^ Cu ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) h1.le
    linarith

  have hpi : Real.pi ^ (2 * D.R.rS + 1) ≤ (D.R.k : ℝ) ^ (2 * D.R.rS + 1) :=
    pow_le_pow_left₀ Real.pi_pos.le (by linarith [Real.pi_le_four]) _
  have hbC : large₂.sc.b ^ Cu ≤ (D.R.k : ℝ) ^ (2 * D.R.rS + 1) := by
    have e1 : large₂.sc.b ^ Cu = Real.exp (Cu * large₂.sc.L) := by
      unfold Scale.b; rw [← Real.exp_mul, mul_comm]
    have e2 : (D.R.k : ℝ) ^ (2 * D.R.rS + 1) = Real.exp (Real.log D.R.k * ((2 * D.R.rS + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hK0]
    rw [e1, e2, Real.exp_le_exp]
    have h1 := tf_logk D
    have h2 : Cu * large₂.sc.L ≤ ((2 * D.R.rS + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h3 : (0 : ℝ) ≤ ((2 * D.R.rS + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hk3 : (D.R.k : ℝ) ^ C3 ≤ (D.R.k : ℝ) ^ (D.R.rS + 1) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hK1 ?_
    push_cast; linarith
  have hk3pos : 0 < (D.R.k : ℝ) ^ C3 := Real.rpow_pos_of_pos hK0 _
  have hbCpos : 0 < large₂.sc.b ^ Cu := Real.rpow_pos_of_pos (by linarith [one_le_scale_base_alt large₂]) _
  have key : Real.pi ^ (2 * D.R.rS + 1) * (D.R.k : ℝ) ^ (3 * D.R.rS) * large₂.sc.b ^ Cu * (D.R.k : ℝ) ^ C3 ≤
      ∏ j ∈ Finset.Ioc 1 D.R.m, bOne D τ j := by
    calc Real.pi ^ (2 * D.R.rS + 1) * (D.R.k : ℝ) ^ (3 * D.R.rS) * large₂.sc.b ^ Cu * (D.R.k : ℝ) ^ C3
        ≤ (D.R.k : ℝ) ^ (2 * D.R.rS + 1) * (D.R.k : ℝ) ^ (3 * D.R.rS) * (D.R.k : ℝ) ^ (2 * D.R.rS + 1) *
            (D.R.k : ℝ) ^ (D.R.rS + 1) := by gcongr
      _ = (D.R.k : ℝ) ^ (8 * D.R.rS + 3) := by ring
      _ ≤ (D.R.k : ℝ) ^ (8 * D.R.rS + 4) := pow_le_pow_right₀ hK1 (by omega)
      _ = ((D.R.k : ℝ) ^ 4) ^ (2 * D.R.rS + 1) := by ring
      _ ≤ _ := hQ
  rw [le_div_iff₀ ha0, hP, Real.rpow_neg hK0.le]
  have hA : 0 ≤ Real.pi ^ (2 * D.R.rS + 1) * (D.R.k : ℝ) ^ (3 * D.R.rS) := by positivity
  calc Real.pi ^ (2 * D.R.rS + 1) * (D.R.k : ℝ) ^ (3 * D.R.rS) * aEff D u τ
      ≤ Real.pi ^ (2 * D.R.rS + 1) * (D.R.k : ℝ) ^ (3 * D.R.rS) * (bOne D τ 1 * large₂.sc.b ^ Cu) := by gcongr
    _ = bOne D τ 1 * (Real.pi ^ (2 * D.R.rS + 1) * (D.R.k : ℝ) ^ (3 * D.R.rS) * large₂.sc.b ^ Cu * (D.R.k : ℝ) ^ C3) *
          ((D.R.k : ℝ) ^ C3)⁻¹ := by field_simp
    _ ≤ bOne D τ 1 * (∏ j ∈ Finset.Ioc 1 D.R.m, bOne D τ j) * ((D.R.k : ℝ) ^ C3)⁻¹ := by gcongr
end TfFacts
end Formalism.MainNotions.BridgeLemma
