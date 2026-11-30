-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.seg_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:36:15.603256+00:00
-- url     : https://prove2.me/submissions/5b6c191e-4c6d-4873-bad4-c3ec5a897850

import Definitions.hex_15.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RankDefs
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
import Theorems.hex_2c.hex_aa.Thm_Formalism_MainNotions_ColumnSystems_Pf_choose_ratio
import Theorems.hex_eb.hex_fc.Thm_Formalism_MainNotions_ColumnSystems_Pf_four_fac
import Theorems.hex_d2.hex_c9.Thm_Formalism_MainNotions_ColumnSystems_Pf_symDim_toNat
import Theorems.hex_76.hex_99.Thm_Formalism_MainNotions_ColumnSystems_Pf_seg_num
import Theorems.hex_07.hex_bf.Thm_Formalism_MainNotions_ColumnSystems_Pf_ratio_num
import Theorems.hex_95.hex_ad.Thm_Formalism_MainNotions_ColumnSystems_Pf_chain_num
import Theorems.hex_e3.hex_df.Thm_Formalism_MainNotions_ColumnSystems_Pf_first_coefficient_facts
import Theorems.hex_ba.hex_ae.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_Q1
import Theorems.hex_fa.hex_bd.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_apos
import Theorems.hex_58.hex_1c.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_ba
import Theorems.hex_69.hex_25.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_k5
import Theorems.hex_7e.hex_0b.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_kQ
import Theorems.hex_34.hex_4d.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_one_le_level_alt
import Theorems.hex_18.hex_6c.Thm_Formalism_MainNotions_ColumnSystems_Pf_start_mem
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
variable {C0 Cde CE1 CE2 : ℝ} {X : Loc}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (h : Std C0 Cde CE1 CE2 1 X) {m : ℝ} (hm : 0 ≤ m) (hB : brk C0 CE1 CE2 X m < 1 / 6)
    (j : Fin (numSeg X.TT)) (R : ℝ)
    (hseg : (⌈m⌉₊ : ℝ) ≤ ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) * X.N1 * X.La C0 / X.k →
      lowFac C0 CE1 CE2 X j ⌈m⌉₊ *
        ((symDim (X.m + 1) ((X.seg C0 CE1 CE2 j).A0 X.p) *
          (∏ i, sd X.m (X.bT (segPos X.TT j i)) * sd X.m (X.aT (segPos X.TT j i))) *
          sd X.m (X.bT (segNext X.TT j)) : ℕ) : ℝ) ≤ R) :
    (1 - 3 * brk C0 CE1 CE2 X m) * ((sd X.m (X.aT (segStart X.TT j)) : ℝ) *
        ((∏ i, (sd X.m (X.bT (segPos X.TT j i)) : ℝ) * (sd X.m (X.aT (segPos X.TT j i)) : ℝ)) *
          (sd X.m (X.bT (segNext X.TT j)) : ℝ))) ≤ ((X.p ^ segG X.TT j : ℕ) : ℝ) ^ X.m * R := by
  have ha := h.apos
  have hm4 : (1 : ℝ) ≤ (X.m : ℝ) := by
    have := h.N1k
    have h2 := h.one_le_level_alt
    have hkm : X.k = (X.m : ℝ) + 1 := rfl
    linarith
  obtain ⟨hQj1, hQjQ, hfl, hA0lo⟩ := first_coefficient_facts h j
  have hA0pos : (0 : ℝ) < ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) :=
    lt_of_lt_of_le (div_pos ha (by have := h.Q1; linarith)) hA0lo
  have hA0nn : 0 ≤ (X.seg C0 CE1 CE2 j).A0 X.p := by exact_mod_cast hA0pos.le
  have hcast : ((((X.seg C0 CE1 CE2 j).A0 X.p).toNat : ℕ) : ℝ) = ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hA0nn
  have he21 : Real.exp (-(X.La C0) / 3) ≤ Real.exp (-(X.La C0) / 8) :=
    Real.exp_le_exp.mpr (by have := h.La1; linarith)
  have he1 : Real.exp (-(X.La C0) / 8) ≤ 1 := Real.exp_le_one_iff.mpr (by have := h.La1; linarith)
  obtain ⟨hrange, hx0, hx1, hz0, hδ1, hδa0, hsum⟩ := seg_num (mN := (X.m : ℝ)) (cm := (⌈m⌉₊ : ℝ)) h.k5 h.Q1 h.bpos h.ba
    h.Y1 h.E0nn h.one_le_level_alt h.La1 rfl hm4 hA0lo (h.kQ le_rfl) hm (Nat.ceil_lt_add_one hm) (Nat.cast_nonneg _)
    (Real.exp_pos (-(X.La C0) / 8)) (Real.exp_pos (-(X.La C0) / 3)) he21 hB
  have hs := hseg hrange
  have hbern : 1 - (X.m : ℝ) * ((2 * (X.a : ℝ) / (X.k * X.Y) + X.E0 C0 CE1 CE2 + X.Q) / (X.a : ℝ)) ≤
      (1 + -((2 * (X.a : ℝ) / (X.k * X.Y) + X.E0 C0 CE1 CE2 + X.Q) / (X.a : ℝ))) ^ X.m := by
    have := one_add_mul_le_pow
      (a := -((2 * (X.a : ℝ) / (X.k * X.Y) + X.E0 C0 CE1 CE2 + X.Q) / (X.a : ℝ))) (by linarith) X.m
    linarith
  have hratio := choose_ratio ((X.seg C0 CE1 CE2 j).A0 X.p).toNat (X.aT (segStart X.TT j)) X.m
    ((X.p ^ segG X.TT j : ℕ) : ℝ) (1 + -((2 * (X.a : ℝ) / (X.k * X.Y) + X.E0 C0 CE1 CE2 + X.Q) / (X.a : ℝ)))
    (by linarith) (by linarith)
    (by
      intro t ht
      rw [hcast]
      obtain ⟨hw1, hw2⟩ := h.winA _ (start_mem X.TT j).1
      have e : (X.a : ℝ) * (1 + 2 / (X.k * X.Y)) = (X.a : ℝ) + 2 * (X.a : ℝ) / (X.k * X.Y) := by ring
      rw [e] at hw2
      exact ratio_num ha rfl hδa0 hw1 hw2 (by exact_mod_cast ht) hQj1 h.Q1 hfl)
  have hfour := four_fac (Real.exp_pos (-(X.La C0) / 8)).le he1 (Real.exp_pos (-(X.La C0) / 3)).le (le_trans he21 he1)
    hx0 hx1 hz0 hbern
  rw [symDim_toNat _ _ hA0nn] at hs
  push_cast at hs
  refine chain_num (lf := lowFac C0 CE1 CE2 X j ⌈m⌉₊) (sA := (sd X.m ((X.seg C0 CE1 CE2 j).A0 X.p).toNat : ℝ))
    ?_ (Nat.cast_nonneg _) (by positivity) ?_ hratio (by positivity) ?_
  · unfold lowFac brk
    linarith
  · unfold lowFac
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith [le_trans he21 he1])) (by linarith)
  · calc _ = _ := by ring
      _ ≤ R := hs
end Formalism.MainNotions.ColumnSystems.Pf
