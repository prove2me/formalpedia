-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.one_segment_of_upper_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:21:40.993256+00:00
-- url     : https://prove2.me/submissions/ee11b7d7-0e5f-43ce-b24e-a447722bcf07

import Definitions.hex_15.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RankDefs
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Theorems.hex_4e.hex_5f.Thm_Formalism_MainNotions_ColumnSystems_Pf_le_and_half_le_prod_one_sub_exp_neg_of_bounds
import Theorems.hex_30.hex_56.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_half_ratio_le_segment_base_of_std
import Theorems.hex_43.hex_4a.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_La_ge
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3c.hex_f5.Thm_Formalism_MainNotions_ColumnSystems_Closed_mono
import Theorems.hex_71.hex_69.Thm_Formalism_MainNotions_ColumnSystems_InWin_mono
import Theorems.hex_ba.hex_ae.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_Q1
import Theorems.hex_69.hex_25.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_k5
import Theorems.hex_7e.hex_0b.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_kQ
import Theorems.hex_6b.hex_83.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_kYLab
import Theorems.hex_34.hex_4d.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_one_le_level_alt
import Theorems.hex_30.hex_f2.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_and
import Theorems.hex_72.hex_26.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_mono
import Theorems.hex_9c.hex_29.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_of_explicit
import Theorems.hex_e5.hex_07.Thm_Formalism_MainNotions_ColumnSystems_Pf_std_of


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
theorem _root_.solution {D : Formalism.BasicNotions.D7} (hU : RestUp) (hL : RestLow) : RootMultiplicityTwoBeyond D := by
  have hS : TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 _ Cc => 24 ≤ C0 ∧
      ∀ X : Loc, D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X → Std C0 Cde CE1 CE2 1 X :=
    TransportedAlt.of_explicit (fun _ => 24) (fun _ _ => 1) (fun Cc _ CE1 CE2 _ => T2 CE1 CE2 Cc 1)
      fun _ _ _ _ _ _ _ _ _ _ hCc hC0 h24 h1 h2 _ _ _ _ _ _ _ _ _ t1 t2 t3 t4 t5 =>
        ⟨h24, fun _ hD hI hc => std_of hCc hC0 h1 h2 le_rfl t1 t2 t3 t4 t5 hD hI hc⟩
  refine TransportedAlt.mono ?_ ((hS.and hU).and hL)
  rintro C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc ⟨⟨⟨h24, hstd⟩, up⟩, low⟩
  intro X _ W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ jO w hSet hH hc j m hm0 hmM rz ry hd
  have hD1 : D1num X := ⟨hSet.1.prime, hSet.1.five_le, hSet.1.two_le, hSet.1.even⟩
  have hs := hstd X hD1 hH hc
  have hLa : 24 ≤ X.La C0 := le_trans h24 (hs.La_ge (by linarith))
  have hcore := le_and_half_le_prod_one_sub_exp_neg_of_bounds (M := ((⌈m⌉₊ : ℕ) : ℝ)) hs.k5 hs.Q1 hs.Y1 hs.one_le_level_alt hLa hs.bpos hs.kYLab (hs.kQ le_rfl) (hs.half_ratio_le_segment_base_of_std j)
    hm0 hmM (Nat.cast_nonneg _) (Nat.ceil_lt_add_one hm0)
  refine ⟨?_, up X W Qq O Kf ι σ jO w hSet hH hc j m hm0 rz ry hd⟩
  have hlow := low X W Qq O Kf ι σ jO w hSet hH hc j m hm0 hcore.1 rz ry hd
  have hfac : 1 / 2 ≤ lowFac C0 CE1 CE2 X j ⌈m⌉₊ := by
    have hkm : (X.m : ℝ) = X.k - 1 := by unfold Loc.k; ring
    unfold lowFac
    rw [hkm]
    exact hcore.2
  have hmm : (0 : ℝ) ≤ (mmB C0 CE1 CE2 X j rz ry : ℝ) := Nat.cast_nonneg _
  have h1 : 1 / 2 * (mmB C0 CE1 CE2 X j rz ry : ℝ) ≤ lowFac C0 CE1 CE2 X j ⌈m⌉₊ * (mmB C0 CE1 CE2 X j rz ry : ℝ) :=
    mul_le_mul_of_nonneg_right hfac hmm
  have h2 : (mmB C0 CE1 CE2 X j rz ry : ℝ) / 2 ≤ (rankOnDigits O C0 CE1 CE2 X j m rz ry : ℝ) := by linarith
  exact h2
end Formalism.MainNotions.ColumnSystems.Pf
