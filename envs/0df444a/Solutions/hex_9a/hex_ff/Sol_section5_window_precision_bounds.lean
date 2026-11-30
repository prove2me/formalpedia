-- Prove2me | solution 1 for section5_window_precision_bounds
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-11-26T19:06:47.095085+00:00
-- url     : https://prove2.me/submissions/282b72ec-01cf-4e14-b37e-8406ec8b7425

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_6b.hex_66.Def_QuantumLTF_Membership_Supplement_band1D53
import Definitions.hex_c8.hex_04.Def_QuantumLTF_Membership_Supplement_bandKet
import Definitions.hex_0c.hex_22.Def_QuantumLTF_Membership_Supplement_bandWeight
import Definitions.hex_d2.hex_05.Def_QuantumLTF_Membership_Supplement_bitonicTrace54
import Definitions.hex_7c.hex_03.Def_QuantumLTF_Membership_Supplement_hermCoeff
import Definitions.hex_c2.hex_8b.Def_QuantumLTF_Membership_Supplement_lcgSym54ArithV2
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_9f.hex_3c.Def_QuantumLTF_Membership_disagree
import Definitions.hex_ef.hex_a0.Def_QuantumLTF_Membership_flatReg
import Definitions.hex_94.hex_b3.Def_QuantumLTF_Membership_fpVal
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_2c.hex_49.Def_QuantumLTF_Membership_ltf
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_84.hex_c8.Def_Section5Verified_Section5BoundedWindow
import Mathlib
set_option autoImplicit false
open QAlgorithms QuantumLTF.Example QuantumLTF.Membership
theorem solution (n : ℕ) (hn : 1 ≤ n) :
    65536*(n:ℝ) ≤ (2:ℝ)^(section5_window_precision n) ∧
      (2:ℝ)^(section5_window_precision n) < 131072*n ∧
      section5_window_precision n ≤ n+16 := by
  have hN : 1 < 65536*n := by omega
  have hB := Nat.clog_pos (by norm_num : 1 < (2:ℕ)) hN
  have hlo := Nat.le_pow_clog (by norm_num : 1 < (2:ℕ)) (65536*n)
  have hpred := Nat.pow_pred_clog_lt_self (by norm_num : 1 < (2:ℕ)) hN
  have hupper : 2^(Nat.clog 2 (65536*n)) < 131072*n := by
    have hp : 2^(Nat.clog 2 (65536*n))=2^(Nat.clog 2 (65536*n)).pred*2 := by
      calc
        _ = 2^((Nat.clog 2 (65536*n)).pred+1) := congrArg (fun k => (2:ℕ)^k)
          (by simpa only [Nat.succ_eq_add_one] using (Nat.succ_pred_eq_of_pos hB).symm)
        _ = _ := pow_succ _ _
    rw [hp]
    omega
  refine ⟨by exact_mod_cast hlo,by exact_mod_cast hupper,?_⟩
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  norm_num
  nlinarith [Nat.lt_two_pow_self (n:=n)]
