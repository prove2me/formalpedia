-- Prove2me | solution 1 for GeneralPieces.GenF.entry_false
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T23:05:27.32608+00:00
-- url     : https://prove2.me/submissions/322b10c9-feb3-4a68-957c-297f6f7eed6a

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_a6.hex_ac.Def_GeneralPieces_GenF_Defs
import Definitions.hex_2c.hex_11.Def_GeneralPieces_GenF_Exp
import Definitions.hex_a5.hex_ec.Def_GeneralPieces_GenF_Kappa
import Theorems.hex_b6.hex_13.Thm_GeneralPieces_GenF_wtX_single
import Theorems.hex_8f.hex_68.Thm_GeneralPieces_GenF_eq_add_single
import Theorems.hex_82.hex_4b.Thm_GeneralPieces_GenF_kapS_eq_P
import Theorems.hex_3f.hex_7e.Thm_P2M_GeneralPieces_GenF_z0_zero__88981357d0e4
import Theorems.hex_3e.hex_c0.Thm_GeneralPieces_GenF_z0_at_zero
import Theorems.hex_19.hex_37.Thm_GeneralPieces_GenF_z0_of_pos
import Theorems.hex_f0.hex_a1.Thm_GeneralPieces_Series_cf_add
import Theorems.hex_5d.hex_db.Thm_GeneralPieces_Series_cf_neg
import Theorems.hex_c1.hex_de.Thm_GeneralPieces_Series_cf_smul
import Theorems.hex_3f.hex_52.Thm_GeneralPieces_Series_cf_sub
import Theorems.hex_50.hex_0d.Thm_GeneralPieces_Series_cf_zero
attribute [local simp] GeneralPieces.Series.cf_add
attribute [local simp] GeneralPieces.Series.cf_neg
attribute [local simp] GeneralPieces.Series.cf_smul
attribute [local simp] GeneralPieces.Series.cf_sub
attribute [local simp] GeneralPieces.Series.cf_zero



set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.GenF
open GeneralPieces.Series ClauseBound.Boson MvPowerSeries Finset
namespace GeneralPieces.GenF
theorem _root_.solution {α : X →₀ ℕ} (hα : α.degree = 2) {i i' : X} (hi : i ∈ α.support) (hi' : i' ∈ α.support) :
    sel false (fun p => sel false 0 (fun q => kapS p q) i') 0 i = algebraMap ℚ S (GamX i i') * epsP ^ wtX α := by
  rcases i with p | p
  · rcases i' with q | q
    · change z0 (fun p => z0 (0 : ℕ → S) q) p = algebraMap ℚ S (z0 (fun p => z0 (0 : ℕ → ℚ) q) p) * _
      simp only [z0_zero']
      rw [show (fun _ : ℕ => (0 : S)) = 0 from rfl, show (fun _ : ℕ => (0 : ℚ)) = 0 from rfl, z0_zero', z0_zero', map_zero, zero_mul]
    · change z0 (fun p => z0 (fun q => kapS p q) q) p = algebraMap ℚ S (z0 (fun p => z0 (fun q => (Gam p q : ℚ)) q) p) * _
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · rw [z0_at_zero, z0_at_zero, map_zero, zero_mul]
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · rw [z0_of_pos _ hp, z0_of_pos _ hp, z0_at_zero, z0_at_zero, map_zero, zero_mul]
      rw [z0_of_pos _ hp, z0_of_pos _ hp, z0_of_pos _ hq, z0_of_pos _ hq, kapS_eq_P hp hq, eq_add_single hα hi hi' (by simp), map_add, wtX_single,
        wtX_single, Algebra.smul_def]
      simp
  · change z0 (0 : ℕ → S) p = algebraMap ℚ S (z0 (0 : ℕ → ℚ) p) * _
    rw [z0_zero', z0_zero', map_zero, zero_mul]
end GeneralPieces.GenF
