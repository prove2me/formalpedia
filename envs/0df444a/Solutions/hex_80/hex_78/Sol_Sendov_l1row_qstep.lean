-- Prove2me | solution 1 for Sendov.l1row_qstep
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T18:13:13.219791+00:00
-- url     : https://prove2.me/submissions/320e15c4-2636-4c20-a2e1-cd5d76ed461c

import Definitions.hex_da.hex_c3.Def_Sendov_FiniteRange_Pack
import Definitions.hex_e9.hex_ce.Def_Sendov_FiniteRange_Recurrence
import Definitions.hex_c8.hex_8b.Def_Sendov_FiniteRange_PackBridge
import Theorems.hex_07.hex_c8.Thm_Sendov_rowZ_nil
import Theorems.hex_de.hex_19.Thm_Sendov_rowZ_cons
import Theorems.hex_d7.hex_11.Thm_Sendov_rowZ_length
import Theorems.hex_af.hex_6b.Thm_Sendov_wsum_nil
import Theorems.hex_af.hex_e3.Thm_Sendov_wsum_cons
import Theorems.hex_fb.hex_e2.Thm_Sendov_l1_nil
import Theorems.hex_19.hex_63.Thm_Sendov_l1_cons
import Theorems.hex_e9.hex_a8.Thm_Sendov_l1row_nil
import Theorems.hex_0d.hex_06.Thm_Sendov_l1row_cons
import Theorems.hex_63.hex_fa.Thm_Sendov_l1row_radd
import Theorems.hex_93.hex_c7.Thm_Sendov_l1row_rscale
import Theorems.hex_57.hex_a6.Thm_Sendov_gg0_length
import Theorems.hex_f1.hex_57.Thm_Sendov_gg1_length
import Theorems.hex_a7.hex_c1.Thm_Sendov_gg2_length
import Theorems.hex_bb.hex_54.Thm_Sendov_npev_cons
import Theorems.hex_f8.hex_af.Thm_Sendov_npev_nil
import Theorems.hex_5a.hex_68.Thm_Sendov_pevZ_cons
import Theorems.hex_11.hex_cc.Thm_Sendov_pevZ_nil
import Theorems.hex_21.hex_34.Thm_Sendov_pev_cons
import Theorems.hex_12.hex_13.Thm_Sendov_pev_nil
import Theorems.hex_a6.hex_ef.Thm_Sendov_rev_cons
import Theorems.hex_0a.hex_90.Thm_Sendov_rev_nil
import Theorems.hex_3a.hex_b0.Thm_Sendov_unpackN_succ
import Theorems.hex_5f.hex_ae.Thm_Sendov_unpackN_zero
import Theorems.hex_f8.hex_7a.Thm_Sendov_unpackZ_succ
import Theorems.hex_81.hex_f4.Thm_Sendov_unpackZ_zero
attribute [local simp] Sendov.gg0_length
attribute [local simp] Sendov.gg1_length
attribute [local simp] Sendov.gg2_length
attribute [local simp] Sendov.npev_cons
attribute [local simp] Sendov.npev_nil
attribute [local simp] Sendov.pevZ_cons
attribute [local simp] Sendov.pevZ_nil
attribute [local simp] Sendov.pev_cons
attribute [local simp] Sendov.pev_nil
attribute [local simp] Sendov.rev_cons
attribute [local simp] Sendov.rev_nil
attribute [local simp] Sendov.unpackN_succ
attribute [local simp] Sendov.unpackN_zero
attribute [local simp] Sendov.unpackZ_succ
attribute [local simp] Sendov.unpackZ_zero


attribute [local simp] Sendov.rowZ_nil
attribute [local simp] Sendov.rowZ_cons
attribute [local simp] Sendov.rowZ_length
attribute [local simp] Sendov.wsum_nil
attribute [local simp] Sendov.wsum_cons
attribute [local simp] Sendov.l1_nil
attribute [local simp] Sendov.l1_cons
attribute [local simp] Sendov.l1row_nil
attribute [local simp] Sendov.l1row_cons

set_option autoImplicit false
open Sendov
namespace Sendov
theorem _root_.solution (g₀ g₁ g₂ : List ℤ) (r : List (List ℤ)) :
    l1row (qstep g₀ g₁ g₂ r) ≤ (l1 g₀ + l1 g₁ + l1 g₂) * l1row r := by
  have h0 := l1row_rscale g₀ r
  have h1 := l1row_rscale g₁ r
  have h2 := l1row_rscale g₂ r
  have e1 := l1row_radd (rscale g₀ r) (radd ([] :: rscale g₁ r) ([] :: [] :: rscale g₂ r))
  have e2 := l1row_radd ([] :: rscale g₁ r) ([] :: [] :: rscale g₂ r)
  simp only [qstep, l1row_cons, l1_nil] at *
  nlinarith [e1, e2, h0, h1, h2]
end Sendov
