-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.Ga_famOf
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T04:40:24.262485+00:00
-- url     : https://prove2.me/submissions/d183b7f8-efd0-4cf7-9922-0ffeb3bbcbe0

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_dd.hex_3a.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_gamma_rounding
import Theorems.hex_b6.hex_2e.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_plB_plF
import Theorems.hex_2e.hex_f8.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_tauZ_apply
import Theorems.hex_b8.hex_16.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_tauZ_nat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D)
variable (m : ℕ) (A : Mx D)
theorem solution (hm : D.R.m = m) (hτ : TauNat L) : (famOf L m A).Ga = L.Ga := by
  rw [gamma_rounding D L m A hm]
  have : ∑ w ∈ L.supp, 2 * SizeData₂.lwP w * (DV.ur D w (L.tau w) - (⌊DV.ur D w (L.tau w)⌋ : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro w _
    have h := tauZ_nat L hτ (plF D w)
    rw [tauZ_apply, plB_plF] at h
    rw [h]
    unfold DV.ur
    ring
  rw [this, add_zero]
