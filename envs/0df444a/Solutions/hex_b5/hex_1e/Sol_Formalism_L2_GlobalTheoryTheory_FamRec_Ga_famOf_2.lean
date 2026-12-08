-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.FamRec.Ga_famOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:00:47.280705+00:00
-- url     : https://prove2.me/submissions/309060d5-2d77-4a65-b86b-c2091727b81a

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_2e.hex_f8.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_tauZ_apply
import Theorems.hex_b8.hex_16.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_tauZ_nat
import Theorems.hex_dd.hex_3a.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_gamma_rounding
import Theorems.hex_b6.hex_2e.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_plB_plF
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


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
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (hm : D.R.m = m) (hτ : TauNat L) : (famOf L m A).Ga = L.Ga := by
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
end Formalism.L2.GlobalTheoryTheory.FamRec
