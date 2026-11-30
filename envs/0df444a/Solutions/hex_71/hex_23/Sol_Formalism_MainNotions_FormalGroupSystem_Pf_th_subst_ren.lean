-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.th_subst_ren
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:29:32.3666+00:00
-- url     : https://prove2.me/submissions/ef943020-b5cc-4601-94a7-9233b690b605

import Definitions.hex_98.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_DworkExponentialRestrictions
import Definitions.hex_1f.hex_65.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ExpansionAllPlacesOfPlace
import Theorems.hex_db.hex_c9.Thm_Formalism_FG_SolveVAux_low_add
import Theorems.hex_04.hex_a6.Thm_Formalism_FG_SolveVAux_low_mono
import Theorems.hex_c4.hex_56.Thm_Formalism_FG_SolveVAux_low_mul
import Theorems.hex_70.hex_3c.Thm_Formalism_FG_SolveVAux_low_mul_sub
import Theorems.hex_07.hex_cf.Thm_Formalism_FG_SolveVAux_low_neg
import Theorems.hex_14.hex_21.Thm_Formalism_FG_SolveVAux_low_one_iff
import Theorems.hex_e4.hex_18.Thm_Formalism_FG_SolveVAux_low_pow
import Theorems.hex_45.hex_d9.Thm_Formalism_FG_SolveVAux_low_sub
import Theorems.hex_5d.hex_9b.Thm_Formalism_FG_SolveVAux_low_zero
import Theorems.hex_3c.hex_ba.Thm_Formalism_InvariantFactorPaths_G7_eq_of_low
import Theorems.hex_74.hex_11.Thm_Formalism_LT_InvIntP_low_zero
import Theorems.hex_8d.hex_ba.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_ren_hasSubst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lgF lamF Gser eq_of_low)
open Formalism.FG.SolveVAux (Low low_zero low_mono low_add low_sub low_neg low_mul low_pow low_one_iff low_mul_sub)
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {κ σ R : Type} [Finite κ] [CommRing R] (φ : κ → σ)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {τ : Type} {T : σ → MvPowerSeries τ R} (hT : MvPowerSeries.HasSubst T) (f : MvPowerSeries κ R) :
    MvPowerSeries.subst T (ren φ f) = MvPowerSeries.subst (fun k => T (φ k)) f := by
  unfold ren
  rw [MvPowerSeries.subst_comp_subst_apply (th_ren_hasSubst φ) hT f]
  congr 1
  funext k
  exact MvPowerSeries.subst_X hT (φ k)
end Formalism.MainNotions.FormalGroupSystem.Pf
