-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ea_restSU_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:55:31.034136+00:00
-- url     : https://prove2.me/submissions/1774aa25-0e5e-4780-a5f4-be6ab0d76c29

import Definitions.hex_2b.hex_f9.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EntryAOneParity
import Definitions.hex_93.hex_f9.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AtPiEqRescale
import Definitions.hex_38.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaRestSExpV
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_60.hex_69.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_IntR_mul
import Theorems.hex_50.hex_bb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_ne_zero
import Theorems.hex_cc.hex_93.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ThZA_mul
import Theorems.hex_dc.hex_a5.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_atPi_mul
import Theorems.hex_e7.hex_24.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_hhA_const
import Theorems.hex_6d.hex_5c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_inClass_of_exp
import Theorems.hex_35.hex_3c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_piFact
import Theorems.hex_54.hex_16.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_restSIntA
import Theorems.hex_de.hex_ec.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_ne_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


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
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (X : Sys p) (Y : Pend X) (hE : ea_RestSExpV X) : ea_RestSU X Y := by
  intro hD hbe v j U hU K' _ _ _ _ R' vp hvp hRp hOc
  obtain ⟨u, hu, V, hV, heq⟩ := hE hD Y.be hbe j v Y.Kc K' vp hvp
  have heq' : atPi vp (MvPowerSeries.map (algebraMap Y.Kc K')
      (X.ThZA Y.Kc j (MvPowerSeries.map (algebraMap (K0 p) Y.Kc) (expS p (-Y.PhAt j v))))) =
      expK (-(MvPowerSeries.C (vp ^ (p + 1) / (p : K')) * X.hhA K' j v u)) * V := heq
  refine ⟨u, fun s => hRp (hu s), ?_⟩
  rw [ThZA_mul, map_mul, atPi_mul, heq', mul_assoc]
  have hW : IntR R' (atPi vp (MvPowerSeries.map (algebraMap Y.Kc K') (X.ThZA Y.Kc j U))) :=
    restSIntA (X := X) j Y.Kc Y.Oc U hU K' R' vp hvp hRp hOc
  have hVW := IntR_mul (fun n => hRp (hV n)) hW
  have hp0 : (p : K') ≠ 0 := by
    rw [← map_natCast (algebraMap (K0 p) K') p]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  exact inClass_of_exp hp0 (fun k => hRp (piFact (p := p) (vp := vp) (hvp := hvp) (k := k))) (X.hhA K' j v u) (hhA_const (X := X) K' j v u) hVW
end Formalism.MainNotions.FormalGroupSystem.Pf
