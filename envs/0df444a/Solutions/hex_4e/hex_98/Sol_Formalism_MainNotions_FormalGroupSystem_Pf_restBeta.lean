-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.restBeta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:12:16.646083+00:00
-- url     : https://prove2.me/submissions/037b096c-13f4-440e-9ae9-254ff434ee35

import Definitions.hex_4c.hex_0f.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_BiadditiveFirstVariable
import Definitions.hex_bb.hex_3f.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_BiadditiveSecondVariable
import Theorems.hex_32.hex_63.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_betaHyp
import Theorems.hex_db.hex_65.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_unrOK
import Theorems.hex_09.hex_ce.Thm_Formalism_FG_witt_teichmuller_root
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d1.hex_31.Thm_Formalism_InvariantFactorPaths_G7_Top_betaIsG
import Theorems.hex_56.hex_74.Thm_Formalism_InvariantFactorPaths_G7_Top_lawExists
import Theorems.hex_09.hex_40.Thm_Formalism_InvariantFactorPaths_G7_WModel_complete
import Theorems.hex_78.hex_90.Thm_Formalism_InvariantFactorPaths_G7_WModel_sig_coe
import Theorems.hex_39.hex_f1.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_integralExp_of_equiv
import Theorems.hex_b8.hex_78.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_norm_le_one_iff
import Theorems.hex_bb.hex_dd.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_norm_p
import Theorems.hex_66.hex_3c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_sigK_eq
import Theorems.hex_3b.hex_ac.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_ultra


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
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF Gser IsLawOfLog cob at1 in3 d1 swap2 DivAB BetaHyp UnrOK)
attribute [local instance] Formalism.InvariantFactorPaths.G7.WModel.nf sx_charZero
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (p : ℕ) [hp : Fact p.Prime] : RestBeta p := by
  intro h5 _ be hbe
  have := sx_ultra p
  have := Formalism.InvariantFactorPaths.G7.WModel.complete p
  obtain ⟨F, hF⟩ := (Formalism.InvariantFactorPaths.G7.Top.lawExists (K0 p) p hp.out (sx_norm_p p)).1
  obtain ⟨ζ0, hζ0⟩ := Formalism.FG.witt_teichmuller_root p 2 (by norm_num)
  obtain ⟨c, hc, hcc, hS⟩ := Formalism.InvariantFactorPaths.G7.Top.betaIsG (K0 p) p (sigK p).toRingHom (sx_unrOK (by omega))
    ⟨wK p ζ0, hζ0.map_of_injective (IsFractionRing.injective (WW p) (K0 p))⟩ F hF (inParam p be) (sx_betaHyp hF hbe)
  obtain ⟨w, rfl⟩ := (sx_norm_le_one_iff p c).1 hc
  have hs : ∀ x : WW p, (sigK p).toRingHom (algebraMap (WW p) (K0 p) x) = algebraMap (WW p) (K0 p) (sigW p x) := by
    intro x
    rw [sx_sigK_eq, Formalism.InvariantFactorPaths.G7.WModel.sig_coe]
    rfl
  rw [hs] at hS hcc
  rw [hs] at hcc
  refine ⟨w, IsFractionRing.injective (WW p) (K0 p) hcc, ?_⟩
  exact integralExp_of_equiv p hS
end Formalism.MainNotions.FormalGroupSystem.Pf
