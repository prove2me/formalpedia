-- Prove2me | solution 1 for GlobalTheory.PolFan.TameZ.exists_tame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:31:10.223082+00:00
-- url     : https://prove2.me/submissions/52791b9a-6aef-48f0-a49e-4ba80f5e1c2a

import Mathlib
import Definitions.hex_82.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelAtOfKnownTheorem
import Definitions.hex_27.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFanExtensionConeTransfer
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTamePolyhedralFan
import Theorems.hex_ee.hex_6f.Thm_GlobalTheory_PolFan_TameZ_cutFun_homog
import Theorems.hex_2d.hex_55.Thm_GlobalTheory_PolFan_TameZ_cutFun_nonneg
import Theorems.hex_76.hex_d7.Thm_GlobalTheory_PolFan_TameZ_evalR_cutFun
import Theorems.hex_5c.hex_14.Thm_GlobalTheory_PolFan_TameZ_isPolFanOn_of_agree
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.SiegLoc
noncomputable section
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.TameZ
variable {g n m : ℕ}
variable {φ : InvFun ℤ}
namespace GlobalTheory.PolFan.TameZ
theorem _root_.solution : ∀ (g : ℕ) (φ : InvFun ℤ), IsPolFan id g φ →
    ∃ φs : InvFun ℤ, IsPolFan id g φs ∧ IsTame φs ∧ AgreesPsd g φs φ := by
  intro g φ hpol
  refine ⟨cutFun g φ, fun X _ i _ _ hX => ?_, ⟨cutFun_homog hpol, cutFun_nonneg hpol⟩,
    fun X _ _ _ hX B hB => evalR_cutFun hX hB⟩
  obtain rfl : i = AddCommGroup.toIntModule X := Subsingleton.elim _ _
  exact isPolFanOn_of_agree (fun B hB => evalR_cutFun hX hB) (hpol X hX)
end GlobalTheory.PolFan.TameZ
