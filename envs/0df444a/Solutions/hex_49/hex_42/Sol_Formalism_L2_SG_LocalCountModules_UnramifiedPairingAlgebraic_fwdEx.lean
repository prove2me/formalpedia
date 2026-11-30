-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic.fwdEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:43:25.760447+00:00
-- url     : https://prove2.me/submissions/1a6d7958-410a-478f-8181-44900dca80f7

import Definitions.hex_4e.hex_88.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_ElimSplit
import Definitions.hex_5e.hex_71.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_FormCLR
import Definitions.hex_b5.hex_7f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_FwdEx
import Theorems.hex_b0.hex_db.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_fwd_B
import Theorems.hex_a5.hex_a4.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_gEquiv_spec
import Theorems.hex_36.hex_47.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_g_b
import Theorems.hex_62.hex_9a.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_g_e
import Theorems.hex_6d.hex_67.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_gsEquiv_spec
import Theorems.hex_fd.hex_e1.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_eta_nzd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon Formalism.L2.SG.LocalCountModules.LocCnt0LAlg Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic
namespace Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic
theorem _root_.solution : FwdEx := by
  intro E _ O cj hcj hO r t t' ht ht' Z₁ Z₂ hu₁ hu₂ hk hg₁ hg₂ θ hθ
  have hη₁ : EtaNZD O cj Z₁ (t : E) (t' : E) := eta_nzd O cj hcj Z₁ hu₁ _ _ hg₁
  have hη₂ : EtaNZD O cj Z₂ (t : E) (t' : E) := eta_nzd O cj hcj Z₂ hu₂ _ _ hg₂
  have hΓ := hθ.2.1
  have hΓ' := hθ.2.2
  have sL := fun m => gEquiv_spec O cj hO t t' Z₁ Z₂ θ hu₁ hu₂ hη₁ hη₂ hΓ' m
  have sR := fun m => gsEquiv_spec O cj hO t t' Z₁ Z₂ θ hu₁ hu₂ hη₁ hη₂ hΓ m
  refine ⟨⟨(gEquiv O cj hO t t' Z₁ Z₂ θ hu₁ hu₂ hη₁ hη₂ hΓ',
      gsEquiv O cj hO t t' Z₁ Z₂ θ hu₁ hu₂ hη₁ hη₂ hΓ),
      ⟨g_b O cj hO t t' Z₁ Z₂ θ hu₁ hu₂ hη₁ hη₂ hk hΓ hΓ',
        g_e O cj hO t t' Z₁ Z₂ θ hu₁ hu₂ hη₁ hη₂ hk hΓ hΓ'⟩, ?_, ?_⟩,
    fun m => (sL m).1, fun m => (sR m).1⟩
  · intro y' y₂' h
    have key := (sR (Submodule.Quotient.mk y')).2
    rw [h, lamSQ_mk, lamSQ_mk] at key
    exact key
  · intro y y' y₂ y₂' h h'
    exact fwd_B O cj hcj hO t t' ht ht' hu₁ hu₂ hk hg₁ hg₂ θ hθ
      (gEquiv O cj hO t t' Z₁ Z₂ θ hu₁ hu₂ hη₁ hη₂ hΓ').toLinearMap
      (gsEquiv O cj hO t t' Z₁ Z₂ θ hu₁ hu₂ hη₁ hη₂ hΓ).toLinearMap
      (fun m => (sL m).1) (fun m => (sR m).1) (fun m => (sL m).2) (fun m => (sR m).2)
      y y' y₂ y₂' h h'
end Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic
