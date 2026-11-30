-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic.stepPair_of_fwd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:53:33.699458+00:00
-- url     : https://prove2.me/submissions/6461b419-d44b-493c-97c8-88a39235b193

import Definitions.hex_9b.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_AssembleG
import Definitions.hex_8d.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_ThetaPMem
import Definitions.hex_31.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_AlgTop
import Definitions.hex_6e.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_AssembleL
import Theorems.hex_89.hex_66.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_card_of_constr
import Theorems.hex_f3.hex_de.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_bwd0
import Theorems.hex_21.hex_d1.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_kap_mul_det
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
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic
theorem _root_.solution (hf : FwdEx) : StepPair := by
  intro E _ O cj hcj hO r T T' hT hT' hcT hcT' Z₁ Z₂ hu₁ hu₂ hs₁ hs₂ hg₁ hg₂
  obtain ⟨t, rfl⟩ : ∃ t : O, (t : E) = T := ⟨⟨T, hT⟩, rfl⟩
  obtain ⟨t', rfl⟩ : ∃ t' : O, (t' : E) = T' := ⟨⟨T', hT'⟩, rfl⟩
  have hκ₁ : (Z₁.map O.subtype)⁻¹ (Fin.last r) (Fin.last r) = 0 :=
    hu₁.mul_left_eq_zero.mp ((kap_mul_det O Z₁ hu₁).trans hs₁)
  have hκ₂ : (Z₂.map O.subtype)⁻¹ (Fin.last r) (Fin.last r) = 0 :=
    hu₂.mul_left_eq_zero.mp ((kap_mul_det O Z₂ hu₂).trans hs₂)
  have hk : kap O Z₂ = kap O Z₁ := hκ₂.trans hκ₁.symm
  have hη : EtaNZD O cj Z₂ (t : E) (t' : E) := fun u hu => eta_nzd O cj hcj Z₂ hu₂ _ _ hg₂ u hu
  exact card_of_constr O cj hO t t' Z₁ Z₂ hu₁ hu₂ hη
    (hf E O cj hcj hO r t t' hcT hcT' Z₁ Z₂ hu₁ hu₂ hk hg₁ hg₂)
    (bwd0 O cj hcj hO t t' hcT hcT' hu₁ hu₂ hκ₁ hκ₂ hg₁ hg₂)
end Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic
