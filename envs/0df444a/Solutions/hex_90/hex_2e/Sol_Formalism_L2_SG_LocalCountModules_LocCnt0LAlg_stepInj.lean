-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.LocCnt0LAlg.stepInj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:40:26.078202+00:00
-- url     : https://prove2.me/submissions/d22c9e1d-0942-4641-b4f3-0dd095f4fd7b

import Definitions.hex_2c.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_AlgDefs
import Definitions.hex_3a.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_AlgInj
import Theorems.hex_67.hex_2d.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_bRaw_sub_right
import Theorems.hex_f3.hex_28.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_lamS_sub
import Theorems.hex_e5.hex_59.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_mk_eq_zero_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
theorem _root_.solution : StepInj := by
  intro E _ O cj hcj hO r Z₁ Z₂ hu₁ hu₂ p q hpq
  obtain ⟨⟨γ, γs⟩, hp⟩ := p
  obtain ⟨⟨γ', γs'⟩, hq⟩ := q
  have h1 : γ = γ' := congrArg (fun x : IsoMbe Z₁ Z₂ => x.1) hpq
  subst h1
  have hs : γs = γs' := by
    apply LinearEquiv.ext
    intro ms
    obtain ⟨y', rfl⟩ := Submodule.Quotient.mk_surjective _ ms
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (γs (Submodule.Quotient.mk y'))
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (γs' (Submodule.Quotient.mk y'))
    rw [← ha, ← hc, ← sub_eq_zero, ← Submodule.Quotient.mk_sub]
    apply mk_eq_zero_of O cj hcj hO Z₂ hu₂
    · intro y
      obtain ⟨y₁, hy₁⟩ := Submodule.Quotient.mk_surjective _ (γ.symm (Submodule.Quotient.mk y))
      have e1 : γ (Submodule.Quotient.mk y₁) = Submodule.Quotient.mk y := by
        rw [hy₁]; exact γ.apply_symm_apply _
      have A := hp.2.2 y₁ y' y a e1 ha.symm
      have B := hq.2.2 y₁ y' y c e1 hc.symm
      have := O.sub_mem A B
      rw [sub_sub_sub_cancel_right] at this
      rw [bRaw_sub_right]
      exact this
    · rw [lamS_sub, hp.2.1 y' a ha.symm, hq.2.1 y' c hc.symm, sub_self]
  subst hs
  rfl
end Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
