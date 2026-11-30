-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.LocCnt0LAlg.pair_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:26:56.294676+00:00
-- url     : https://prove2.me/submissions/3c5c25ea-11f3-44f2-b299-11f6760c52b4

import Definitions.hex_b8.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_DetSmulMk
import Definitions.hex_d8.hex_0a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_LamSMulVec
import Theorems.hex_89.hex_10.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_bRaw_e
import Theorems.hex_02.hex_23.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_lamS_e
import Theorems.hex_67.hex_2d.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_bRaw_sub_right
import Theorems.hex_f3.hex_28.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_lamS_sub
import Theorems.hex_c1.hex_ca.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_lam_keep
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
variable (hcj : ∀ x, cj (cj x) = x) (hO : ∀ x ∈ O, cj x ∈ O)
variable {Z₁ Z₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) O}
include hcj
namespace Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
theorem _root_.solution (hu₁ : IsUnit (Z₁.map O.subtype).det) (hu₂ : IsUnit (Z₂.map O.subtype).det)
    (hκ₁ : (Z₁.map O.subtype)⁻¹ (Fin.last r) (Fin.last r) = 0)
    (hκ₂ : (Z₂.map O.subtype)⁻¹ (Fin.last r) (Fin.last r) = 0)
    (p : PairSet O cj hO Z₁ Z₂) : p.1.2 (eCl (cjT O cj hO Z₁)) = eCl (cjT O cj hO Z₂) := by
  obtain ⟨y₂', hy⟩ := Submodule.Quotient.mk_surjective _ (p.1.2 (eCl (cjT O cj hO Z₁)))
  rw [← hy, eCl, ← sub_eq_zero, ← Submodule.Quotient.mk_sub]
  apply mk_eq_zero_of O cj hcj hO Z₂ hu₂
  · intro y
    obtain ⟨y₁, hy₁⟩ := Submodule.Quotient.mk_surjective _ (p.1.1.symm (Submodule.Quotient.mk y))
    have e1 : p.1.1 (Submodule.Quotient.mk y₁) = Submodule.Quotient.mk y := by
      rw [hy₁]; exact p.1.1.apply_symm_apply _
    have A := p.2.2.2 y₁ (Pi.single (Fin.last r) 1) y y₂' e1 hy.symm
    rw [bRaw_e O cj Z₁, ← lam_keep O hu₁ hu₂ p.1.1.toLinearMap p.2.1.1 y₁ y e1] at A
    rw [bRaw_sub_right, bRaw_e]
    exact A
  · rw [lamS_sub, p.2.2.1 _ y₂' hy.symm, lamS_e O cj Z₁ hκ₁, lamS_e O cj Z₂ hκ₂, sub_zero]
end Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
