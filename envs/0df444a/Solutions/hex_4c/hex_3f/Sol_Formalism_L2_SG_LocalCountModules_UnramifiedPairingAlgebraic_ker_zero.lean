-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic.ker_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:25:08.60825+00:00
-- url     : https://prove2.me/submissions/58ba58ed-50e1-4bd8-9161-50dfc2531d6d

import Definitions.hex_d8.hex_0a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_LamSMulVec
import Definitions.hex_ee.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_BRawHeadColsRight
import Definitions.hex_b0.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_LamSZero
import Theorems.hex_9b.hex_9a.Thm_P2M_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_lamL_e__5e5aa480de90
import Theorems.hex_3a.hex_fe.Thm_P2M_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_lamS_e__6389cf4d1e27
import Theorems.hex_8b.hex_50.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_lamS_smul
import Theorems.hex_65.hex_c0.Thm_Formalism_FourierDecayAlt_P_A5x3_mk_eq_zero
import Theorems.hex_1d.hex_6a.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_lamL_mulVec
import Theorems.hex_dc.hex_d3.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_lamS_mulVec
import Theorems.hex_f3.hex_28.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_lamS_sub
import Theorems.hex_d9.hex_1c.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_mem_relC_iff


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
variable (hO : ∀ x ∈ O, cj x ∈ O)
include hO
namespace Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic
theorem _root_.solution (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O) (hu : IsUnit (Z.map O.subtype).det) (t t' : O)
    (hη : EtaNZD O cj Z t t') (a a' : Fin (r + 1) → O)
    (h : (Submodule.Quotient.mk (Sum.elim a a') : (Ix r → O) ⧸ relC O cj (Z.map O.subtype) t t') = 0)
    (hl : lamL O Z a = 0) (hl' : lamS O cj Z a' = 0) :
    (Submodule.Quotient.mk a : MbMod Z) = 0 ∧ (Submodule.Quotient.mk a' : MbMod (cjT O cj hO Z)) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero, mem_relC_iff O cj hO Z t t'] at h
  obtain ⟨c₁, c₂, h₁, h₂⟩ := h
  have ha : a = Z.mulVec c₂ - (t * c₁ (Fin.last r)) • Pi.single (Fin.last r) 1 := h₁
  have ha' : a' = (cjT O cj hO Z).mulVec c₁ - (t' * c₂ (Fin.last r)) • Pi.single (Fin.last r) 1 := h₂
  have e1 : lamL O Z a = (c₂ (Fin.last r) : E) - (t : E) * (c₁ (Fin.last r) : E) * kap O Z := by
    rw [ha, map_sub, map_smul, lamL_mulVec O Z hu, lamL_e', Subring.smul_def, smul_eq_mul]
    push_cast; ring
  have e2 : lamS O cj Z a' = (c₁ (Fin.last r) : E) - (t' : E) * (c₂ (Fin.last r) : E) * cj (kap O Z) := by
    rw [ha', lamS_sub, lamS_smul, lamS_mulVec O cj Z hO hu, lamS_e']
    push_cast; ring
  rw [e1] at hl
  rw [e2] at hl'
  have h0 : (c₁ (Fin.last r) : E) = 0 := by
    apply hη
    linear_combination hl' + (t' : E) * cj (kap O Z) * hl
  have h0' : (c₂ (Fin.last r) : E) = 0 := by
    linear_combination hl + (t : E) * kap O Z * h0
  have z1 : c₁ (Fin.last r) = 0 := Subtype.ext h0
  have z2 : c₂ (Fin.last r) = 0 := Subtype.ext h0'
  constructor
  · rw [ha, z1, mul_zero, zero_smul, sub_zero, mk_mulVec, z2, zero_smul]
  · rw [ha', z2, mul_zero, zero_smul, sub_zero, mk_mulVec, z1, zero_smul]
end Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic
