-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Mv.heisenberg_unitary_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:00:00.95941+00:00
-- url     : https://prove2.me/submissions/4bc15bf7-b757-498c-8535-90ab412bab72

import Definitions.hex_d6.hex_24.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_GenModelXi
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_b0.hex_f8.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_HeisenbergUnitaryHolds
import Theorems.hex_e8.hex_8b.Thm_Formalism_L2_PairingIndexBounds_Mv_altE_add_left
import Theorems.hex_b3.hex_9c.Thm_Formalism_L2_PairingIndexBounds_Mv_altE_add_right
import Theorems.hex_14.hex_37.Thm_Formalism_L2_PairingIndexBounds_Mv_opU_smul_fun
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_38.hex_a1.Thm_Formalism_L2_Th1_F_SemicharacterPairingLemmas_altE_add_left
import Theorems.hex_d4.hex_8d.Thm_Formalism_L2_Th1_F_opUComm
import Theorems.hex_5e.hex_12.Thm_Formalism_L2_Th1_H_Inv_altE_add_left
import Theorems.hex_e5.hex_ff.Thm_Formalism_L2_Th1_H_opUComm
import Theorems.hex_93.hex_4e.Thm_Formalism_L2_Th1_H_semiCharBasic
import Theorems.hex_ec.hex_3d.Thm_Formalism_L2_Th1_H_semiHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.Th1.H
namespace Formalism.L2.PairingIndexBounds.Mv
theorem _root_.solution : HeisU := by
  intro V _ _ H α A B hH hA hB
  have hA0 := (semiCharBasic V H hH A α hA).1
  refine ⟨⟨fun b a => Complex.exp_ne_zero _, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro b b' a
    simp only [cU, AddSubgroup.coe_add, altE_add_right, Complex.ofReal_add, ← Complex.exp_add]
    congr 1; ring
  · intro b a a'
    simp only [cU, AddSubgroup.coe_add, altE_add_left, Complex.ofReal_add, ← Complex.exp_add]
    congr 1; ring
  · ext F z
    simp only [wA, wU, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero, LinearMap.id_coe, id_eq, hA0, one_mul]
    exact ((opUComm V H hH F z).1)
  · intro a a'
    ext F z
    simp only [wA, wU, LinearMap.coe_mk, AddHom.coe_mk, AddSubgroup.coe_add, LinearMap.coe_comp, Function.comp_apply]
    exact (semiHom V H hH A α hA a a.2 a' a'.2 F z).symm
  · have hB0 := (semiCharBasic V H hH B α hB).1
    ext F z
    simp only [wB, wU, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero, LinearMap.id_coe, id_eq, hB0, one_mul]
    exact ((opUComm V H hH F z).1)
  · intro b b'
    ext F z
    simp only [wB, wU, LinearMap.coe_mk, AddHom.coe_mk, AddSubgroup.coe_add, LinearMap.coe_comp, Function.comp_apply]
    exact (semiHom V H hH B α hB b b.2 b' b'.2 F z).symm
  · intro a b
    ext F z
    simp only [wA, wB, wU, cU, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    rw [opU_smul_fun, opU_smul_fun, (opUComm V H hH F z).2 (a : V) (b : V)]
    ring
end Formalism.L2.PairingIndexBounds.Mv
