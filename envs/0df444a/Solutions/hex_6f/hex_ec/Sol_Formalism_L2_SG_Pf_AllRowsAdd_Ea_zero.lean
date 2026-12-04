-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsAdd.Ea_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:36:15.716858+00:00
-- url     : https://prove2.me/submissions/717277ec-ec2f-44ca-8ff6-0f5e6e237c39

import Mathlib
import Definitions.hex_b8.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsEtAlg
import Definitions.hex_c5.hex_74.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RhoSurjPf
import Definitions.hex_c5.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsTr
import Definitions.hex_79.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowsGoodRed
import Definitions.hex_bf.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRedKer
import Definitions.hex_51.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRMul
import Definitions.hex_60.hex_5e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsAdd
import Theorems.hex_3a.hex_bf.Thm_Formalism_L2_SG_Pf_AllRowsES_Ea_coeff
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
open MonoidAlgebra MeasureTheory
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsAdd
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsGA
  Formalism.L2.SG.Pf.AllRowsFin Formalism.L2.SG.Pf.AllRowsRhoX Formalism.L2.SG.Pf.AllRowsES Formalism.L2.SG.Pf.AllRowsTr
  Formalism.L2.SG.Pf.AllRowsEtAlg
variable {D : D7}
namespace Formalism.L2.SG.Pf.AllRowsAdd
theorem _root_.solution (a : CV D) (h : tupOf a ∉ labT (D := D)) : Ea a = 0 := by
  classical
  have : ∀ k, NeZero (D.host.g k) := fun k => ⟨(D.host.g_prime k).ne_zero⟩
  have : ∃ kv : (Σ k : Fin 2, D.nd.PlG k), ¬ IsLabel D kv.1 (Formalism.CyclotomicNorms.monicOf (a kv)) := by
    by_contra hc
    push Not at hc
    apply h
    unfold labT
    refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩, fun k v => hc ⟨k, v⟩⟩
  obtain ⟨kv, hkv⟩ := this
  have h0 : D.ntypes.eSer kv.1 (Formalism.CyclotomicNorms.monicOf (a kv)) = 0 := D.ntypes.eSer_zero _ _ hkv
  apply MonoidAlgebra.ext; ext γ
  rw [Ea_coeff, Finset.prod_eq_zero (Finset.mem_univ kv) (by rw [h0]; rfl)]
  rfl
end Formalism.L2.SG.Pf.AllRowsAdd
