-- Prove2me | solution 1 for GlobalTheory.HatNF.TaylorMinus.dg_Ahatv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:25:35.853214+00:00
-- url     : https://prove2.me/submissions/d8475854-ba98-48f8-97d3-f95f8f10b3b8

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_bd.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MinusHatsTaylorCoeffLeibnizRule
import Theorems.hex_b3.hex_63.Thm_GlobalTheory_HatNF_TaylorMinus_Dg_mono
import Theorems.hex_15.hex_bd.Thm_GlobalTheory_HatNF_TaylorMinus_Dg_mul
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_HatNF_TaylorMinus_dg_const
import Theorems.hex_ae.hex_20.Thm_GlobalTheory_HatNF_TaylorMinus_comm_cb
import Theorems.hex_20.hex_e1.Thm_GlobalTheory_HatNF_TaylorMinus_comm_prod
import Theorems.hex_ac.hex_e8.Thm_GlobalTheory_HatNF_TaylorMinus_dg_Tvprod
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.TaylorMinus
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ}
variable {L : LevelData A r} {Y : ℂ}
namespace GlobalTheory.HatNF.TaylorMinus
theorem _root_.solution : Dg L Y (r + 1) L.Ahatv := by
  have hc : Dg L Y 0 (fun _ => L.Drb) := dg_const _ fun m hm q => comm_prod fun l => comm_cb hm q l
  exact (hc.mul (dg_Tvprod 0 0)).mono (by omega)
end GlobalTheory.HatNF.TaylorMinus
