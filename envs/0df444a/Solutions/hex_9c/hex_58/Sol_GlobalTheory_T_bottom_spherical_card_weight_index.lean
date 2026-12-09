-- Prove2me | solution 1 for GlobalTheory.T.bottom_spherical_card_weight_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T00:01:19.125359+00:00
-- url     : https://prove2.me/submissions/59345ee0-e3e3-4163-a5ad-f14a41edd5ef

import Mathlib
import Definitions.hex_67.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BottomSphericalCardWeightIndex
import Definitions.hex_cb.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsOpenKerUnramMulTame
import Definitions.hex_10.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BottomSphericalCardWeightIndexStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_0b.hex_97.Thm_GlobalTheory_QTw_QExt_bottom_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl GlobalTheory.QTw ValuativeRel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (c : Comm D) (v : VCom c) (B : GlobalTheory.Fam.Base c) (PP : Formalism.L2.DIV.Pl D.host.E) (G : QGeo v B PP) (χ : ℕ → (AE D)ˣ →* Circle) (E : QExt G χ), Fintype.card (E.Ch 0) = 1 ∧ (∀ α, E.wt 0 α = 1) ∧ E.idx 0 = 1 ∧ ∀ j, j ≤ G.s + 1 + 1 → E.idx j ≠ 0 := by
  first | exact @GlobalTheory.QTw.QExt.bottom_one | exact GlobalTheory.QTw.QExt.bottom_one | (intros; apply GlobalTheory.QTw.QExt.bottom_one <;> assumption)
end _root_.GlobalTheory.T
