-- Prove2me | solution 2 for P2M_GlobalTheory_HeckeLifts__sub_iSup_prop_eceab6240b9b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:43:21.428598+00:00
-- url     : https://prove2.me/submissions/66b43035-6f64-4c8c-89c7-70f2b2245b1b

import Mathlib
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodGeneric
import Definitions.hex_16.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeOpsIffHeckeLiftsAt
import Definitions.hex_1e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeThetaLiftTwistedModelIffUntwisted
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open Formalism.L2.Col
open scoped TensorProduct InnerProductSpace
open GlobalTheory GlobalTheory.HeckeLifts₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {s : Bool} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
namespace GlobalTheory.HeckeLifts₂
theorem _root_.solution {P : Prop} (V : P → Submodule ℂ E) : Tw.sub s (⨆ c, V c) = ⨆ c, Tw.sub s (V c) := by
  by_cases hP : P
  · rw [iSup_pos hP, iSup_pos hP]
  · rw [iSup_neg hP, iSup_neg hP]
    rfl
end GlobalTheory.HeckeLifts₂
