-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.HLatOps.of_form_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:40:42.21505+00:00
-- url     : https://prove2.me/submissions/347e156f-fdb3-4fa5-a1ef-bd5ce8e36c92

import Definitions.hex_55.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOps
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_db.hex_35.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsNsmulMem
import Definitions.hex_28.hex_fe.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TruncatedLatticeHolds
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Theorems.hex_b5.hex_c5.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_normAt_eq_sqrt
import Theorems.hex_44.hex_a1.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_sesq_eq_sum
import Theorems.hex_d6.hex_34.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_frameOf_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.HLatOps
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace Formalism.L2.GlobalTheoryTheory.HLatOps
theorem _root_.solution : OfFormSpec := by
  unfold OfFormSpec
  intro K V ι _ _ _ _ _ _ _ _ _ b L H hH hP
  have hF : ∀ v, IsUnit (frameOf (gramOf b (H v))).det ∧
      ((frameOf (gramOf b (H v)))⁻¹).conjTranspose * (frameOf (gramOf b (H v)))⁻¹ =
        gramOf b (H v) := fun v => frameOf_spec (hP v)
  have hmaj : ∀ v x y, majAt b (fun v => frameOf (gramOf b (H v))) v x y = H v x y := by
    intro v x y
    have e1 : majAt b (fun v => frameOf (gramOf b (H v))) v x y =
        ∑ i, ∑ j, starRingEnd ℂ (vecAt b v x i) *
          gramOf b (majAt b (fun v => frameOf (gramOf b (H v))) v) i j * vecAt b v y j :=
      sesq_eq_sum (isSesq_maj b _) b v x y
    have e2 : H v x y = ∑ i, ∑ j, starRingEnd ℂ (vecAt b v x i) * gramOf b (H v) i j *
        vecAt b v y j := sesq_eq_sum hH b v x y
    rw [e1, e2, gramOf_maj, (hF v).2]
  refine ⟨fun v => (hF v).1, hmaj, fun v x => ?_⟩
  rw [normAt_eq_sqrt]
  exact congrArg (fun t => Real.sqrt t.re) (hmaj v x x)
end Formalism.L2.GlobalTheoryTheory.HLatOps
