-- Prove2me | solution 1 for PositivityTheory.jumpWindows.GoodInverseDenseRange.goodInv_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:36:45.055197+00:00
-- url     : https://prove2.me/submissions/d7c7a97d-aa02-4128-ad41-f1ec270142db

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_45.hex_16.Def_GroundTheory_GlobalFields_Adele_WeakApprox
import Definitions.hex_b4.hex_6f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_GoodInverseDenseRange
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.GoodInverseDenseRange
namespace PositivityTheory.jumpWindows.GoodInverseDenseRange
theorem _root_.solution {A C : Type} [CommRing A] [TopologicalSpace A] [CommRing C] [TopologicalSpace C]
    (hA : GoodInv A) (hC : GoodInv C) : GoodInv (A × C) := by
  have hU : {x : A × C | IsUnit x} = Prod.fst ⁻¹' {y | IsUnit y} ∩ Prod.snd ⁻¹' {y | IsUnit y} := by
    ext x; exact Prod.isUnit_iff
  have hO : IsOpen {x : A × C | IsUnit x} := by
    rw [hU]; exact (hA.1.preimage continuous_fst).inter (hC.1.preimage continuous_snd)
  refine ⟨hO, fun x hx => ?_⟩
  have hx' := Prod.isUnit_iff.1 hx
  have hc : ContinuousAt (fun y : A × C => (Ring.inverse y.1, Ring.inverse y.2)) x :=
    ((hA.2 _ hx'.1).comp continuousAt_fst).prodMk ((hC.2 _ hx'.2).comp continuousAt_snd)
  refine hc.congr ?_
  filter_upwards [hO.mem_nhds hx] with y hy
  have hy' := Prod.isUnit_iff.1 hy
  have h1 : y * (Ring.inverse y.1, Ring.inverse y.2) = 1 :=
    Prod.ext (Ring.mul_inverse_cancel _ hy'.1) (Ring.mul_inverse_cancel _ hy'.2)
  calc (Ring.inverse y.1, Ring.inverse y.2) = (Ring.inverse y * y) * (Ring.inverse y.1, Ring.inverse y.2) := by
        rw [Ring.inverse_mul_cancel _ hy, one_mul]
    _ = Ring.inverse y := by rw [mul_assoc, h1, mul_one]
end PositivityTheory.jumpWindows.GoodInverseDenseRange
