-- Prove2me | solution 2 for GlobalTheory.ThK.Dbl.locMeas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:28:48.279874+00:00
-- url     : https://prove2.me/submissions/eaf931f7-9f73-4b06-ad08-008424f5e0b8

import Definitions.hex_8d.hex_ed.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerProd
import Definitions.hex_b6.hex_ab.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocMeas
import Theorems.hex_f3.hex_1d.Thm_GlobalTheory_ThK_Dbl_Euler_isOpen_int
import Theorems.hex_33.hex_e3.Thm_GlobalTheory_ThK_Dbl_Euler_isCompact_int
import Theorems.hex_9b.hex_13.Thm_GlobalTheory_SplitWeil_Model_isCompact_int
import Theorems.hex_88.hex_5c.Thm_GlobalTheory_SplitWeil_Model_isOpen_int
import Theorems.hex_72.hex_24.Thm_GlobalTheory_SplitWeil_isCompact_int
import Theorems.hex_bb.hex_ba.Thm_GlobalTheory_SplitWeil_isOpen_int
import Theorems.hex_0d.hex_da.Thm_GlobalTheory_ThK_Dbl_Euler_lcsc_loc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Euler
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {Y : Spc F E n} {v : Pl F}
namespace GlobalTheory.ThK.Dbl.Euler
namespace _root_.GlobalTheory.ThK.Dbl
theorem _root_.solution : LocMeas := by
  intro F E _ _ _ _ _ σ B n Y r s _ hY v
  obtain ⟨b1, b2⟩ := lcsc_loc (σ := σ) (Y := Y) v
  let K : TopologicalSpace.PositiveCompacts (locGrp σ Y v) := ⟨⟨_, isCompact_int hY.lat v⟩, 1, mem_interior_iff_mem_nhds.2
    (((isOpen_int hY.lat v).preimage continuous_subtype_val).mem_nhds (intGrp σ Y v).one_mem)⟩
  exact ⟨Measure.haarMeasure K, inferInstance, Measure.haarMeasure_self⟩
end _root_.GlobalTheory.ThK.Dbl
end GlobalTheory.ThK.Dbl.Euler
