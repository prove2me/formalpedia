-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Euler.isClosed_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:18:42.974979+00:00
-- url     : https://prove2.me/submissions/9b1b7df9-9fbe-4efb-8bd9-934c11f0eed7

import Definitions.hex_15.hex_74.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HodgeTateFromSandwich
import Definitions.hex_62.hex_38.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FdEqZero
import Definitions.hex_7c.hex_c5.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerA
import Definitions.hex_e3.hex_0f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerB
import Definitions.hex_8d.hex_ed.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerProd
import Theorems.hex_71.hex_a5.Thm_GlobalTheory_ThK_Dbl_Euler_lcsc_UA
import Theorems.hex_cd.hex_ff.Thm_GlobalTheory_ThK_Dbl_Euler_mem_loc
import Theorems.hex_1d.hex_64.Thm_GlobalTheory_ThK_Dbl_Euler_cont_prj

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
variable {Y : Spc F E n} {v : Pl F}
namespace GlobalTheory.ThK.Dbl.Euler
theorem _root_.solution : IsClosed (locGrp σ Y v : Set (UA σ Y.J)) := by
  have := (lcsc_UA σ Y.J).2.2
  rw [show (locGrp σ Y v : Set (UA σ Y.J)) = {g | prj v g = g} from Set.ext fun _ => mem_loc]
  exact isClosed_eq cont_prj continuous_id
end GlobalTheory.ThK.Dbl.Euler
