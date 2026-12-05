-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Euler.isClosed_int
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:35:57.503726+00:00
-- url     : https://prove2.me/submissions/d487e0cd-f754-425f-9355-c265b51e49f2

import Definitions.hex_15.hex_74.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HodgeTateFromSandwich
import Definitions.hex_62.hex_38.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FdEqZero
import Definitions.hex_7c.hex_c5.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerA
import Definitions.hex_e3.hex_0f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerB
import Definitions.hex_8d.hex_ed.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerProd
import Theorems.hex_8f.hex_1c.Thm_GlobalTheory_ThK_Dbl_Euler_cont_mat
import Theorems.hex_58.hex_63.Thm_GlobalTheory_ThK_Dbl_Euler_isClosed_latHat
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
theorem solution (hL : Y.L.IsLattice E) (v : Pl F) : IsClosed {g : UA σ Y.J | IntAt v g} := by
  have : IsTopologicalRing (AE F E) := IsModuleTopology.isTopologicalRing (AF F) _
  simp only [IntAt, Set.setOf_forall]
  exact isClosed_iInter fun z => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    ((isClosed_latHat hL).preimage (cont_mat.matrix_mulVec continuous_const)).inter
      ((isClosed_latHat hL).preimage ((cont_mat.comp continuous_inv).matrix_mulVec continuous_const))
