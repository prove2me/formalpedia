-- Prove2me | solution 1 for UpperTheory.V.Z.GSp4Splitting.Low.cone_pairs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:50:45.733425+00:00
-- url     : https://prove2.me/submissions/5b8b5d15-82f6-4013-a92e-c8f2ec98b86f

import Definitions.hex_f7.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ConeWeightsNotSecondType
import Definitions.hex_f3.hex_33.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_LiftCommEAt
import Definitions.hex_bd.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_LowTypeA
import Theorems.hex_0a.hex_df.Thm_UpperTheory_V_Z_GSp4Splitting_Low_cone_zero
import Theorems.hex_b8.hex_10.Thm_UpperTheory_V_Z_GSp4Splitting_Low_cone_root
import Theorems.hex_ff.hex_fd.Thm_UpperTheory_V_Z_GSp4Splitting_Low_cone_sum
import Theorems.hex_24.hex_2a.Thm_UpperTheory_V_Z_GSp4Splitting_Low_two_rho

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset PositivityTheory.RgBcC.RealD PositivityTheory.Rg.Cz
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.GSp4Splitting UpperTheory.V.Z.GSp4Splitting.Low
variable {n : ℕ}
namespace UpperTheory.V.Z.GSp4Splitting.Low
theorem _root_.solution {α : Type} (T : Finset α) (r : α → Fin n × Fin n) (hr : Set.InjOn r T) :
    Cone ((fun a : Fin n => ((n : ℝ) - 1) - 2 * (a : ℕ)) - ∑ k ∈ T, (ev (r k).1 - ev (r k).2)) := by
  rw [← sum_image (f := fun x : Fin n × Fin n => ev x.1 - ev x.2) hr, two_rho, ← univ_inter (T.image r),
    ← sum_ite_mem, ← sum_sub_distrib]
  refine cone_sum _ _ fun x _ => ?_
  split_ifs with h1 h2 h2
  · rw [sub_self]; exact cone_zero
  · rw [sub_zero]; exact cone_root h1
  · rw [zero_sub, neg_sub]
    rcases (not_lt.1 h1).lt_or_eq with h | h
    · exact cone_root h
    · rw [h, sub_self]; exact cone_zero
  · rw [sub_self]; exact cone_zero
end UpperTheory.V.Z.GSp4Splitting.Low
