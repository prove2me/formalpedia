-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Box.DP_pure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:53:39.790468+00:00
-- url     : https://prove2.me/submissions/8d44e1ec-9118-4379-b069-da5549d94dab

import Mathlib
import Definitions.hex_93.hex_b2.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinA
import Definitions.hex_17.hex_fa.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinB
import Theorems.hex_6c.hex_f9.Thm_GlobalTheory_ThK_Dbl_Box_pt_self
import Theorems.hex_69.hex_0d.Thm_GlobalTheory_ThK_Dbl_Box_DP_pt
import Theorems.hex_d7.hex_9b.Thm_GlobalTheory_ThK_Dbl_Dense_pureA_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Box
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl.Dense
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {ψ : AddChar (AF F) ℂ}
namespace GlobalTheory.ThK.Dbl.Box
theorem _root_.solution (f : SInf F κ) (g : (κ → Af F) → ℂ) (a L) : DP a L (pureA F f g) = pureA F (dop a L f) g := by
  funext z
  rw [← pt_self z, DP_pt (f := g (fn z) • f) fun x => by rw [pureA_pt, mul_comm]; rfl, pureA_pt, mul_comm]
  exact congrArg (fun k : SInf F κ => k (nf z)) ((dopL a L).map_smul _ f)
end GlobalTheory.ThK.Dbl.Box
