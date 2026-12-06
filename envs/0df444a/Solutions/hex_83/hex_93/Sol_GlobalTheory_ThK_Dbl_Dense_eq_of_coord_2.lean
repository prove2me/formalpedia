-- Prove2me | solution 2 for GlobalTheory.ThK.Dbl.Dense.eq_of_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:11:10.397006+00:00
-- url     : https://prove2.me/submissions/b1b01f4b-1d6f-4761-9f1b-90fbbf163c56

import Mathlib
import Definitions.hex_d3.hex_4f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SchToPol
import Definitions.hex_89.hex_90.Def_Development_WeilBound_ThetaLifts_LatticeBasics_DenseG
import Definitions.hex_fb.hex_89.Def_Development_WeilBound_ThetaLifts_LatticeBasics_DenseM
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_ec.hex_00.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsRealStructure
import Definitions.hex_80.hex_9f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsIsGauss
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_59.hex_45.Thm_GlobalTheory_ThK_Dbl_Dense_lift_evI


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.ThK.Dbl.Dense
open GlobalTheory.CompanionTheory.CMAdele
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
namespace GlobalTheory.ThK.Dbl.Dense
theorem _root_.solution (M : Model σ X W) {u v : Matrix (Fin n) (Fin d) (AE F E)} (hu : At (evI F) u) (hv : At (evI F) v)
    (h1 : (fun i => evI F ((M.co.e u).1 i)) = fun i => evI F ((M.co.e v).1 i))
    (h2 : (fun i => evI F ((M.co.e u).2 i)) = fun i => evI F ((M.co.e v).2 i)) : u = v := by
  have a : ∀ {u}, At (evI F) u → ∀ c : AF F, evI F c = 0 → c • M.co.e u = 0 := fun hu c hc => by
    rw [← map_smul, hu c hc, map_zero]
  refine M.co.e.injective (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · rw [← lift_evI (z := (M.co.e u).1 i) fun c hc => congrFun (congrArg Prod.fst (a hu c hc)) i,
      ← lift_evI (z := (M.co.e v).1 i) fun c hc => congrFun (congrArg Prod.fst (a hv c hc)) i, congrFun h1 i]
  · rw [← lift_evI (z := (M.co.e u).2 i) fun c hc => congrFun (congrArg Prod.snd (a hu c hc)) i,
      ← lift_evI (z := (M.co.e v).2 i) fun c hc => congrFun (congrArg Prod.snd (a hv c hc)) i, congrFun h2 i]
end GlobalTheory.ThK.Dbl.Dense
