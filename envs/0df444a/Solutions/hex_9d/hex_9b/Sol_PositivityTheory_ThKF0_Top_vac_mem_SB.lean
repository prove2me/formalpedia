-- Prove2me | solution 1 for PositivityTheory.ThKF0.Top.vac_mem_SB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:59:20.348497+00:00
-- url     : https://prove2.me/submissions/427978be-0905-48bd-aa6a-ddf38b3d3aa9

import Definitions.hex_d2.hex_d4.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvChange
import Definitions.hex_eb.hex_92.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvStmt
import Definitions.hex_ac.hex_db.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ExistsAdaptedModelTwoPlanes
import Definitions.hex_e8.hex_c9.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EigenIntertwinerTwoPlanes
import Definitions.hex_4d.hex_06.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EigenIntertwinerSkewPlaneUnique
import Definitions.hex_68.hex_ad.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneHerm
import Definitions.hex_1b.hex_ac.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MapEqOfSmul
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory PositivityTheory.ThKF0
open PositivityTheory.ThKF0.Top
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.ThKF0.Top
theorem _root_.solution {B : Base F E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} (hM : M.IsGood B.ψ) (v : Pl F) :
    M.vac v ∈ SB _ :=
  (hM.vac v).1
end PositivityTheory.ThKF0.Top
