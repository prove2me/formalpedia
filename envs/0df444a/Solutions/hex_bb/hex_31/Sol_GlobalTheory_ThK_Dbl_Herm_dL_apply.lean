-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Herm.dL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:39:49.632352+00:00
-- url     : https://prove2.me/submissions/b88b8555-e063-4a9f-8313-52f7b6ecb6c5

import Definitions.hex_6f.hex_ba.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RankPolData
import Definitions.hex_80.hex_9f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsIsGauss
import Definitions.hex_1d.hex_d7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HermRank
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_e5.hex_63.Thm_GlobalTheory_ThK_Dbl_Dense_dOp_apply__e56318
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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix Cardinal Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.CompanionTheory.CMAdele Dense
open GlobalTheory.ThK.Dbl.Herm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
  {B : Base F E} {X : Spc F E n} {W : Spc F E d} {κ : Type} [Fintype κ]
namespace GlobalTheory.ThK.Dbl.Herm
theorem _root_.solution (p) (f : SInf F κ) (y) :
    dL p f y = fderiv ℝ f y p.1 + (-(2 * Real.pi * Complex.I)) * ((tr κ y p.2 : ℝ) : ℂ) * f y := dOp_apply _ _ _ _
end GlobalTheory.ThK.Dbl.Herm
