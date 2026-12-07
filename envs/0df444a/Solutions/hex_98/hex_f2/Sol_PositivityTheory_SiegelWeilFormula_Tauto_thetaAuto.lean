-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Tauto.thetaAuto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:06:53.799281+00:00
-- url     : https://prove2.me/submissions/9cfd2abb-06ed-4a77-8446-369ade019c58

import Definitions.hex_26.hex_d8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaAutomorphy_ExistsMeanAdm
import Definitions.hex_91.hex_48.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaAutomorphy_ThetaSumRationalInvariant
import Definitions.hex_f6.hex_e7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaAutomorphy_ThetaAutoAt
import Theorems.hex_7f.hex_4c.Thm_PositivityTheory_SiegelWeilFormula_Tauto_thetaAuto_at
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Tauto
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.Tauto
theorem _root_.solution (hS : GlobalTheory.Published.SiegelSetUnitary) (hP : TPar) (hT : TTheta) : ThetaAuto :=
  fun _ _ _ _ _ _ _ _ d => thetaAuto_at hS hP hT d
end PositivityTheory.SiegelWeilFormula.Tauto
