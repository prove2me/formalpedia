-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KWhit.th_haar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T19:11:55.59154+00:00
-- url     : https://prove2.me/submissions/d95b31a7-579b-4702-a7c9-701e5d99cc54

import Definitions.hex_a4.hex_12.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_ThInclRInjective
import Definitions.hex_07.hex_10.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_ThMSymmApply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_fc.hex_47.Thm_PositivityTheory_SiegelWeilFormula_KWhit_thE_cont
import Theorems.hex_80.hex_54.Thm_PositivityTheory_SiegelWeilFormula_KWhit_thE_symm_cont
import Theorems.hex_32.hex_9d.Thm_PositivityTheory_SiegelWeilFormula_KWhit_th_haar_map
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KWhit
open PositivityTheory.SiegelWeilFormula
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.KWhit
theorem _root_.solution (d : SD σ) {η : E} (hη : η ≠ 0) :
    HeckeCharacterZeroLocus.SiegelWeilU.IsHaarH F E σ d.m (Jd d η) (d.μ.map (thM d hη)) := by
  have := d.ok.haar
  exact th_haar_map d.μ (thE d hη) (thE_cont d hη) (thE_symm_cont d hη)
end PositivityTheory.SiegelWeilFormula.KWhit
