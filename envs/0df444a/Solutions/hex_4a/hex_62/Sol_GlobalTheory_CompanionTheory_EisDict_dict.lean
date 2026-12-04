-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisDict.dict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:55:00.922345+00:00
-- url     : https://prove2.me/submissions/73e024f4-81f5-47c7-8443-2fa09b75151f

import Mathlib
import Definitions.hex_a5.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_DictInf
import Definitions.hex_7a.hex_b1.Def_Development_WeilBound_ThetaLifts_SmallCones_TateAbs
import Definitions.hex_8a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGlobalDictionary
import Theorems.hex_a5.hex_31.Thm_GlobalTheory_CompanionTheory_EisDict_sec_finPart
import Theorems.hex_4f.hex_c6.Thm_GlobalTheory_CompanionTheory_EisDict_finPart_finOne_smul
import Theorems.hex_14.hex_b5.Thm_GlobalTheory_CompanionTheory_EisDict_sec_mem
import Theorems.hex_d3.hex_76.Thm_GlobalTheory_CompanionTheory_EisDict_finPart_mem
import Theorems.hex_04.hex_b8.Thm_GlobalTheory_CompanionTheory_EisDict_mem_intAd_iff
import Theorems.hex_00.hex_18.Thm_GroundTheory_BlockD_ThmBHecke_adeleEquiv_incA
import Theorems.hex_4f.hex_c5.Thm_GroundTheory_BlockD_ThmBHecke_continuous_adeleEquiv
import Theorems.hex_aa.hex_e3.Thm_GroundTheory_BlockD_ThmBHecke_continuous_adeleEquiv_symm
import Theorems.hex_c1.hex_b7.Thm_PositivityTheory_ThKCT_Tate_absE_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisDict
open scoped TensorProduct NNReal Matrix NumberField.AdeleRing
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
open PositivityTheory.RgEis
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.EisDict
theorem _root_.solution : Dict := by
  intro F E _ _ _ _ _
  refine ⟨GroundTheory.BlockD.ThmBHecke.continuous_adeleEquiv, GroundTheory.BlockD.ThmBHecke.continuous_adeleEquiv_symm,
    GroundTheory.BlockD.ThmBHecke.adeleEquiv_incA, fun z => ?_, fun x => ?_⟩
  · rw [mem_intAd_iff]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← sec_finPart]
      exact sec_mem h
    · rw [← finPart_finOne_smul]
      exact finPart_mem h
  · exact (PositivityTheory.ThKCT.Tate.absE_eq x).symm
end GlobalTheory.CompanionTheory.EisDict
