-- Prove2me | solution 1 for GlobalTheory.ThetaDecay.evI_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:40:29.395006+00:00
-- url     : https://prove2.me/submissions/e2b08f95-025f-489c-9632-0ea3d510d63a

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DHRealAdSmul
import Definitions.hex_f0.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchAt
import Definitions.hex_ec.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormArchLeSupInfinite
import Theorems.hex_0c.hex_a4.Thm_GlobalTheory_ThetaDecay_archAt_eq_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDecay
open scoped TensorProduct NNReal Matrix
open scoped Classical
open GlobalTheory GlobalTheory.ThetaDecay
namespace GlobalTheory.ThetaDecay
theorem _root_.solution (F : Type) [Field F] [NumberField F] (a : AF F) (v : {w : InfinitePlace F // w.IsReal}) :
    ((evI F a).1 v : ℂ) = archAt F v.1 a := by
  rw [archAt_eq_ext, evI, InfiniteAdeleRing.ringEquiv_mixedSpace_apply,
    InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply]
end GlobalTheory.ThetaDecay
