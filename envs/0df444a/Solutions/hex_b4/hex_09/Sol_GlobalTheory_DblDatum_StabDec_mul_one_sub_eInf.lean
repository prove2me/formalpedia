-- Prove2me | solution 1 for GlobalTheory.DblDatum.StabDec.mul_one_sub_eInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:12:21.37492+00:00
-- url     : https://prove2.me/submissions/48814bd4-8f7e-41be-a848-e908251ad184

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_72.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxC
import Definitions.hex_91.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompMemOfIsStab
import Definitions.hex_42.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabiliserArchFiniteDecomposition
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_7c.hex_a0.Thm_GlobalTheory_ThK_evI_realAd_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
open GlobalTheory.DblDatum
open GlobalTheory.DblDatum
noncomputable section
open GlobalTheory GlobalTheory.DblDatum GlobalTheory.DblDatum.StabDec
open GlobalTheory.ThK.ConeEuler
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.DblDatum.StabDec
theorem _root_.solution {u : AF F} (hu : sndA F u = 0) : u * (1 - eInf F) = 0 := by
  have h1 : (eInf F).1 = 1 :=
    (InfiniteAdeleRing.ringEquiv_mixedSpace F).injective (by rw [map_one]; exact evI_realAd_one)
  refine Prod.ext ?_ ?_
  · change u.1 * (1 - (eInf F).1) = 0
    rw [h1, sub_self, mul_zero]
  · change u.2 * (1 - (eInf F).2) = 0
    rw [show u.2 = 0 from hu, zero_mul]
end GlobalTheory.DblDatum.StabDec
