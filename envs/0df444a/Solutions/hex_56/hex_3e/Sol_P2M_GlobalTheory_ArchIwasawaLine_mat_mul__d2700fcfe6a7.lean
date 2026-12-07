-- Prove2me | solution 1 for P2M_GlobalTheory_ArchIwasawaLine_mat_mul__d2700fcfe6a7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:49:41.968933+00:00
-- url     : https://prove2.me/submissions/7fdde68b-f6b2-454d-9eff-762d4a0ae529

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_2f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealPlaceComponentAdeleConjugationEqComplexConj
import Definitions.hex_f8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxAdaptedPlaneEvaluation
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
import Definitions.hex_14.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicColumnsRingIsoComplex
import Definitions.hex_20.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueArchimedeanMatrixAdeleExtensionOfCom
import Definitions.hex_e1.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAtOfPiInf
import Definitions.hex_9a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAtEvIPiInfEq
import Definitions.hex_28.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianIsotropicVectorCartanStatement
import Definitions.hex_4c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanUnitaryApproximationStatement
import Definitions.hex_02.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleWithArchimedeanComponentsStatement
import Definitions.hex_53.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompInfiniteIsotropic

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ArchIwasawaLine
namespace GlobalTheory.ArchIwasawaLine
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
    {J : Matrix (Fin n) (Fin n) E} (g h : UA σ J) : mat (g * h) = mat g * mat h := rfl
end GlobalTheory.ArchIwasawaLine
