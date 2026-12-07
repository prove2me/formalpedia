-- Prove2me | solution 2 for GlobalTheory.SkewDetParity.val_sigma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:13:01.541948+00:00
-- url     : https://prove2.me/submissions/fd27bfbe-27b0-4605-9991-53f314d92c7a

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_be.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweDualityGL_c4f3064dc8a43034
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_56.hex_8a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ComplementaryThetaInert_f980e4d7288fd492
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_02.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationAlgHomEqOfInertPrimeStatement
import Definitions.hex_56.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationAlgebraMapEqOfInertPlaceStatement
import Definitions.hex_2a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseDifferentMaxValuationStatement
import Definitions.hex_a6.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalBasisAtPrimeOfIsLatticeStatement
import Definitions.hex_23.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerDenominatorNotMemOfValuationLeOneStatement
import Definitions.hex_7f.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonDenominatorConjLocalCoordsLatticeStatement
import Definitions.hex_7f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeInverseGramLocalBasisIntegralStatement
import Definitions.hex_75.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianDetEqUnitMulNormAtInert
import Theorems.hex_e9.hex_c0.Thm_GlobalTheory_T_valuation_algHom_eq_of_inertPrime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.SkewDetParity
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.SkewDetParity
theorem _root_.solution (σ : E →ₐ[F] E) (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E))
    (h : Formalism.UG.IsInertAt F E v w) (x : E) : w.valuation E (σ x) = w.valuation E x :=
  GlobalTheory.T.valuation_algHom_eq_of_inertPrime F E σ v w h x
end GlobalTheory.SkewDetParity
