-- Prove2me | solution 1 for GlobalTheory.PairInt.val_prod_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:19:54.482259+00:00
-- url     : https://prove2.me/submissions/64218e77-0642-42e2-9cc5-e60fe83f00a8

import Mathlib
import Definitions.hex_63.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSelfDualE
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_89.hex_c1.Def_Formalism_QuotientMetricDivisors_ProdFormula
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_d4.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_MeanMaxLeaf_LeafMMFree
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeHasBasisAtEveryFinitePlace
import Definitions.hex_11.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BlockActMemRangeMapSubtype
import Definitions.hex_41.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapEqOfMemNabStd
import Definitions.hex_e9.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GramLocallyUnimodular
import Definitions.hex_59.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExtNormMulWeylPairingIntegralSelfDual
import Theorems.hex_ad.hex_3f.Thm_GlobalTheory_PairInt_val_mul_nonneg
import Theorems.hex_01.hex_90.Thm_Formalism_DivisionValues_ReductionFirst_vw_one
import Theorems.hex_9e.hex_9e.Thm_Formalism_DivisionValues_ValuationRepresentative_vw_one
import Theorems.hex_72.hex_8b.Thm_Formalism_L2_Indef_vw_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.DivisionValues GlobalTheory.TestLat Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.PairInt
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace GlobalTheory.PairInt
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) {ι : Type} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, 0 ≤ vw w (f i)) : 0 ≤ vw w (∏ i ∈ s, f i) :=
  Finset.prod_induction f (fun a => 0 ≤ vw w a) (fun _ _ ha hb => val_mul_nonneg w ha hb)
    (ValuationRepresentative.vw_one w).ge hf
end GlobalTheory.PairInt
