-- Prove2me | solution 1 for GlobalTheory.LcvSub.cnorm_mulVec_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:32:35.395603+00:00
-- url     : https://prove2.me/submissions/13f28cdf-fe1b-44a9-b929-57fff12fd4f2

import Mathlib
import Definitions.hex_63.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSelfDualE
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_89.hex_c1.Def_Formalism_QuotientMetricDivisors_ProdFormula
import Definitions.hex_d4.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_MeanMaxLeaf_LeafMMFree
import Definitions.hex_1c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PosDefExistsFrame
import Definitions.hex_b1.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EmbGramDetConjugate
import Definitions.hex_33.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecInjectiveMapOfLinearIndependent
import Definitions.hex_cf.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NegLogLeLcvOfIntegralForm
import Definitions.hex_d4.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NegRankMulLogLeLogCovolumeHermitian
import Theorems.hex_82.hex_69.Thm_GlobalTheory_LcvSub_cnorm_sq_eq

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
open GlobalTheory GlobalTheory.LcvSub
namespace GlobalTheory.LcvSub
theorem _root_.solution {m n k : Type} [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m k ℂ) (B : Matrix n k ℂ) (h : Aᴴ * A = Bᴴ * B) (u : k → ℂ) :
    Formalism.HermitianLatticesTheory.cnorm (A *ᵥ u) = Formalism.HermitianLatticesTheory.cnorm (B *ᵥ u) := by
  unfold Formalism.HermitianLatticesTheory.cnorm
  congr 1
  apply Complex.ofReal_injective
  rw [cnorm_sq_eq, cnorm_sq_eq, Matrix.star_mulVec, Matrix.star_mulVec,
    ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, h]
end GlobalTheory.LcvSub
