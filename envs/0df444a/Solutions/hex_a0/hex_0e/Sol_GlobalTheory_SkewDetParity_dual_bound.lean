-- Prove2me | solution 1 for GlobalTheory.SkewDetParity.dual_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:22:23.36294+00:00
-- url     : https://prove2.me/submissions/02a0d69e-1130-4c61-bba2-d603df35fdb9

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
import Theorems.hex_9a.hex_17.Thm_GlobalTheory_T_selfDualLattice_inverseGram_localBasis_integral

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
theorem solution (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E))
    (w : HeightOneSpectrum (𝓞 E))
    (hdual : ∀ y, y ∈ L ↔ ∀ x ∈ L, ∀ o : 𝓞 E, IsIntegral ℤ (Algebra.trace ℚ E (o * form σ J y x)))
    (X : Matrix (Fin n) (Fin n) E) (hX : IsUnit X.det) (hG : IsUnit (Xᵀ * J * X.map σ).det)
    (hXc : ∀ x ∈ L, ∀ i, w.valuation E ((X⁻¹ *ᵥ x) i) ≤ 1)
    (s : 𝓞 E) (hs : s ∉ w.asIdeal) (hsr : ∀ x ∈ L, ∀ i, ∃ r : 𝓞 E, (s : E) * σ ((X⁻¹ *ᵥ x) i) = r)
    (e : E) (he : ∀ o : 𝓞 E, IsIntegral ℤ (Algebra.trace ℚ E ((o : E) * e))) :
    ∀ i k, w.valuation E (e * (Xᵀ * J * X.map σ)⁻¹ i k) ≤ 1 := by
  exact GlobalTheory.T.selfDualLattice_inverseGram_localBasis_integral F E σ n J L w hdual X hX hG hXc s hs hsr e he
