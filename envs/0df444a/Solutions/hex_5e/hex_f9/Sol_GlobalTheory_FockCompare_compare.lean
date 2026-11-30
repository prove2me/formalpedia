-- Prove2me | solution 1 for GlobalTheory.FockCompare.compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:08:41.190107+00:00
-- url     : https://prove2.me/submissions/9b2800d9-58a5-47f3-8a3a-95e014a64b1a

import Mathlib
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_37.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmTypeRestrictRealSubfieldInfinitePlaceBijectiveStatement
import Definitions.hex_06.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRealChartInfiniteAdelesCmTypeStatement
import Definitions.hex_45.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsArchimedeanAdeleChartOfRealChartStatement
import Definitions.hex_9b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeisenbergDirectionalDerivFormulaAndSmoothStatement
import Definitions.hex_15.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CanonicalCommutationRelationsWeylNumberStatement
import Definitions.hex_9d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemOfIsKilledByOperatorProductsVacuumCreationStatement
import Definitions.hex_79.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKilledByOperatorProductsSuccCreationApplyStatement
import Definitions.hex_e7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompatStatement
import Definitions.hex_e2.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticRealPartVanishStatement
import Definitions.hex_27.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RealAdeleExtAndStandardCharacterFormulaStatement
import Definitions.hex_95.hex_da.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlaceStatement
import Definitions.hex_0a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRealPointUnitaryWithComponentsStatement
import Definitions.hex_09.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HermitianMajorantIsCartanInvolutionAndCommuteIffStatement
import Definitions.hex_80.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NegTraceSymplecticFormComplexStructurePosStatement
import Definitions.hex_13.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ComplexStructureOfInvolutionsPropertiesStatement
import Definitions.hex_bd.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSubmoduleThetaFunctionsStatement
import Definitions.hex_5c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothIffRealCoordinatesAndRealLinesStatement
import Definitions.hex_72.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfHeisenbergLevelAndSmoothStatement
import Definitions.hex_36.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeisenbergDerivativeQuasiInvariantAndLevelStatement
import Definitions.hex_5e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPosNatMemOpenAdeleSubgroupStatement
import Definitions.hex_37.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SpanRealProjectionRationalPointsEqTopStatement
import Definitions.hex_fd.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BddAboveOfSpanningPeriodsStatement
import Definitions.hex_23.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NormThetaFunctionPeriodicRealVariablesStatement
import Definitions.hex_b9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SignInvolutionDiagonalIffStatement
import Definitions.hex_77.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FrameBasisMatrixOrthogonalPropertiesStatement
import Definitions.hex_78.hex_02.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_JpqMulMonomialEqMulSignDiagonalStatement
import Definitions.hex_eb.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSignatureDecompositionDiagonalStatement
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsAdaptedBasisOrthogonalStatement
import Definitions.hex_a2.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsHeisenbergDerivativeLinearOperatorsStatement
import Definitions.hex_43.hex_54.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeisenbergDerivativeCommutatorRelationStatement
import Definitions.hex_1a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqZeroOfCreationEqZeroStatement
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqNegOfCommute
import Theorems.hex_32.hex_63.Thm_GlobalTheory_FockCompare_isKinf_iff
import Theorems.hex_33.hex_5e.Thm_GlobalTheory_FockCompare_isFockCx_iff
import Theorems.hex_d4.hex_53.Thm_GlobalTheory_FockCompare_isPolFock_iff
import Theorems.hex_dd.hex_b2.Thm_GlobalTheory_FockCompare_toSign
import Theorems.hex_1a.hex_a5.Thm_GlobalTheory_FockCompare_ofSign
import Theorems.hex_45.hex_c3.Thm_GlobalTheory_FockCompare_tied_iff
import Theorems.hex_aa.hex_d8.Thm_GlobalTheory_FockCompare_tieOn_of_tiedBy
import Theorems.hex_07.hex_a6.Thm_GlobalTheory_FockCompare_oneBasis_of_std

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
open scoped TensorProduct ContDiff ComplexOrder
open GlobalTheory GlobalTheory.FockCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D}
variable {X : ThetaX D} {T : ThetaTied D X}
namespace GlobalTheory.FockCompare
theorem _root_.solution (Wl : WeilTied D X T) :
    (∀ K : Formalism.L2.Theta.KfinTied Wl, ∃ b s, Matches K b s ∧ TieOn Wl s) ∧
    (∀ (b : ∀ V : HSp D, Module.Basis (Fin V.rank) D.host.E V.V) (s : ∀ V : HSp D, InvFam V),
      (∀ V : HSp D, V.SigOK → Adapted V (b V) (s V) ∧ IsSignFam V (s V)) → TieOn Wl s →
        ∃ K : Formalism.L2.Theta.KfinTied Wl, Matches K b s) ∧
    (∀ θ : InfFam D, IsInfFam θ → ∀ V W : HSp D, V.SigOK → W.SigOK → ∀ A B (s : InvFam V) (s' : InvFam W),
      (∀ τ, Rel V τ (A τ) (s τ)) → (∀ τ, Rel W τ (B τ) (s' τ)) →
      (∀ g, IsKinf θ V A g ↔ g ∈ Kinf θ V s) ∧
      (∀ J, IsFockCx θ V W A B J ↔ Continuous J ∧ (∀ x, IsRealW V W x → IsRealW V W (J x)) ∧
        ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
          ∀ x, IsRealW V W x → ∀ τ, wAt θ V W τ (J x) = ε • jAt V W τ (s τ) (s' τ) (wAt θ V W τ x)) ∧
      ∀ f, IsThetaFun Wl.ψ V W f → (IsPolFock Wl.ψ θ V W A B f ↔ f ∈ polFun Wl.ψ θ V W s s')) ∧
    (∀ s, KfinWeilCompatibleWith Wl s → (∀ V : HSp D, V.SigOK → ∃ b, Adapted V b (s V)) → Nonempty (Formalism.L2.Theta.KfinTied Wl)) ∧
    ∀ s, TowerAdapted X s → ∀ t, Odd t → D.R.r + 5 ≤ t → ∀ j, j < D.R.m → OneBasis (X.Ys t j) (s (X.Ys t j)) :=
  ⟨toSign, ofSign, fun _ hθ _ _ hV hW _ _ _ _ hA hB => ⟨isKinf_iff hV hA, isFockCx_iff hθ hV hW hA hB,
      fun _ hf => isPolFock_iff hθ Wl.ψ_std hV hW hA hB hf⟩,
    fun s h hb => (tied_iff Wl).2 ⟨s, fun V hV => ⟨h.1 V, hb V hV⟩, tieOn_of_tiedBy h⟩,
    fun _ h t ht hr j hj => oneBasis_of_std (h t ht hr j hj)⟩
end GlobalTheory.FockCompare
