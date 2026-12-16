-- Prove2me | solution 1 for GlobalTheory.Mem.CanonicalSurjection.canOnto_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:34:24.844832+00:00
-- url     : https://prove2.me/submissions/80d91aa3-05ad-4ae6-9753-c3c919de3349

import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_02.hex_4c.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_ThetaIsometryFactsHold
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
import Definitions.hex_66.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BideterminantFunctionsOfShape
import Definitions.hex_0d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFunctionalFrameMinorPolynomialsEqMinorProdStatement
import Definitions.hex_f1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightPolynomialFramesMemSpanBideterminantProducStatement
import Definitions.hex_c2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdBideterminantsEqColumnChoiceMinorProductStatement
import Definitions.hex_0a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominantWeightPolynomialFunctionalMinors
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_78.hex_36.Thm_GlobalTheory_T_exists_functional_frameMinorPolynomials_eq_minorProduct
import Theorems.hex_52.hex_69.Thm_GlobalTheory_T_prod_bideterminants_eq_columnChoice_minorProduct
import Theorems.hex_76.hex_04.Thm_GlobalTheory_T_weightPolynomial_frames_mem_span_bideterminantProducts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.CanonicalSurjection
namespace GlobalTheory.Mem.CanonicalSurjection
theorem _root_.solution : ∀ (D : D7) (Pl : Examples₂.EntPl D), CanOnto Pl := by
  intro D Pl w N nu ν hfit Q hQ M
  haveI : Infinite D.what₂.LL := Infinite.of_injective (Nat.cast : ℕ → D.what₂.LL) Nat.cast_injective
  have h := GlobalTheory.T.weightPolynomial_frames_mem_span_bideterminantProducts D.what₂.LL (Cw D w) (Pl.iL w) D.what₂.Tau N ν M Q hQ
  have e : atBas Pl w M Q = fun y : D.what₂.Tau → Matrix (Fin N) (Fin N) (Cw D w) =>
      MvPolynomial.eval (fun k : D.what₂.Tau × Fin N × Fin N => (M k.1 * y k.1) k.2.1 k.2.2)
        (MvPolynomial.map (Pl.iL w) Q) := rfl
  rw [e]
  refine Submodule.span_le.2 ?_ h
  rintro F ⟨g, hg, rfl⟩
  obtain ⟨J, hJ⟩ := GlobalTheory.T.prod_bideterminants_eq_columnChoice_minorProduct D (Cw D w) N nu ν hfit g hg
  obtain ⟨ph, hph⟩ := GlobalTheory.T.exists_functional_frameMinorPolynomials_eq_minorProduct D (Cw D w) N nu J
  refine ⟨ph, ?_⟩
  funext y
  rw [hJ y]
  exact hph _
end GlobalTheory.Mem.CanonicalSurjection
