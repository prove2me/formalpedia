-- Prove2me | solution 1 for GlobalTheory.Survey.SlowDecayFunctions.isDR_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:44:47.870646+00:00
-- url     : https://prove2.me/submissions/6c9afbbc-fe01-45e6-bc30-ec814ebad600

import Mathlib
import Definitions.hex_bc.hex_e2.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DualExactSequence
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_84.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalKsOfFinExt
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_b3.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRealPD
import Definitions.hex_5a.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NStageTrivialCharacterCoeffEq
import Definitions.hex_fd.hex_be.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ReindexedFiltrationComparison
import Theorems.hex_f4.hex_d4.Thm_GlobalTheory_Survey_SlowDecayFunctions_one_notMem
import Theorems.hex_68.hex_f2.Thm_GlobalTheory_Survey_SlowDecayFunctions_ddR_triv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.SlowDecayFunctions
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.DualExactSequence
variable {l : ℕ} [Fact l.Prime]
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] (PD : PeriodData G Qp K₀ K B BdR)
    (LL : Type) [Field LL] [Algebra Qp LL]
namespace GlobalTheory.Survey.SlowDecayFunctions
theorem _root_.solution : IsDR PD (charRep (1 : G →* LLˣ)) := by
  have : Nontrivial BdR := ⟨⟨1, 0, fun h => one_notMem PD (h ▸ (PD.Fil 1).zero_mem)⟩⟩
  have hi : Function.Injective (incK (Qp := Qp) (K := K) (BdR := BdR) LL) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := LL)
      (IsScalarTower.toAlgHom Qp K BdR).toLinearMap (algebraMap K BdR).injective
  rw [IsDR, ddR_triv, LinearMap.finrank_range_of_inj hi, Module.finrank_baseChange,
    Module.finrank_self, mul_one]
end GlobalTheory.Survey.SlowDecayFunctions
