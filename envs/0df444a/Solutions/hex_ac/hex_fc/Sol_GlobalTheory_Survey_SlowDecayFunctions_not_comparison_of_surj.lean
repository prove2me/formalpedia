-- Prove2me | solution 1 for GlobalTheory.Survey.SlowDecayFunctions.not_comparison_of_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:56:37.65713+00:00
-- url     : https://prove2.me/submissions/1360f577-547c-466a-b9df-9c52b2f9f554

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
import Theorems.hex_7b.hex_17.Thm_GlobalTheory_Survey_SlowDecayFunctions_not_deRhamComparison
import Theorems.hex_60.hex_6c.Thm_GlobalTheory_Survey_SlowDecayFunctions_twist_triv
import Theorems.hex_4f.hex_3f.Thm_GlobalTheory_Survey_SlowDecayFunctions_isDR_triv
import Theorems.hex_b5.hex_f7.Thm_GlobalTheory_Survey_SlowDecayFunctions_jump_triv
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
namespace GlobalTheory.Survey.SlowDecayFunctions
theorem _root_.solution (P : LocPrime l) {K LL : FinExt l} {s : ℕ} (h : Good K s LL)
    (hs : Function.Surjective (algebraMap ℚ_[l] ↥K.1)) (τ : Emb K LL) :
    ¬ DeRhamComparison l (slowly P) :=
  not_deRhamComparison P h (trivLat K LL) (tateLat P K LL) (twist_triv P K LL)
    (isDR_triv (P.PD K) ↥LL.1) τ (jump_triv (P.PD K) ↥LL.1 hs τ)
end GlobalTheory.Survey.SlowDecayFunctions
