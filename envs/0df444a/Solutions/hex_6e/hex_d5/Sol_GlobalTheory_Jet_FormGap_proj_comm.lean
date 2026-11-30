-- Prove2me | solution 1 for GlobalTheory.Jet.FormGap.proj_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:02:07.574158+00:00
-- url     : https://prove2.me/submissions/ece459f4-e645-4981-a1e5-6533e0bb46ba

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_2b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerRepK
import Definitions.hex_50.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhiPositiveDefiniteCholeskyFormula
import Definitions.hex_7e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KTypeExtendsHolomorphicComplexifiedK
import Definitions.hex_09.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiPolarDecompositionEquivariance
import Definitions.hex_1a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiRestrictionHolomorphicNearOne
import Definitions.hex_64.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesRealAnalytic
import Definitions.hex_b4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesCentreEigenfunctionsDiscreteSeries
import Definitions.hex_35.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivedModuleCoefficientsAndStableFlows
import Definitions.hex_2d.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsDerLowKSub
import Definitions.hex_52.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IteratedDerivLine
import Definitions.hex_63.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NotCdomAdd
import Definitions.hex_e6.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HighestWeightDerivativeSumZeroStatement
import Definitions.hex_48.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HighestWeightGapBoundStatement
import Definitions.hex_5b.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HighestWeightEventuallyZeroStatement
import Definitions.hex_02.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestKTypeAnalyticStatement
import Definitions.hex_e1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyUJ
import Theorems.hex_ad.hex_3a.Thm_GlobalTheory_Dec_FormF_inner_rep_K


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Jet GlobalTheory.Jet.FormGap
open GlobalTheory.Dec.FormF GlobalTheory.Dec.PsiEig Filter Topology
variable {n : ℕ} {ε : Fin n → Bool}
local notation "Mt" => Matrix (Fin n) (Fin n) ℂ
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
  {S : Submodule ℂ H} [S.HasOrthogonalProjection]
namespace GlobalTheory.Jet.FormGap
theorem _root_.solution (hσ : IsURepOn (Kset ε) σ) (hS : IsKStableOn ε σ S) {k : Mt} (hk : k ∈ Kset ε) (x : H) :
    S.starProjection (σ k x) = σ k (S.starProjection x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hS k hk _ (S.starProjection_apply_mem x)) fun s hs => ?_
  rw [← map_sub, inner_rep_K hσ hk]
  exact Submodule.starProjection_inner_eq_zero x _ (hS _ (Kset_star ε hk) s hs)
end GlobalTheory.Jet.FormGap
