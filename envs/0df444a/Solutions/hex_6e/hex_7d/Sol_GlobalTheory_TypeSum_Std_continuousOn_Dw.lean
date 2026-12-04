-- Prove2me | solution 1 for GlobalTheory.TypeSum.Std.continuousOn_Dw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:27:15.6198+00:00
-- url     : https://prove2.me/submissions/5fd4baa3-b1e2-46ef-b26e-3a90ff09c268

import Mathlib
import Definitions.hex_62.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypes
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_61.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SchurOrthogonalityIndefiniteUnitaryGroup
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_c1.hex_94.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexificationHolds
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsKStableOnKFiniteVectors
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Theorems.hex_69.hex_2e.Thm_GlobalTheory_TypeSum_Std_dense_smoothAll
import Theorems.hex_8c.hex_42.Thm_GlobalTheory_LowTypeDetermined_continuous_word_orbit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace ContDiff Topology
open GlobalTheory GlobalTheory.TypeSum
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ε : Fin n → Bool} {σ : Mx n → (H →L[ℂ] H)}
variable [CompleteSpace H]
namespace GlobalTheory.TypeSum
namespace Std
theorem _root_.solution (h : Std ε σ) {l : List (Mx n)} (hl : ∀ X ∈ l, X ∈ lieSet ε) {w : H} (hw : Sm ε σ w) :
    ContinuousOn (fun g => Dw σ l (σ g w)) (UJset ε) :=
  continuousOn_iff_continuous_restrict.2
    (continuous_word_orbit (isUnit_Jm ε) h.1 h.dense_smoothAll continuous_subtype_val (fun t => t.2) l hl hw)
end Std
end GlobalTheory.TypeSum
