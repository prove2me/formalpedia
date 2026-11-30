-- Prove2me | solution 1 for GlobalTheory.SchurProjCompare.IsCyclic.ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:21:02.681674+00:00
-- url     : https://prove2.me/submissions/7aa0685e-d4a3-4bd8-ae52-06d55f3ce14e

import Mathlib
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_a2.hex_71.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_UnitarySchurProjector
import Definitions.hex_62.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SesqEqZeroOfDiagEqZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_61.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SchurOrthogonalityIndefiniteUnitaryGroup
import Definitions.hex_da.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MatrixConclIffOfIsDS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData GlobalTheory.IndefiniteRowSideFullHecke.UnitarySchurOrthogonality
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SchurProjCompare
variable {G : Type} [Group G]
variable {Hs : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
omit [Group G]
namespace GlobalTheory.SchurProjCompare
namespace IsCyclic
theorem _root_.solution {σ : G → (Hs →L[ℂ] Hs)} {w : Hs} (h : IsCyclic σ w) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {A B : Hs →L[ℂ] E}
    (hAB : ∀ g, A (σ g w) = B (σ g w)) : A = B :=
  ContinuousLinearMap.ext_on h (by rintro _ ⟨g, rfl⟩; exact hAB g)
end IsCyclic
end GlobalTheory.SchurProjCompare
