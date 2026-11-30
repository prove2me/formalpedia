-- Prove2me | solution 1 for GlobalTheory.SchurProjCompare.isURepOn_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:14:18.348598+00:00
-- url     : https://prove2.me/submissions/6a2be71c-4b4f-4a7d-9b18-7cd05ef38613

import Mathlib
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_a2.hex_71.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_UnitarySchurProjector
import Definitions.hex_62.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SesqEqZeroOfDiagEqZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_61.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SchurOrthogonalityIndefiniteUnitaryGroup
import Definitions.hex_da.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MatrixConclIffOfIsDS
import Theorems.hex_8f.hex_d8.Thm_GlobalTheory_SchurProjCompare_continuous_toGroup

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
open Matrix Formalism.REAL
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.SchurProjCompare
theorem _root_.solution (π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) :
    IsURepOn (UJset ε) π ↔ IsUnitaryRep fun g : UJ ε => π (umat g) := by
  constructor
  · intro h
    have hc : Continuous fun g : UJ ε => umat g := Units.continuous_val.comp continuous_subtype_val
    exact ⟨h.1.1, fun a b => h.1.2 (umat a) a.2 (umat b) b.2, fun g => h.2.1 (umat g) g.2,
      fun v => (h.2.2 v).comp_continuous hc fun g => g.2⟩
  · intro h
    refine ⟨⟨h.1, fun a ha b hb => h.2.1 (toGroup ⟨a, ha⟩) (toGroup ⟨b, hb⟩)⟩,
      fun g hg => h.2.2.1 (toGroup ⟨g, hg⟩), fun v => ?_⟩
    rw [continuousOn_iff_continuous_domRestrict]
    exact (h.2.2.2 v).comp continuous_toGroup
end GlobalTheory.SchurProjCompare
