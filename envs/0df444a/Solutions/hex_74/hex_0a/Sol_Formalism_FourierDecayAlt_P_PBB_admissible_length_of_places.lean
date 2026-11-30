-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBB.admissible_length_of_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:44:28.57918+00:00
-- url     : https://prove2.me/submissions/d1fc5c7a-aca1-4b65-8040-5aa73e9f15c8

import Definitions.hex_c5.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBBStmt
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_08.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JointInstanceTheoremA
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_83.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PeriodLatticeFactsSplitOfGeneral
import Definitions.hex_08.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PoissonJointFirstReduction
import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBB
open Finset Filter Topology NumberField MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]
namespace Formalism.FourierDecayAlt.P.PBB
theorem _root_.solution (S : C.HidaSetting E Wp Wq) (p : C.Word S.f) (hp : ∀ v, D.AdmAt S v (p v)) (n : ℕ)
    (hn : n ≤ S.Ntop) (hl : ∀ v, (p v).length ≤ n) : S.AdmN p := by
  refine ⟨⟨fun v => ?_, fun v => ?_⟩, ?_⟩
  · obtain ⟨u, hu⟩ := hp v
    rw [← hu]
    exact u.2.1.1 v
  · obtain ⟨u, hu⟩ := hp v
    rw [← hu]
    exact u.2.1.2 v
  · exact le_trans (Finset.sup_le fun v _ => hl v) hn
end Formalism.FourierDecayAlt.P.PBB
