-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.third_degree_bound_gives_span_clause
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:35:56.962912+00:00
-- url     : https://prove2.me/submissions/e0928250-736c-4734-ac66-a4655fceed95

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_25.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ConclusionA2
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
open Formalism.MainNotions.G MvPolynomial
open Formalism.MainNotions.G Formalism.BasicNotions
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : Formalism.MainNotions.CovariantDegrees.DefiniteRankOne D) : Formalism.MainNotions.PlaneGramData.adm3b D := by
  intro p O _ _ _ _ hS N r _ LL d
  obtain ⟨⟨S⟩, n', hR⟩ := hS
  have : Fact p.Prime := ⟨hR.prime⟩
  refine ⟨fun th M => (h p O S N r LL d th M).1, fun P I hI i => ?_⟩
  have hA := (h p O S N r LL d (fun i => P.mu i.succ (lastIdx r)) (fun i => P.mu i.succ 0)).1
  have hmem : Psi O P.mu I ∈ (Submodule.span O {G | ∃ P' : PPath r N LL d, ∃ I' : ℤ → Finset (Fin r), IsSt P'.mu I' ∧
      (∀ i : Fin N, P.mu i.succ (lastIdx r) ≤ P'.mu i.succ (lastIdx r) ∧ P'.mu i.succ 0 ≤ P.mu i.succ 0) ∧
      G = Psi O P'.mu I'} : Set _) :=
    Submodule.subset_span ⟨P, I, hI, fun i => ⟨le_rfl, le_rfl⟩, rfl⟩
  unfold Formalism.MainNotions.CovariantDegrees.A3at at hA
  rw [← hA] at hmem
  exact (hmem.2 i).1
end Formalism.MainNotions.G.Joints
