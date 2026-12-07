-- Prove2me | solution 1 for GlobalTheory.T.subsheaf_of_structure_torsion_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:47:15.70387+00:00
-- url     : https://prove2.me/submissions/27a41825-dabb-4232-befa-e99a407ba300

import Mathlib
import Definitions.hex_00.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsheafOfStructureTorsionQuotient
import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_0c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCohOfForallModification
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsheafOfStructureTorsionQuotientStatement
import Theorems.hex_3f.hex_17.Thm_GlobalTheory_exists_sub_mono_structure_of_genRank_pos
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] (T : Scheme.{0}) [Algebra k Γ(T, ⊤)] [IsIntegral T], IsProjSurface k T → ∀ (F : T.Modules), QCoh.IsFiniteQC F → 0 < genRank F → ∃ (M : T.Modules) (f : M ⟶ structureModule T) (g : M ⟶ F), QCoh.IsFiniteQC M ∧ Mono f ∧ Mono g ∧ genRank (cokernel f) = 0 := by
  first | exact @GlobalTheory.exists_sub_mono_structure_of_genRank_pos | exact GlobalTheory.exists_sub_mono_structure_of_genRank_pos | (intros; apply GlobalTheory.exists_sub_mono_structure_of_genRank_pos <;> assumption)
end _root_.GlobalTheory.T
