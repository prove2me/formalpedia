-- Prove2me | solution 1 for GlobalTheory.T.one_le_finrank_secM_one_of_isAlgClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:27:03.760295+00:00
-- url     : https://prove2.me/submissions/c4cf5e2c-0c7d-447d-98d7-fb9f2b6b2706

import Mathlib
import Definitions.hex_83.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OneLeFinrankSecM
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_55.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OneLeFinrankSecMStatement
import Theorems.hex_c6.hex_19.Thm_GlobalTheory_PolSection_one_le_finrank_secM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [IsAlgClosed K] (P : PolAV (Spec (CommRingCat.of K))), 1 ≤ Module.finrank Γ((baseOver (Spec (CommRingCat.of K))).left, ⊤) (SecM P.A P.L 1 (baseOver (Spec (CommRingCat.of K)))) := by
  first | exact @GlobalTheory.PolSection.one_le_finrank_secM | exact GlobalTheory.PolSection.one_le_finrank_secM | (intros; apply GlobalTheory.PolSection.one_le_finrank_secM <;> assumption)
end _root_.GlobalTheory.T
