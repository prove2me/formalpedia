-- Prove2me | solution 1 for GlobalTheory.T.isFinite_mulByNat_abelianVariety_algClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:29:21.025992+00:00
-- url     : https://prove2.me/submissions/0f216cfc-e252-48de-b4b1-06632f35647b

import Mathlib
import Definitions.hex_b6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteMulByNatAbelianVarietyAlgClosed
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_20.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Landherr__DimEqZero_40b4adf5f58b53e3
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_6d.hex_19.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteMulByNatAbelianVarietyAlgClosedStatement
import Theorems.hex_d9.hex_50.Thm_GlobalTheory_MulFiniteAny_isFinite_mulA
import Theorems.hex_79.hex_c5.Thm_GlobalTheory_MulFinite_isFinite_mulA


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
theorem _root_.solution : ∀ (K : Type) [Field K] [IsAlgClosed K] (B : Over (Spec (CommRingCat.of K))) [GrpObj B], IsAbelianScheme B → ∀ n : ℕ, 1 ≤ n → IsFinite (mulA B n).left := by
  first | exact @GlobalTheory.MulFiniteAny.isFinite_mulA | exact GlobalTheory.MulFiniteAny.isFinite_mulA | (intros; apply GlobalTheory.MulFiniteAny.isFinite_mulA <;> assumption)
end _root_.GlobalTheory.T
