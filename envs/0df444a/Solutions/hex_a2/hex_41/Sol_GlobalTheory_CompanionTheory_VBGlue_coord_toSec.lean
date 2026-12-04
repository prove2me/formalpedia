-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.VBGlue.coord_toSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:46:26.263254+00:00
-- url     : https://prove2.me/submissions/d5264d98-002f-4a46-8500-289c5e999833

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d0.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperFiniteness
import Definitions.hex_36.hex_b3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechSeparated
import Definitions.hex_db.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_NaturalLeray
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_d2.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSheafSecPresheaf
import Definitions.hex_42.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineCoverCohomologyFinite
import Theorems.hex_cf.hex_d8.Thm_GlobalTheory_CompanionTheory_VBGlue_coord_change


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.VBGlue
open GroundTheory.Arith.SchemeCoh
universe w
attribute [local instance] VB.fin
variable {X : Scheme.{0}} {O : Type} [CommRing O] {str : ∀ V : X.Opens, O →+* Γ(X, V)} {ι : Type}
  {U : ι → X.Opens} {K : Cos.{w} O} (V : VB str U K)
namespace GlobalTheory.CompanionTheory.VBGlue
theorem _root_.solution (n : ℕ) (x : K.X n) (i : Fin (n + 1) → ι) (a : Fin (n + 1)) :
    coord V.g (i a) (capO_le U i a) (toSec V n x i) = V.e n a x i := by
  funext k
  rw [coord_change V.g (i a) (i 0) _ (capO_le U i 0) (le_inf (capO_le U i a) (capO_le U i 0)),
    V.e_chg n a 0 x i k]
  refine Finset.sum_congr rfl fun k' _ => ?_
  have : coord V.g (i 0) (capO_le U i 0) (toSec V n x i) = V.e n 0 x i :=
    (coordEquiv (coc_of_VB V) (i 0) (capO_le U i 0)).apply_symm_apply _
  rw [this]
end GlobalTheory.CompanionTheory.VBGlue
