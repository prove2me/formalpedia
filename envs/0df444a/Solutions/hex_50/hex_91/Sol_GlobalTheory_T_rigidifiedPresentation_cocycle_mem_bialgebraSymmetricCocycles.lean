-- Prove2me | solution 1 for GlobalTheory.T.rigidifiedPresentation_cocycle_mem_bialgebraSymmetricCocycles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T23:00:04.703338+00:00
-- url     : https://prove2.me/submissions/1808e9b8-c76b-4899-ad26-3bc689a094e5

import Mathlib
import Definitions.hex_0e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedPresentationCocycleMemBialgebraSymmetr
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedPresentationCocycleMemBialgebraSymmetrStatement
import Theorems.hex_30.hex_00.Thm_GlobalTheory_PtExt_coc_mem_symCocycles
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (p : ℕ) (G : PDivGroup p R) (t : G.TorsionTower A) (c : primDR A) (d : Dat t c), IsSymCoc d.g → ∀ n, d.coc n ∈ symCocycles R (G.A n) := by
  first | exact @GlobalTheory.PtExt.coc_mem_symCocycles | exact GlobalTheory.PtExt.coc_mem_symCocycles | (intros; apply GlobalTheory.PtExt.coc_mem_symCocycles <;> assumption)
end _root_.GlobalTheory.T
