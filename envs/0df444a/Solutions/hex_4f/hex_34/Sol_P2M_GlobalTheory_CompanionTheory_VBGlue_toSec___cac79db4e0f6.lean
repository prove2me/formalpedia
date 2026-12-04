-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_VBGlue_toSec___cac79db4e0f6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:56:46.806772+00:00
-- url     : https://prove2.me/submissions/c4b6a731-8971-47de-8734-2665949799bb

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d0.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperFiniteness
import Definitions.hex_36.hex_b3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechSeparated
import Definitions.hex_db.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_NaturalLeray
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_d2.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSheafSecPresheaf
import Definitions.hex_42.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineCoverCohomologyFinite
import Theorems.hex_a2.hex_41.Thm_GlobalTheory_CompanionTheory_VBGlue_coord_toSec
import Theorems.hex_3f.hex_61.Thm_GlobalTheory_CompanionTheory_VBGlue_coord_res
import Theorems.hex_fd.hex_c1.Thm_GlobalTheory_CompanionTheory_VBGlue_sec_ext_coord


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
theorem _root_.solution (n : ℕ) (b : Fin (n + 2)) (x : K.X n) (i : Fin (n + 2) → ι) :
    toSec V (n + 1) (K.δ n b x) i =
      secRes V.g (capO_comp U i b.succAbove) (toSec V n x (i ∘ b.succAbove)) := by
  refine sec_ext_coord (coc_of_VB V) (i (b.succAbove 0)) (capO_le U i _) (funext fun k => ?_)
  rw [coord_toSec, V.e_δ n 0 b x i k,
    coord_res V.g (capO_comp U i b.succAbove) (i (b.succAbove 0)) (capO_le U (i ∘ b.succAbove) 0)]
  exact congrArg (rs _) (congrFun (coord_toSec V n x (i ∘ b.succAbove) 0) k).symm
end GlobalTheory.CompanionTheory.VBGlue
