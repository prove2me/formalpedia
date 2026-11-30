-- Prove2me | solution 1 for GlobalTheory.ThetaPtDet.exists_thetaPt_of_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:35:32.088005+00:00
-- url     : https://prove2.me/submissions/a436a272-b921-461f-8697-282ba5c52f1f

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_e4.hex_05.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_Theta1
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_7f.hex_70.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ExistsGeneratorOfIsField
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Theorems.hex_b2.hex_10.Thm_GlobalTheory_ThetaPtDet_levelPoint_pow
import Theorems.hex_c6.hex_48.Thm_GlobalTheory_ThetaPtExist_exists_isThetaPt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.ThetaPtDet
open scoped CategoryTheory.Obj
namespace GlobalTheory.ThetaPtDet
theorem _root_.solution (hLaw : Laws) (K : Type) [Field K] [IsAlgClosed K]
    (P : PolAV (Spec (CommRingCat.of K))) {g : ℕ} (hg : P.g = g) (N' : ℕ) (ho : Odd N') (hK : (N' : K) ≠ 0)
    {ze : Γ(Spec (CommRingCat.of K), ⊤)ˣ} (lev : Level P (N' ^ 2) ze) :
    ∃ v, IsThetaPt P N' (levelPoint lev hg) v :=
  ThetaPtExist.exists_isThetaPt hLaw K P N' ho hK _ (levelPoint_pow lev hg)
end GlobalTheory.ThetaPtDet
