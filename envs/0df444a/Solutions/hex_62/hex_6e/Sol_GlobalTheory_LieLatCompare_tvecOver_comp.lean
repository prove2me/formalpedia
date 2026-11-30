-- Prove2me | solution 1 for GlobalTheory.LieLatCompare.tvecOver_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:58:52.242241+00:00
-- url     : https://prove2.me/submissions/f3db88df-bd39-45b8-83d7-d92b69334c10

import Mathlib
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_d4.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RankLin
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEquivOfIsGrpPullback
import Definitions.hex_b0.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_EigenLatticeRankLie
import Definitions.hex_ae.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsTangentChartOfIsUnivChart
import Theorems.hex_8f.hex_89.Thm_GlobalTheory_LieLatCompare_tvecOver_add
import Theorems.hex_a0.hex_f9.Thm_GlobalTheory_LieLatCompare_tvecOver_smul
import Theorems.hex_09.hex_64.Thm_GlobalTheory_LieLatCompare_dualAlg_tvec
import Theorems.hex_c9.hex_d9.Thm_GlobalTheory_LieLatCompare_family_ext
import Theorems.hex_d0.hex_81.Thm_GlobalTheory_LieLatCompare_extendLin_comp
import Theorems.hex_3c.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tvec_tmap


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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.LieLatCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Chart GlobalTheory.IndefiniteRowSideFullHecke.EigenLatticeRankLie
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (OAct Host Datum SAB SABMap DetCond LieMult IsLieEigen epsPt epsScale Sp)
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G] {n : ℕ}
  {x : ∀ m : ℕ, sp (R₀ := R) (JetR R (Fin n) m) ⟶ G}
variable {S : Type} [CommRing S] [Algebra R S]
namespace GlobalTheory.LieLatCompare
theorem _root_.solution (hx : IsUnivChart G n x) (f : G ⟶ G) [IsMonHom f] (c : Fin n → S) :
    tvecOver x c ≫ f = tvecOver x (extendLin S (tmap hx f) c) := by
  refine family_ext (F := fun c => tvecOver x c ≫ f) (F' := fun c => tvecOver x (extendLin S (tmap hx f) c))
    (fun c c' => ?_) (fun c c' => ?_) (fun r c => ?_) (fun r c => ?_) (fun c => ?_) c
  · rw [tvecOver_add hx, Hom.mul_def, Hom.mul_def, Category.assoc, IsMonHom.mul_hom, ← Category.assoc, lift_map]
  · rw [map_add, tvecOver_add hx]
  · rw [tvecOver_smul, Category.assoc]
  · rw [map_smul, tvecOver_smul]
  · rw [extendLin_comp, ← dualAlg_tvec, ← dualAlg_tvec, tvec_tmap, Category.assoc]
end GlobalTheory.LieLatCompare
