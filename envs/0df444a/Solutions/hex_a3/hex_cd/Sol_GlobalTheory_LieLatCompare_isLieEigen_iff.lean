-- Prove2me | solution 1 for GlobalTheory.LieLatCompare.isLieEigen_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:38:18.6139+00:00
-- url     : https://prove2.me/submissions/b5f200bf-e6f6-4dff-89b1-23f165243c77

import Mathlib
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_d4.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RankLin
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEquivOfIsGrpPullback
import Definitions.hex_b0.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_EigenLatticeRankLie
import Definitions.hex_ae.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsTangentChartOfIsUnivChart
import Theorems.hex_07.hex_b1.Thm_GlobalTheory_LieLatCompare_under_inj
import Theorems.hex_6d.hex_57.Thm_GlobalTheory_LieLatCompare_under_comp
import Theorems.hex_15.hex_d2.Thm_GlobalTheory_LieLatCompare_isLieEigen_under
import Theorems.hex_d7.hex_c6.Thm_GlobalTheory_LieLatCompare_under_scale
import Theorems.hex_e4.hex_ff.Thm_GlobalTheory_LieLatCompare_under_fst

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
namespace GlobalTheory.LieLatCompare
theorem _root_.solution {k : Type} [Field k] [Algebra R k] {O : Type} [CommRing O] (act : OAct O G) (τ : O →+* k)
    (w : sp (R₀ := R) (DualNumber k) ⟶ G) (w' : epsPt (Geo.Tor.spMap (algebraMap R k)) ⟶ G)
    (he : under w' = under w) :
    IsLieEigen act _ τ w' ↔ spMap (fstOver R k) ≫ w = 1 ∧
      ∀ a, w ≫ act.act a = spMap (scaleOver R (τ a)) ≫ w := by
  rw [isLieEigen_under, he]
  refine and_congr ?_ (forall_congr' fun a => ?_)
  · rw [under_inj, under_fst]
  · rw [under_inj, under_comp, under_scale]
end GlobalTheory.LieLatCompare
