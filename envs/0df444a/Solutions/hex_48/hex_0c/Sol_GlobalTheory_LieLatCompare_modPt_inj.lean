-- Prove2me | solution 1 for GlobalTheory.LieLatCompare.modPt_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:26:37.936191+00:00
-- url     : https://prove2.me/submissions/be80c31d-4c43-4b5d-8251-62e23c772563

import Mathlib
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_d4.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RankLin
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEquivOfIsGrpPullback
import Definitions.hex_b0.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_EigenLatticeRankLie
import Definitions.hex_ae.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsTangentChartOfIsUnivChart
import Theorems.hex_54.hex_70.Thm_GlobalTheory_LieLatCompare_modLift_zR
import Theorems.hex_73.hex_19.Thm_GlobalTheory_LieLatCompare_fst_comp_modLift
import Theorems.hex_76.hex_0d.Thm_GlobalTheory_LieLatCompare_fst_modPt
import Theorems.hex_ea.hex_24.Thm_GlobalTheory_LieLatCompare_univ_mod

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
variable {M : Type} [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
namespace GlobalTheory.LieLatCompare
theorem _root_.solution (hx : IsUnivChart G n x) {c c' : Fin n → M}
    (h : spMap (modLift (R := R) c) ≫ x 1 = spMap (modLift c') ≫ x 1) : c = c' := by
  have h0 := fst_modPt hx c
  have e := (univ_mod hx _ h0).unique (y₁ := modLift c) (y₂ := modLift c') ⟨fst_comp_modLift c, rfl⟩
    ⟨fst_comp_modLift c', h⟩
  funext j
  have := congrArg TrivSqZeroExt.snd (AlgHom.congr_fun e (zR 1 j))
  rwa [modLift_zR, modLift_zR, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_inr] at this
end GlobalTheory.LieLatCompare
