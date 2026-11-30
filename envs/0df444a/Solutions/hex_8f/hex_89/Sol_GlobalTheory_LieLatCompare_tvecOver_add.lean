-- Prove2me | solution 1 for GlobalTheory.LieLatCompare.tvecOver_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:49:42.228752+00:00
-- url     : https://prove2.me/submissions/72e3f736-993b-4326-92f6-2fd2a7c96d46

import Mathlib
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_d4.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RankLin
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEquivOfIsGrpPullback
import Definitions.hex_b0.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_EigenLatticeRankLie
import Definitions.hex_ae.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsTangentChartOfIsUnivChart
import Theorems.hex_54.hex_70.Thm_GlobalTheory_LieLatCompare_modLift_zR
import Theorems.hex_ac.hex_c6.Thm_GlobalTheory_LieLatCompare_modPt_add
import Theorems.hex_ef.hex_88.Thm_GlobalTheory_LieLatCompare_dualLiftOver_zR
import Theorems.hex_7e.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_Chart_jet_ext
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp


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
theorem _root_.solution (hx : IsUnivChart G n x) (c c' : Fin n → S) :
    tvecOver x (c + c') = tvecOver x c * tvecOver x c' := by
  let _ : Module Rᵐᵒᵖ S := Module.compHom S ((RingHom.id R).fromOpposite mul_comm)
  have _ : IsCentralScalar R S := ⟨fun _ _ => rfl⟩
  let g : TrivSqZeroExt R S →ₐ[R] DualNumber S := TrivSqZeroExt.liftEquivOfComm
    ⟨(TrivSqZeroExt.inrHom S S).restrictScalars R, fun a b => TrivSqZeroExt.inr_mul_inr S a b⟩
  have h : ∀ c : Fin n → S, tvecOver x c = spMap g ≫ spMap (modLift (R := R) c) ≫ x 1 := fun c => by
    rw [← Category.assoc, spMap_comp, tvecOver]
    congr 2
    exact jet_ext fun j => by
      rw [AlgHom.comp_apply, modLift_zR, dualLiftOver_zR]
      simp [g, TrivSqZeroExt.liftEquivOfComm]
  rw [h, h, h, modPt_add hx, MonObj.comp_mul]
end GlobalTheory.LieLatCompare
