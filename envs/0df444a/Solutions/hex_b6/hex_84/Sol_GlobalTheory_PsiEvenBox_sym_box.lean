-- Prove2me | solution 1 for GlobalTheory.PsiEvenBox.sym_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:29:45.712604+00:00
-- url     : https://prove2.me/submissions/27b95baf-6fff-45bf-9669-0a4e4aa6af98

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_f8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RatioTrans
import Definitions.hex_65.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValEqOfAppInjective
import Definitions.hex_8d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymBox
import Theorems.hex_f5.hex_29.Thm_GlobalTheory_CubBox_box_unique
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.PsiEvenBox
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.BoxFamily
namespace GlobalTheory.PsiEvenBox
theorem _root_.solution (hG : GlobalFnsSt) {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D D' : DegPre R}
    (pD : IsPowDeg D' D j) {Z : Scheme.{0}} (r : Z ⟶ D'.P.A.left) (y : Z) {J J'} (hJ : Good D.P.L y J)
    (hJ' : Good D'.P.L y J') :
    om pD.w y J J' (r ≫ (ι[D'.P.A]).left) * (om pD.w y J J' r)⁻¹ * val D'.sym r y J' =
      ∏ i, val D.sym (r ≫ (pD.pw.pr i).left) y J := by
  have hψ : ∀ (i : Fin j) (a : Fin 2), (![(ι[D'.P.A]).left, 𝟙 D'.P.A.left] : Fin 2 → _) a ≫ (pD.pw.pr i).left =
      (pD.pw.pr i).left ≫ (![(ι[D.P.A]).left, 𝟙 D.P.A.left] : Fin 2 → _) a := by
    intro i a
    have := pD.pw.hom i
    fin_cases a
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [← Over.comp_left, ← Over.comp_left, GrpObj.inv_hom]
    · simp
  have he : eSec D'.P.A ≫ D'.P.A.hom = 𝟙 _ := Over.w η[D'.P.A]
  have hp : Function.Surjective D'.P.A.hom.appTop.hom := (hG _ D'.P.A D'.P.isAb).2
  have hinv : eSec D'.P.A ≫ (ι[D'.P.A]).left = eSec D'.P.A := by
    unfold eSec
    rw [← Over.comp_left, GrpObj.one_inv]
  have hpr : ∀ i, eSec D'.P.A ≫ (pD.pw.pr i).left = eSec D.P.A := fun i => by
    have := pD.pw.hom i
    unfold eSec
    rw [← Over.comp_left, IsMonHom.one_hom]
  have hone : ∀ (E : DegPre R) (z : ↥(𝟙_ (Over (Spec (CommRingCat.of R)))).left)
      (K : ((𝟙_ (Over (Spec (CommRingCat.of R)))).left ⟶ E.P.A.left) → E.P.L.ι), Good E.P.L z K →
      val E.sym (eSec E.P.A) z K = 1 := by
    intro E z K hK
    have h := val_corr hK E.sym_rig (𝟙 _)
    rw [val_pull hK, Category.id_comp, val_one] at h
    exact h
  have key := GlobalTheory.CubBox.box_unique (φ' := ![(ι[D'.P.A]).left, 𝟙 D'.P.A.left]) (φ := ![(ι[D.P.A]).left, 𝟙 D.P.A.left])
    (ε := ![1, -1]) (ρ := fun i => (pD.pw.pr i).left) D.P.isLB D'.P.isLB pD.w pD.w_gen hψ D'.sym_gen D.sym_gen
    D'.P.A.hom (eSec D'.P.A) he hp
  specialize key (by
    intro z K K' hK hK'
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zpow_one, zpow_neg_one,
      Category.comp_id, hinv, hpr, mul_inv_cancel]
    rw [hone D' z K' hK', hone D z K hK, Finset.prod_const_one, _root_.mul_one]) Z r y J J' hJ hJ'
  rw [Fin.prod_univ_two] at key
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zpow_one, zpow_neg_one,
    Category.comp_id] at key
  exact key
end GlobalTheory.PsiEvenBox
