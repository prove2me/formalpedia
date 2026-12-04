-- Prove2me | solution 1 for GlobalTheory.BoxFamily.gen_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:59:33.256458+00:00
-- url     : https://prove2.me/submissions/19f6218a-a853-4380-9735-e8cda7a76710

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Theorems.hex_9a.hex_49.Thm_GlobalTheory_BoxFamily_exists_good_at
import Theorems.hex_d8.hex_1f.Thm_GlobalTheory_BoxFamily_exists_boxPull_gen
import Theorems.hex_c9.hex_d0.Thm_GlobalTheory_BoxFamily_zF_pr
import Theorems.hex_b8.hex_17.Thm_P2M_GlobalTheory_BoxFamily_delta__pr_9a963b6790ce
import Theorems.hex_29.hex_d3.Thm_GlobalTheory_BoxFamily_famMult_box
import Theorems.hex_29.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_surj_appTop
import Theorems.hex_fb.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_unique
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BoxFamily
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D' D : DegPre R} (pD : IsPowDeg D' D j)
  (F : Type) [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.BoxFamily
theorem _root_.solution (hG : GlobalFnsSt) (k : ℕ) (α mu : D'.X)
    (u' : LB.Gen (LB.LinComb D'.P.L (DegPre.deltaφ D' F k α mu) (DegPre.deltaε k))) (hu' : u'.IsGen)
    (hc' : LB.Gen.Corr D'.P.L _ _ _ _ (LB.pullGen D'.P.L _ _ u' (DegPre.zF D' F).left) (DegPre.famMult D' F k mu α))
    (u : ∀ i, LB.Gen (LB.LinComb D.P.L (DegPre.deltaφ D F k (pD.xe α i) (pD.xe mu i)) (DegPre.deltaε k)))
    (hu : ∀ i, (u i).IsGen)
    (hc : ∀ i, LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ (u i) (DegPre.zF D F).left)
      (DegPre.famMult D F k (pD.xe mu i) (pD.xe α i)))
    {Z : Scheme.{0}} (q : Z ⟶ (DegPre.BF D' F).left) (y : Z) {J J'} (hJ : Good D.P.L y J) (hJ' : Good D'.P.L y J') :
    (∏ a, om pD.w y J J' (q ≫ DegPre.deltaφ D' F k α mu a) ^ DegPre.deltaε k a) * val u' q y J' =
      ∏ i, val (u i) (q ≫ prB pD F i) y J := by
  obtain ⟨t, ht, hv⟩ := exists_boxPull_gen pD.w pD.w_gen D.P.isLB D'.P.isLB (prB pD F) (deltaφ_pr pD F k α mu) u hu
  have z₁ : DegPre.zF D' F ≫ fst _ _ = 𝟙 _ := lift_fst _ _
  have key := gen_unique D'.P.isLB (fst (TF (R := R) F) D'.P.A).left (DegPre.zF D' F).left
    (congrArg (fun q => q.left) z₁) (surj_appTop D' F hG) hu' ht (fun y J' hJ' => by
      obtain ⟨J, hJ⟩ := exists_good_at D.P.isLB y
      have e₁ := hv _ (DegPre.zF D' F).left y J J' hJ hJ'
      have e₂ := famMult_box pD F k α mu y hJ hJ'
      have e₃ := val_corr hJ' hc' (𝟙 _)
      rw [val_pull hJ', Category.id_comp] at e₃
      have e₄ : ∀ i, val (u i) ((DegPre.zF D' F).left ≫ prB pD F i) y J =
          val (Z := (TF (R := R) F).left) (DegPre.famMult D F k (pD.xe mu i) (pD.xe α i)) (𝟙 _) y J := fun i => by
        have := val_corr hJ (hc i) (𝟙 _)
        rw [val_pull hJ, Category.id_comp] at this
        rw [zF_pr]; exact this
      exact e₃.trans (mul_left_cancel (e₂.trans ((Finset.prod_congr rfl fun i _ => (e₄ i).symm).trans e₁.symm))))
    Z q y J' hJ'
  rw [key]
  exact hv Z q y J J' hJ hJ'
end GlobalTheory.BoxFamily
