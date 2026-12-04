-- Prove2me | solution 1 for GlobalTheory.PullbackValuation.exists_integral_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:38:10.890808+00:00
-- url     : https://prove2.me/submissions/f6b8094e-33b2-4293-bf37-2c2c2e25751d

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_9e.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullbackValuationInvarianceOf
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBasisOfEq
import Definitions.hex_61.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntegralBasis
import Theorems.hex_9b.hex_f8.Thm_GlobalTheory_PullbackValuation_hom_TF
import Theorems.hex_64.hex_e2.Thm_GlobalTheory_PullbackValuation_gs_gF
import Theorems.hex_b2.hex_5b.Thm_GlobalTheory_IntegralCoord_exists_basis_of_eq
import Theorems.hex_58.hex_7e.Thm_GlobalTheory_IntegralCoord_gs_appTop
import Theorems.hex_dc.hex_d5.Thm_GlobalTheory_IntegralCoord_lin_of_sval
import Theorems.hex_be.hex_50.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_GC_fam__eq_3a137bedd551
import Theorems.hex_a5.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_sval_lin
import Theorems.hex_60.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_sval_pullSec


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.PullbackValuation
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR.SectionScalarValuation
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
namespace GlobalTheory.PullbackValuation
theorem _root_.solution (hT : TwistBaseChangeStatement) (D : DegPre V) (F : Type) [Field F]
    [Algebra (FractionRing V) F] (k : ℕ) (hk : 1 ≤ k) (α : D.X) :
    ∃ (m : ℕ) (b₀ : Fin m → D.SecB k α) (b : Fin m → LB.Sec (LB.LinComb D.P.L (DegPre.famφ D F α) (DegPre.famε k))),
      (∀ i (Z : Scheme.{0}) (r : Z ⟶ (DegPre.BF D F).left) (z : Z) J, Good D.P.L z J →
        sval (b i) r z J = sval (b₀ i) (r ≫ (DegPre.prB D F).left) z J) ∧
      (∀ s : LB.Sec (LB.LinComb D.P.L (DegPre.famφ D F α) (DegPre.famε k)), ∃ a : Fin m → F,
        ∀ j, s.f j = ∑ i, DegPre.constBF D F (a i) _ * (b i).f j) ∧
      (∀ a a' : Fin m → F, (∀ (y : (DegPre.BF D F).left) J, Good D.P.L y J →
        ∑ i, cst (fst (TF (R := V) F) D.P.A).left y (a i) * sval (b₀ i) (DegPre.prB D F).left y J =
          ∑ i, cst (fst (TF (R := V) F) D.P.A).left y (a' i) * sval (b₀ i) (DegPre.prB D F).left y J) → a = a') ∧
      ∀ σ : D.SecB k α, ∃ c : Fin m → V, ∀ (Z : Scheme.{0}) (r : Z ⟶ D.P.A.left) (z : Z) J, Good D.P.L z J →
        sval σ r z J = ∑ i, cst (r ≫ D.P.A.hom) z (c i) * sval (b₀ i) r z J := by
  classical
  have hL := D.P.isLB
  obtain ⟨m, b₀, -, hb₀⟩ := hT V D k hk α
  have hb₁ : ∀ (R' : Type) [CommRing R'] (f : V →+* R') (t : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of V)),
      t = Spec.map (CommRingCat.ofHom f) → IsSecBasis (T := Over.mk t) (A := D.P.A) _
        (fun i => DVR.pullSec D.P.L (D.famφB α) (DegPre.famε k) (b₀ i) (snd (Over.mk t) D.P.A).left) := by
    intro R' _ f t ht
    subst ht
    exact hb₀ R' f _ (fun i j => rfl)
  obtain ⟨b, hb, hbv⟩ := GlobalTheory.IntegralCoord.exists_basis_of_eq b₀ (hb₁ F (toF V F) _ (hom_TF F)) (DegPre.famφ D F α)
    (funext fun i => GC.famφ_eq D F α i)
  have huniq : ∀ s : LB.Sec (LB.LinComb D.P.L (DegPre.famφ D F α) (DegPre.famε k)),
      ∃! a : Fin m → F, ∀ j, s.f j = ∑ i, DegPre.constBF D F (a i) _ * (b i).f j := by
    intro s
    obtain ⟨r, hr, hu⟩ := hb s
    have e : ∀ i, (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom
        ((Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom (r i)) = r i := fun i => Iso.hom_inv_id_apply _ _
    refine ⟨fun i => (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom (r i), fun j => ?_, fun a ha => ?_⟩
    · refine (hr j).trans (Finset.sum_congr rfl fun i _ => ?_)
      simp only [DegPre.constBF, e]
    · have := hu (fun i => (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom (a i)) ha
      funext i
      rw [← this]
      exact (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of F)) (a i)).symm
  refine ⟨m, b₀, b, hbv, fun s => (huniq s).exists, fun a a' h => ?_, fun σ => ?_⟩
  · refine (huniq (secComb (fun i => gF D F (a i)) b)).unique (fun j => rfl) ?_
    refine GlobalTheory.IntegralCoord.lin_of_sval hL (fun i => gF D F (a' i)) b fun y J hJ => ?_
    rw [sval_lin (s := secComb (fun i => gF D F (a i)) b) (fun i => gF D F (a i)) b (fun j => rfl) (𝟙 _) y hJ]
    simp only [gs_gF, hbv _ _ _ y J hJ, Category.id_comp]
    exact h y J hJ
  · have hid := hb₁ V (RingHom.id V) (𝟙 _) (by simp)
    let T₀ : Over (Spec (CommRingCat.of V)) := Over.mk (𝟙 _)
    let g : D.P.A ⟶ T₀ ⊗ D.P.A := lift (Over.homMk D.P.A.hom (Category.comp_id _)) (𝟙 _)
    have g2 : g.left ≫ (snd T₀ D.P.A).left = 𝟙 _ := by
      rw [← Over.comp_left, lift_snd]; rfl
    have g1 : g.left ≫ (fst T₀ D.P.A).left = D.P.A.hom := by
      rw [← Over.comp_left, lift_fst]; rfl
    obtain ⟨c, hc, -⟩ := hid (DVR.pullSec D.P.L (D.famφB α) (DegPre.famε k) σ (snd T₀ D.P.A).left)
    refine ⟨fun i => (Scheme.ΓSpecIso (CommRingCat.of V)).hom.hom (c i), fun Z r z J hJ => ?_⟩
    have H := sval_lin (fun i => (fst T₀ D.P.A).left.appTop.hom (c i)) _ hc (r ≫ g.left) z hJ
    have g2' : (r ≫ g.left) ≫ (snd T₀ D.P.A).left = r := by rw [Category.assoc, g2, Category.comp_id]
    rw [sval_pullSec _ _ _ _ _ z hJ, g2'] at H
    rw [H]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sval_pullSec _ _ _ _ _ z hJ]
    refine congrArg₂ (· * ·) ?_ (congrArg (fun q => sval (b₀ i) q z J) g2')
    rw [GlobalTheory.IntegralCoord.gs_appTop, Category.assoc, g1, cst, Iso.hom_inv_id_apply]
end GlobalTheory.PullbackValuation
