-- Prove2me | solution 1 for GlobalTheory.BoxTheta.box_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:15:16.94055+00:00
-- url     : https://prove2.me/submissions/e7b70c2d-c1b4-419f-b95b-83beb2fadf8b

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_75.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGenOfSection
import Theorems.hex_e6.hex_23.Thm_GlobalTheory_BoxTheta_exists_box_ratio
import Theorems.hex_a8.hex_c2.Thm_GlobalTheory_BoxTheta_act_val
import Theorems.hex_aa.hex_93.Thm_GlobalTheory_BoxTheta_surj_fst
import Theorems.hex_4f.hex_ec.Thm_GlobalTheory_BoxTheta_translPt_hom
import Theorems.hex_95.hex_16.Thm_GlobalTheory_BoxTheta_translT_hom
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BoxTheta
variable {S : Scheme.{0}}
namespace GlobalTheory.BoxTheta
theorem _root_.solution (hG : GlobalFnsSt) {j : ℕ} {A A' : PolAV S} (pA : IsPowPolAV A' A j) {T : Over S} (k : ℕ)
    (θ' : ThetaGrp A'.A A'.L (k : ℤ) T) (θ : Fin j → ThetaGrp A.A A.L (k : ℤ) T)
    (hθ : ∀ i, (θ i).pt = θ'.pt ≫ pA.pr i) :
    ∃ c : Γ(T.left, ⊤), IsUnit ((fst T A'.A).left.appTop.hom c) ∧
      ∀ (t u : Fin j → LB.Sec (LB.LinComb A.L (K := Fin 1) (fun _ => (snd T A.A).left) (fun _ => (k : ℤ))))
        (t' u' t'' : LB.Sec (LB.LinComb A'.L (K := Fin 1) (fun _ => (snd T A'.A).left) (fun _ => (k : ℤ)))),
        (∀ (Z : Scheme.{0}) (r : Z ⟶ (T ⊗ A'.A).left) (z : Z) (J J'), Good A.L z J → Good A'.L z J' →
          (bw pA.w (r ≫ (snd T A'.A).left) z (fun i => J ((r ≫ (snd T A'.A).left) ≫ (pA.pr i).left))
            (J' (r ≫ (snd T A'.A).left)) ^ k).val * sval t' r z J' = ∏ i, sval (t i) (r ≫ (T ◁ pA.pr i).left) z J) →
        (∀ (Z : Scheme.{0}) (r : Z ⟶ (T ⊗ A'.A).left) (z : Z) (J J'), Good A.L z J → Good A'.L z J' →
          (bw pA.w (r ≫ (snd T A'.A).left) z (fun i => J ((r ≫ (snd T A'.A).left) ≫ (pA.pr i).left))
            (J' (r ≫ (snd T A'.A).left)) ^ k).val * sval u' r z J' = ∏ i, sval (u i) (r ≫ (T ◁ pA.pr i).left) z J) →
        (∀ i, IsActOf A.A A.L (k : ℤ) (θ i) (t i) (u i)) → IsActOf A'.A A'.L (k : ℤ) θ' t' t'' →
        ∀ jj, t''.f jj = liftFun A'.A _ c * u'.f jj := by
  have hP : ∀ i, translPt A'.A θ'.pt ≫ pA.pr i = T ◁ pA.pr i ≫ translPt A.A (θ i).pt := fun i => by
    haveI := pA.hom i
    rw [hθ, translPt_hom]
  have hT : ∀ i, (translT A'.A θ'.pt).left ≫ (T ◁ pA.pr i).left = (T ◁ pA.pr i).left ≫ (translT A.A (θ i).pt).left :=
    fun i => by
      haveI := pA.hom i
      rw [hθ, ← Over.comp_left, translT_hom, Over.comp_left]
  obtain ⟨a, ha⟩ := exists_box_ratio (pr := fun i => (pA.pr i).left) A.isLB A'.isLB pA.w_gen (K := Fin 2)
    (φ' := ![(snd T A'.A).left, (translPt A'.A θ'.pt).left])
    (φ := fun i => ![(snd T A.A).left, (translPt A.A (θ i).pt).left]) (ε := ![(k : ℤ), -(k : ℤ)])
    (ρ := fun i => (T ◁ pA.pr i).left) (fun i a => by
      fin_cases a
      · exact congrArg (fun q => q.left) (whiskerLeft_snd T (pA.pr i)).symm
      · exact congrArg (fun q => q.left) (hP i)) θ'.φ θ'.isGen (fun i => (θ i).φ) (fun i => (θ i).isGen)
  obtain ⟨c, hc⟩ := surj_fst hG A'.isAb T a.val
  refine ⟨c, hc ▸ a.isUnit, fun t u t' u' t'' ht hu hA hA' jj => fn_ext fun y hy => ?_⟩
  obtain ⟨J', hJ', eJ⟩ := exists_good A'.L A'.isLB y (fun _ : Fin 1 => (snd T A'.A).left) jj
    (fun a b _ => congrArg jj (Subsingleton.elim a b)) (fun a => Set.mem_iInter.1 hy a)
  choose J hJ using fun χ : (T ⊗ A'.A).left ⟶ A.A.left => exists_chart A.isLB (χ y)
  have e₁ := ht _ (translT A'.A θ'.pt).left y J J' hJ hJ'
  have e₂ := hu _ (𝟙 _) y J J' hJ hJ'
  have e₃ := act_val θ' t' t'' hA' (𝟙 _) y hJ'
  have e₄ := fun i => act_val (θ i) (t i) (u i) (hA i) (T ◁ pA.pr i).left y hJ
  have e₅ := ha y J J' hJ hJ'
  have s₁ : (translT A'.A θ'.pt).left ≫ (snd T A'.A).left = (translPt A'.A θ'.pt).left := by
    rw [← Over.comp_left, translT, lift_snd]
  rw [Fin.prod_univ_two] at e₅
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zpow_neg, zpow_natCast] at e₅
  simp only [s₁, hT] at e₁
  simp only [Category.id_comp, e₄, Finset.prod_mul_distrib, ← Units.coe_prod] at e₂
  rw [Category.id_comp] at e₃
  have f₁ := sval_of t'' (𝟙 _) y J' jj (fun a => by rw [Category.id_comp]; exact eJ a)
  have f₂ := sval_of u' (𝟙 _) y J' jj (fun a => by rw [Category.id_comp]; exact eJ a)
  have f₃ : gs (𝟙 (T ⊗ A'.A).left) y _ (liftFun A'.A (LB.wchart A'.L (fun _ : Fin 1 => (snd T A'.A).left) jj) c) =
      (gm (𝟙 _) y ⊤ a).val := (gs_res (𝟙 _) y le_top hy _).trans ((congrArg _ hc).trans (gs_unit _ y ⊤ trivial a))
  refine f₁.symm.trans (Eq.trans ?_ ((gs_mul (𝟙 _) y _ hy _ _).trans (congrArg₂ (· * ·) f₃ f₂.symm)).symm)
  rw [← e₁, ← _root_.mul_assoc, ← Units.val_mul] at e₂
  rw [e₃, (Units.eq_inv_mul_iff_mul_eq _).2 e₂, ← _root_.mul_assoc, ← _root_.mul_assoc, ← Units.val_mul, ← Units.val_mul]
  refine congrArg (fun v : ((T ⊗ A'.A).left.presheaf.stalk y)ˣ => v.val * _) ?_
  rw [eq_inv_mul_iff_mul_eq.2 e₅, eq_mul_inv_iff_mul_eq.2 e₅.symm]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel
end GlobalTheory.BoxTheta
