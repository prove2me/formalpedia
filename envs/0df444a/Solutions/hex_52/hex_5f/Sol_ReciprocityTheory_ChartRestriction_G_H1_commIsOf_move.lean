-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.H1.commIsOf_move
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:48:49.141893+00:00
-- url     : https://prove2.me/submissions/d7cf0674-a76a-468b-bdda-38177209be8a

import Mathlib
import Definitions.hex_ad.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenMove
import Definitions.hex_a8.hex_c9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ConstGen
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_4c.hex_08.Thm_ReciprocityTheory_ChartRestriction_G_H1_cancel_cg
import Theorems.hex_08.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_H1_psi_fst
import Theorems.hex_cd.hex_f4.Thm_ReciprocityTheory_ChartRestriction_G_H1_psi_snd
import Theorems.hex_32.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_H1_psi_tr
import Theorems.hex_02.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_H1_psi_transl
import Theorems.hex_05.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_H1_transl_comm
import Theorems.hex_20.hex_0d.Thm_ReciprocityTheory_ChartRestriction_G_H1_transl_snd
import Theorems.hex_cd.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_H1_val_constGen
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {S S' : Scheme.{0}} {G : Over S} [GrpObj G] {A : Over S'} [GrpObj A] [IsCommMonObj A]
  {f : S' ⟶ S} {φ : A.left ⟶ G.left} (hp : IsGrpPullback A G f φ)
  {T : Over S'} {T₀ : Over S} (τ : T.left ⟶ T₀.left) (hτ : τ ≫ T₀.hom = T.hom ≫ f)
  {L₀ : LB G.left} {L₁ : LB A.left}
private theorem evalProductGerm {X Y Z : Scheme.{0}} {L : LB X} {K K' : Type} [Fintype K] [Fintype K']
    {z : Z} {J : (Z ⟶ X) → L.ι} (hJ : Good L z J) {a : K → (Y ⟶ X)} {e : K → ℤ} {b : K' → (Y ⟶ X)} {e' : K' → ℤ}
    (t : LB.Gen (LB.LinComb L a e)) (t' : LB.Gen (LB.LinComb L b e')) (r : Z ⟶ Y) :
    val (LB.mulGen L a e b e' t t') r z J = val t r z J * val t' r z J := by
  have hmem : r z ∈ LB.wchart L (Sum.elim a b) (fun k => J (r ≫ Sum.elim a b k)) :=
    Set.mem_iInter.2 fun k => hJ (r ≫ Sum.elim a b k)
  simp only [val, LB.mulGen, map_mul]
  congr 1
  · exact gm_res r z _ hmem _
  · exact gm_res r z _ hmem _

theorem solution (hL₀ : L₀.IsLB) (hL₁ : L₁.IsLB) (w : LB.Iso L₁ (L₀.pull φ)) (k : ℤ)
    (θx₀ θy₀ : ThetaGrp G L₀ k T₀) (θx θy : ThetaGrp A L₁ k T)
    (hx : τ ≫ θx₀.pt.left = θx.pt.left ≫ φ) (hy : τ ≫ θy₀.pt.left = θy.pt.left ≫ φ)
    (mx : PMaps w ![(snd T A).left, (translPt A θx.pt).left] ![(snd T₀ G).left, (translPt G θx₀.pt).left] ![k, -k]
      θx.φ θx₀.φ (psiO hp τ hτ).left)
    (my : PMaps w ![(snd T A).left, (translPt A θy.pt).left] ![(snd T₀ G).left, (translPt G θy₀.pt).left] ![k, -k]
      θy.φ θy₀.φ (psiO hp τ hτ).left)
    (c₀ : Γ(T₀.left, ⊤)ˣ) (c : Γ(T.left, ⊤)ˣ)
    (hc : ∀ (Z : Scheme.{0}) (r : Z ⟶ T.left) (z : Z), gm (r ≫ τ) z ⊤ c₀ = gm r z ⊤ c)
    (H : CommIsOf G L₀ k θx₀ θy₀ c₀) : CommIsOf A L₁ k θx θy c := by
  refine corr_of_val hL₁ fun y J hJ => ?_
  choose J₀ hJ₀ using fun χ : (T ⊗ A).left ⟶ G.left => exists_chart hL₀ (χ y)
  have hG : Good L₀ y J₀ := hJ₀
  let W : ((T ⊗ A).left ⟶ A.left) → ((T ⊗ A).left.presheaf.stalk y)ˣ := fun ψ => gw w ψ y (J₀ (ψ ≫ φ)) (J ψ)
  have rel : ∀ (θ₀ : ThetaGrp G L₀ k T₀) (θ : ThetaGrp A L₁ k T), τ ≫ θ₀.pt.left = θ.pt.left ≫ φ →
      PMaps w ![(snd T A).left, (translPt A θ.pt).left] ![(snd T₀ G).left, (translPt G θ₀.pt).left] ![k, -k]
        θ.φ θ₀.φ (psiO hp τ hτ).left →
      ∀ r : (T ⊗ A).left ⟶ (T ⊗ A).left, val θ₀.φ (r ≫ (psiO hp τ hτ).left) y J₀ =
        (W (r ≫ (snd T A).left) ^ k * W (r ≫ (translPt A θ.pt).left) ^ (-k)) * val θ.φ r y J := by
    intro θ₀ θ hθ m r
    have e₀ : (r ≫ (psiO hp τ hτ).left) ≫ (snd T₀ G).left = (r ≫ (snd T A).left) ≫ φ := by
      rw [Category.assoc, Category.assoc, psi_snd]
    have e₁ : (r ≫ (psiO hp τ hτ).left) ≫ (translPt G θ₀.pt).left = (r ≫ (translPt A θ.pt).left) ≫ φ := by
      rw [Category.assoc, Category.assoc, psi_tr hp τ hτ _ _ hθ]
    have e : ∀ i, (r ≫ (psiO hp τ hτ).left) ≫ ![(snd T₀ G).left, (translPt G θ₀.pt).left] i =
        (r ≫ ![(snd T A).left, (translPt A θ.pt).left] i) ≫ φ := fun i => by
      fin_cases i
      · exact e₀
      · exact e₁
    calc val θ₀.φ (r ≫ (psiO hp τ hτ).left) y J₀ = _ :=
          m _ r y _ (fun i => J (r ≫ ![(snd T A).left, (translPt A θ.pt).left] i)) (fun i => by
            show _ ∈ L₀.U (J₀ ((r ≫ (psiO hp τ hτ).left) ≫ _))
            rw [e i]; exact hG _) (fun i => hJ _)
      _ = _ := by
        congr 1
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [e₀, e₁]
  have a₁ := rel θx₀ θx hx mx (𝟙 _)
  have a₂ := rel θy₀ θy hy my (translT A θx.pt).left
  have a₃ := rel θy₀ θy hy my (𝟙 _)
  have a₄ := rel θx₀ θx hx mx (translT A θy.pt).left
  rw [Category.id_comp, Category.id_comp, Category.id_comp] at a₁ a₃
  rw [transl_snd] at a₂ a₄
  have hL : val (Z := (T ⊗ A).left) θx₀.φ (psiO hp τ hτ).left y J₀ *
        val θy₀.φ ((translT A θx.pt).left ≫ (psiO hp τ hτ).left) y J₀ =
      val (Z := (T ⊗ A).left) θy₀.φ (psiO hp τ hτ).left y J₀ *
        val θx₀.φ ((translT A θy.pt).left ≫ (psiO hp τ hτ).left) y J₀ *
        val (Z := (T ⊗ A).left) (constGen G L₀ c₀) (psiO hp τ hτ).left y J₀ := by
    have h0 := val_corr hG H (psiO hp τ hτ).left
    rw [psi_transl hp τ hτ _ _ hx, psi_transl hp τ hτ _ _ hy]
    exact ((evalProductGerm hG _ _ _).trans (congrArg (val (Z := (T ⊗ A).left) θx₀.φ (psiO hp τ hτ).left y J₀ * ·) (val_pull hG _ _ _))).symm.trans
      (h0.trans ((evalProductGerm hG _ _ _).trans (congrArg (· * _) ((evalProductGerm hG _ _ _).trans
        (congrArg (val (Z := (T ⊗ A).left) θy₀.φ (psiO hp τ hτ).left y J₀ * ·) (val_pull hG _ _ _))))))
  have hcst : val (Z := (T ⊗ A).left) (constGen G L₀ c₀) (psiO hp τ hτ).left y J₀ = val (constGen A L₁ c) (𝟙 _) y J := by
    rw [val_constGen, val_constGen, psi_fst, hc, Category.id_comp]
  rw [a₁, a₂, a₃, a₄, transl_comm θx.pt θy.pt, hcst] at hL
  simp only [zpow_neg] at hL
  refine ((evalProductGerm hJ _ _ _).trans (congrArg (val θx.φ (𝟙 _) y J * ·) (val_pull hJ _ _ _))).trans
    (Eq.trans ?_ ((evalProductGerm hJ _ _ _).trans (congrArg (· * _) ((evalProductGerm hJ _ _ _).trans
      (congrArg (val θy.φ (𝟙 _) y J * ·) (val_pull hJ _ _ _))))).symm)
  rw [Category.id_comp, Category.id_comp]
  exact cancel_cg _ _ _ _ _ _ _ _ _ hL
