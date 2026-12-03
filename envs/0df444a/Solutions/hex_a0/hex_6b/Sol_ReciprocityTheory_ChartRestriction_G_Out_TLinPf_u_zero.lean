-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Out.TLinPf.u_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:35:27.139291+00:00
-- url     : https://prove2.me/submissions/547733c7-155f-4f73-a42d-657f182f83d8

import Definitions.hex_af.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_PairProp
import Definitions.hex_dd.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ResEqOfResEq
import Theorems.hex_32.hex_6a.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_ZeroLinearity_res_eq_of_res_eq__709669c04f21
import Theorems.hex_d9.hex_b4.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_ZeroLinearity_corr_symm__958c96b28be1
import Theorems.hex_66.hex_c3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_ZeroLinearity_corr_one_alt
import Theorems.hex_53.hex_b5.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_ZeroLinearity_corr_pull_comp
import Theorems.hex_18.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_ZeroLinearity_zz_sameSum
import Theorems.hex_d7.hex_ae.Thm_ReciprocityTheory_ChartRestriction_G_Out_Canon_canonGen_corr
import Theorems.hex_62.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_Out_Canon_canonGen_isGen
import Theorems.hex_6d.hex_98.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_eq_local
import Theorems.hex_d8.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_idx_exists
import Theorems.hex_84.hex_64.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_linComb_cover
import Theorems.hex_d5.hex_aa.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_ratio_glue
import Theorems.hex_a3.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_oneGen
import Theorems.hex_1b.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_pullGen
import Theorems.hex_96.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_res_pullU_eq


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Out.TLinPf
open Semi
open ZeroLinearity
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {O : Type} [Ring O] [StarRing O]
  {D : DegData R I} [Module O D.toPre.X] {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
  (ιD : D.OAct O) (ιG : RingAct G O) (e : ℕ) (a : O) (χ : D.toPre.X)
  (hO : ∀ a : O, (Over.pullback (thick R I e)).map (ιG.act a) ≫ (U.gt e).q =
      (U.gt e).q ≫ (Over.pullback (thick R I e)).map (ιD.onB.act a))
  (u : LB.Gen (LB.LinComb D.toPre.P.L
    (rosatiφ D.toPre.P.A (ιD.onB.act (star a)) (ιD.onB.act a)) rosatiε))
namespace ReciprocityTheory.ChartRestriction.G.Out.TLinPf
theorem _root_.solution (hGF : GlobalFnsSt) (hu : u.IsGen)
    (hu0 : LB.Gen.Corr D.toPre.P.L _ _ _ _ (LB.pullGen D.toPre.P.L _ _ u (zero2 D.toPre.P.A))
      (LB.oneGen D.toPre.P.L)) :
    LB.Gen.Corr D.toPre.P.L _ _ _ _
      (LB.pullGen D.toPre.P.L _ _ u (lift (𝟙 D.toPre.P.A) (toUnit D.toPre.P.A ≫ η[D.toPre.P.A])).left)
      (LB.oneGen D.toPre.P.L) := by
  classical
  have hL := D.toPre.P.isLB
  have hg : IsMonHom (ιD.onB.act a) := ιD.onB.hom a
  let ψ : Fin 6 → (D.toPre.P.A.left ⟶ D.toPre.P.A.left) := fun k =>
    (zz D.toPre.P.A).left ≫ rosatiφ D.toPre.P.A (ιD.onB.act (star a)) (ιD.onB.act a) k
  have hs := zz_sameSum D.toPre.P.A (ιD.onB.act (star a)) (ιD.onB.act a)
  let canon := Canon.canonGen D.toPre.P.L (Y := D.toPre.P.A.left) (K := PEmpty) PEmpty.elim
    PEmpty.elim ψ rosatiε (fun k => k.elim) (LB.oneGen D.toPre.P.L)
  have hcan : canon.IsGen :=
    Canon.canonGen_isGen hL _ _ _ _ hs _ _ (LB.isGen_oneGen D.toPre.P.L)
  have hcc := Canon.canonGen_corr hL (Y := D.toPre.P.A.left) (K := PEmpty) PEmpty.elim PEmpty.elim
    ψ rosatiε (fun k => k.elim) (LB.oneGen D.toPre.P.L)
  let v := LB.pullGen D.toPre.P.L _ _ u (zz D.toPre.P.A).left
  have hv : v.IsGen := LB.isGen_pullGen (L := D.toPre.P.L) _ _ _ hu _
  obtain ⟨κ, hκ⟩ := ratio_glue _ (linComb_cover _ hL ψ rosatiε) v canon hv hcan

  let ηA := (η[D.toPre.P.A]).left
  have hz : ηA ≫ (zz D.toPre.P.A).left = zero2 D.toPre.P.A := by
    rw [← Over.comp_left, comp_lift, Category.comp_id, ← Category.assoc,
      toUnit_unique (η[D.toPre.P.A] ≫ toUnit D.toPre.P.A) (𝟙 _), Category.id_comp]
  have hψz : ∀ k, ηA ≫ ψ k = zero2 D.toPre.P.A ≫
      rosatiφ D.toPre.P.A (ιD.onB.act (star a)) (ιD.onB.act a) k := fun k => by
    rw [← hz, Category.assoc]
  choose idx hidx using fun s : (𝟙_ (Over (Spec (CommRingCat.of R)))).left =>
    idx_exists D.toPre.P.L hL s
  let js : (𝟙_ (Over (Spec (CommRingCat.of R)))).left → Fin 6 → D.toPre.P.L.ι :=
    fun s k => idx s (ηA ≫ ψ k)
  let Us : (𝟙_ (Over (Spec (CommRingCat.of R)))).left → (𝟙_ (Over (Spec (CommRingCat.of R)))).left.Opens :=
    fun s => LB.wchart D.toPre.P.L (fun k => ηA ≫ ψ k) (js s)
  have hUs : ∀ s, s ∈ Us s := fun s => Set.mem_iInter.2 fun k => hidx s _
  have hcov : ⨆ s, Us s = ⊤ :=
    top_unique fun s _ => TopologicalSpace.Opens.mem_iSup.2 ⟨s, hUs s⟩
  have key : ∀ s, res (fun _ _ => trivial : Us s ≤ ηA ⁻¹ᵁ ⊤) (pullU ηA ⊤ κ) = 1 := by
    intro s

    have coh1 : LB.Coh D.toPre.P.L (fun k => ηA ≫ ψ k) (js s) := fun k1 k2 h => congrArg (idx s) h
    have coh2 : LB.Coh D.toPre.P.L (fun k => zero2 D.toPre.P.A ≫
        rosatiφ D.toPre.P.A (ιD.onB.act (star a)) (ιD.onB.act a) k) (js s) :=
      fun k1 k2 h => congrArg (idx s) (((hψz k1).trans h).trans (hψz k2).symm)
    have cross : ∀ k k', ηA ≫ ψ k = zero2 D.toPre.P.A ≫
        rosatiφ D.toPre.P.A (ιD.onB.act (star a)) (ιD.onB.act a) k' → js s k = js s k' :=
      fun k k' h => congrArg (idx s) (h.trans (hψz k').symm)
    have e := corr_pull_comp D.toPre.P.L u (zz D.toPre.P.A).left ηA (zero2 D.toPre.P.A) hz
      (js s) (js s) coh1 coh2 cross
    have one := corr_one_alt D.toPre.P.L hu0 (js s) coh2
    have h2 : Us s ≤ LB.wchart D.toPre.P.L (fun k => zero2 D.toPre.P.A ≫
        rosatiφ D.toPre.P.A (ιD.onB.act (star a)) (ιD.onB.act a) k) (js s) :=
      fun x hx => Set.mem_iInter.2 fun k => by
        have := Set.mem_iInter.1 hx k
        beta_reduce at this ⊢
        rwa [hψz k] at this
    have e' := res_eq_of_res_eq' _ _ (le_rfl : Us s ≤ Us s) h2 e
    have e'' := (Canon.res_refl _ _).symm.trans (e'.trans ((congrArg (res h2) one).trans (map_one _)))

    have cohψ : LB.Coh D.toPre.P.L ψ (js s) := fun k1 k2 h => congrArg (idx s) (congrArg (ηA ≫ ·) h)
    have cone := corr_one_alt D.toPre.P.L (corr_symm' D.toPre.P.L hcc) (js s) cohψ

    have hh : Us s ≤ ηA ⁻¹ᵁ LB.wchart D.toPre.P.L ψ (js s) := LBVal.wchart_pull_le _ ψ ηA (js s)
    have e5 : v.s (js s) = res le_top κ :=
      (hκ (js s)).trans ((congrArg (res le_top κ * ·) cone).trans (_root_.mul_one _))
    have e4 : res hh (pullU ηA _ (v.s (js s))) = res (fun _ _ => trivial : Us s ≤ ηA ⁻¹ᵁ ⊤)
        (pullU ηA ⊤ κ) :=
      (congrArg (fun x => res hh (pullU ηA _ x)) e5).trans
        (Canon.res_pullU_eq ηA le_top (fun _ _ => trivial) hh κ).symm
    exact e4.symm.trans e''
  have hκe : ηA.appTop.hom κ.val = 1 := by
    refine eq_local Us hcov _ _ fun s => ?_
    exact (congrArg Units.val (key s)).trans (map_one _).symm

  obtain ⟨c, hc⟩ := (hGF _ D.toPre.P.A D.toPre.P.isAb).2 κ.val
  have hηA : ηA ≫ D.toPre.P.A.hom = 𝟙 _ := Over.w η[D.toPre.P.A]
  have hc1 : c = 1 := by
    have m : (ηA ≫ D.toPre.P.A.hom).appTop.hom c = c := by rw [hηA]; rfl
    rw [Scheme.Hom.comp_appTop] at m
    exact m.symm.trans ((congrArg ηA.appTop.hom hc).trans hκe)
  have hκ1 : κ = 1 := Units.ext (hc.symm.trans (by rw [hc1, map_one]; rfl))

  intro j j' hj hj' hm
  have h1 : v.s j = canon.s j := (hκ j).trans (by rw [hκ1, map_one, _root_.one_mul])
  exact (congrArg (res _) h1).trans ((corr_symm' D.toPre.P.L hcc) j j' hj hj' hm)
end ReciprocityTheory.ChartRestriction.G.Out.TLinPf
