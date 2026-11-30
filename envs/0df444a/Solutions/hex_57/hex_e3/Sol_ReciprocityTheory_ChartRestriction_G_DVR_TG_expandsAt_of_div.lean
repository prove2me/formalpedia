-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.TG.expandsAt_of_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:21:23.677863+00:00
-- url     : https://prove2.me/submissions/e438dd8a-2d1b-411e-a386-28b6b2de07fe

import Definitions.hex_1d.hex_2d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaGenLevel
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_89.hex_97.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaGenDiv
import Theorems.hex_ec.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_appLE_res
import Theorems.hex_c2.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_appLE_pull
import Theorems.hex_e2.hex_2a.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_TG_O__thick_28cdaa456271
import Theorems.hex_70.hex_c7.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_app_eq_zero_of_comp
import Theorems.hex_0f.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_app_toW
import Theorems.hex_2a.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_pG_struct
import Theorems.hex_d8.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_thickMap_fst
import Theorems.hex_b8.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_toW_congr
import Theorems.hex_84.hex_0d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_toW_res
import Theorems.hex_d9.hex_95.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_vanish_of_mul
import Theorems.hex_3d.hex_b2.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_mem_finset_inf
import Theorems.hex_69.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_mem_of_finset_inf
import Theorems.hex_06.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_res_val
import Theorems.hex_db.hex_cc.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LBVal_corr_val
import Theorems.hex_d5.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LBVal_pullGen_val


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
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.TG
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
set_option maxHeartbeats 1000000
namespace ReciprocityTheory.ChartRestriction.G.DVR.TG
theorem _root_.solution (U : UnifPre I D A G) [Flat G.hom] {ϖ : R} (hϖ : ϖ ≠ 0) (hI : I = Ideal.span {ϖ})
    (σ τ : H0 U.LG.L 1) (hστ : ∀ j, σ.f j = toW G.hom _ ϖ * τ.f j)
    (f g : ∀ α, D.toPre.SecB 1 α) (hfg : ∀ α j, (f α).f j = toW D.toPre.P.A.hom _ ϖ * (g α).f j)
    (e : ℕ) (h : U.ExpandsAt (e + 1) 1 σ f) : U.ExpandsAt e 1 τ g := by
  classical
  obtain ⟨S, hout, hmain⟩ := h
  have hι : thickMap R I e G ≫ pullback.fst G.hom (thick R I (e + 1)) = pullback.fst G.hom (thick R I e) :=
    thickMap_fst e
  have hq : thickMap R I e G ≫ (U.gt (e + 1)).pG.left = (U.gt e).pG.left := U.gt_q e
  have hJ1 : I ^ (e + 1 + 1) ≤ Ideal.span {ϖ ^ (e + 2)} := by
    rw [hI, Ideal.span_singleton_pow]
  have hJ2 : ϖ ^ (e + 1) ∈ I ^ (e + 1) := by
    rw [hI, Ideal.span_singleton_pow]; exact Ideal.subset_span rfl
  have van : ∀ (V : (thickObj R I (e + 1) G).left.Opens) (y : Γ((thickObj R I (e + 1) G).left, V)),
      toW (X := (thickObj R I (e + 1) G).left) ((fstG I (e + 1) G).left ≫ G.hom) V ϖ * y = 0 →
        (thickMap R I e G).app V y = 0 :=
    fun V y hy => vanish_of_mul G.hom hϖ e hJ1 hJ2 (thickMap R I e G) hι V y hy
  refine ⟨S, fun α hα j => ?_, fun p j₁ jf jt hj hcoh => ?_⟩
  · have h1 := hout α hα j
    erw [hfg α j, map_mul, app_toW, toW_congr (pG_struct _)] at h1
    exact app_eq_zero_of_comp hq _ _ (van _ _ h1)
  ·
    have hfam : ∀ z, (Sum.elim (fun _ : PUnit.{1} => (U.gt e).pG.left)
          (Sum.elim (fun a : S × Fin 4 => (U.gt e).pG.left ≫ D.toPre.famφB a.1.1 a.2)
            (fun a : S × Fin 4 => D.toPre.Oφ (U.gt e).pG a.1.1 a.2))) z =
        thickMap R I e G ≫ (Sum.elim (fun _ : PUnit.{1} => (U.gt (e + 1)).pG.left)
          (Sum.elim (fun a : S × Fin 4 => (U.gt (e + 1)).pG.left ≫ D.toPre.famφB a.1.1 a.2)
            (fun a : S × Fin 4 => D.toPre.Oφ (U.gt (e + 1)).pG a.1.1 a.2))) z := by
      rintro (z | z | z)
      · exact hq.symm
      · show (U.gt e).pG.left ≫ D.toPre.famφB z.1.1 z.2 =
          thickMap R I e G ≫ (U.gt (e + 1)).pG.left ≫ D.toPre.famφB z.1.1 z.2
        rw [← Category.assoc, hq]
      · exact (Oφ_thick U e z.1.1 z.2).symm
    have hcoh1 := fun a b (hab : (Sum.elim (fun _ : PUnit.{1} => (U.gt (e + 1)).pG.left)
          (Sum.elim (fun a : S × Fin 4 => (U.gt (e + 1)).pG.left ≫ D.toPre.famφB a.1.1 a.2)
            (fun a : S × Fin 4 => D.toPre.Oφ (U.gt (e + 1)).pG a.1.1 a.2))) a =
        (Sum.elim (fun _ : PUnit.{1} => (U.gt (e + 1)).pG.left)
          (Sum.elim (fun a : S × Fin 4 => (U.gt (e + 1)).pG.left ≫ D.toPre.famφB a.1.1 a.2)
            (fun a : S × Fin 4 => D.toPre.Oφ (U.gt (e + 1)).pG a.1.1 a.2))) b) =>
      hcoh a b (by rw [hfam a, hfam b, hab])
    have E := hmain p j₁ jf jt hj hcoh1
    have E' : expL U (e + 1) p j₁ S jf jt σ = expR U (e + 1) p j₁ S jf jt f := E
    show expL U e p j₁ S jf jt τ = expR U e p j₁ S jf jt g

    have hι' : thickMap R I e G ≫ (fstG I (e + 1) G).left = (fstG I e G).left := thickMap_fst e
    have hV : U.expW e p j₁ S jf jt ≤ thickMap R I e G ⁻¹ᵁ U.expW (e + 1) p j₁ S jf jt := by
      intro x hx
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hx
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact wchart_le_preimage D.toPre.P.L (thickMap R I e G) (fun _ => (U.gt (e + 1)).pG.left)
          (fun _ => (U.gt e).pG.left) (fun _ => hq.symm) p.1 h1
      · exact wchart_le_preimage U.LG.L (thickMap R I e G) (fun _ => (fstG I (e + 1) G).left)
          (fun _ => (fstG I e G).left) (fun _ => hι'.symm) p.2 h2
      · show (fstG I (e + 1) G).left.base ((thickMap R I e G).base x) ∈
          LB.wchart U.LG.L (fun _ : Fin 1 => 𝟙 G.left) j₁
        rw [← Scheme.Hom.comp_apply, hι']; exact h3
      · refine WeightPf.mem_finset_inf _ _ _ fun α hα => ?_
        have hx' := WeightPf.mem_of_finset_inf h4 hα
        refine ⟨?_, wchart_le_preimage D.toPre.P.L (thickMap R I e G) (D.toPre.Oφ (U.gt (e + 1)).pG α)
          (D.toPre.Oφ (U.gt e).pG α) (fun k => (Oφ_thick U e α k).symm) (jt α) hx'.2⟩
        show (U.gt (e + 1)).pG.left.base ((thickMap R I e G).base x) ∈
          LB.wchart D.toPre.P.L (D.toPre.famφB α) (jf α)
        rw [← Scheme.Hom.comp_apply, hq]; exact hx'.1
    set c1 := toW (X := (thickObj R I (e + 1) G).left) ((fstG I (e + 1) G).left ≫ G.hom)
      (U.expW (e + 1) p j₁ S jf jt) ϖ with hc1
    have hL1 : expL U (e + 1) p j₁ S jf jt σ = c1 * expL U (e + 1) p j₁ S jf jt τ := by
      simp only [expL]
      erw [hστ j₁, map_mul, map_mul, app_toW, toW_res]
      ring
    have hR1 : expR U (e + 1) p j₁ S jf jt f = c1 * expR U (e + 1) p j₁ S jf jt g := by
      simp only [expR, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      erw [hfg α.1 (jf α.1), map_mul, map_mul, app_toW, toW_res, toW_congr (pG_struct _)]
      ring
    have hdiff : c1 * (expL U (e + 1) p j₁ S jf jt τ - expR U (e + 1) p j₁ S jf jt g) = 0 := by
      rw [mul_sub, ← hL1, ← hR1, E', sub_self]
    have hvan := van _ _ hdiff
    have hres : (thickMap R I e G).appLE _ _ hV
        (expL U (e + 1) p j₁ S jf jt τ - expR U (e + 1) p j₁ S jf jt g) = 0 := by
      show ((thickMap R I e G).app _ ≫ (thickObj R I e G).left.presheaf.map (homOfLE hV).op).hom _ = 0
      rw [CommRingCat.comp_apply, hvan, map_zero]
    have h0w : U.expW e p j₁ S jf jt ≤ thickMap R I e G ⁻¹ᵁ
        (LB.div (D.toPre.P.L.pull (U.gt (e + 1)).pG.left) (U.LG.L.pull (fstG I (e + 1) G).left)).U p :=
      fun x hx => (inf_le_left.trans inf_le_left :
        U.expW (e + 1) p j₁ S jf jt ≤ (LB.div (D.toPre.P.L.pull (U.gt (e + 1)).pG.left)
          (U.LG.L.pull (fstG I (e + 1) G).left)).U p) (hV hx)
    have hL2 : (thickMap R I e G).appLE _ _ hV (expL U (e + 1) p j₁ S jf jt τ) = expL U e p j₁ S jf jt τ := by
      simp only [expL, map_mul, map_pow]
      congr 1
      · congr 1
        rw [WeightPf.res_val, appLE_res (thickMap R I e G) hV _ h0w]
        exact congrArg Units.val (U.w_compat e p (U.expW e p j₁ S jf jt) h0w (inf_le_left.trans inf_le_left))
      · exact appLE_pull _ _ _ hι' hV _ _ _
    have ht : ∀ α : S, (thickMap R I e G).appLE _ _ hV
        (res (U.expWeight_le_chart_weight (e + 1) p j₁ jf jt α.2) (((U.gt (e + 1)).t α.1).s (jt α.1))).val =
        (res (U.expWeight_le_chart_weight e p j₁ jf jt α.2) (((U.gt e).t α.1).s (jt α.1))).val := by
      intro α
      have hfun : (fun k => thickMap R I e G ≫ D.toPre.Oφ (U.gt (e + 1)).pG α.1 k) =
          D.toPre.Oφ (U.gt e).pG α.1 := funext (Oφ_thick U e α.1)
      have hW : U.expW e p j₁ S jf jt ≤
          LB.wchart D.toPre.P.L (fun k => thickMap R I e G ≫ D.toPre.Oφ (U.gt (e + 1)).pG α.1 k) (jt α.1) := by
        rw [hfun]; exact U.expWeight_le_chart_weight e p j₁ jf jt α.2
      have hcohE : ∀ k1 k2, D.toPre.Oφ (U.gt e).pG α.1 k1 = D.toPre.Oφ (U.gt e).pG α.1 k2 →
          jt α.1 k1 = jt α.1 k2 :=
        fun k1 k2 h => hcoh (Sum.inr (Sum.inr (α, k1))) (Sum.inr (Sum.inr (α, k2))) h
      have C2 := LBVal.corr_val D.toPre.P.L _ _ _ _ _ _ (U.gt_t e α.1) (jt α.1) (jt α.1)
        (fun k1 k2 h => hcohE k1 k2 ((Oφ_thick U e α.1 k1).symm.trans (h.trans (Oφ_thick U e α.1 k2)))) hcohE
        (fun k k' h => hcohE k k' ((Oφ_thick U e α.1 k).symm.trans h)) (U.expW e p j₁ S jf jt)
        (le_inf hW (U.expWeight_le_chart_weight e p j₁ jf jt α.2))
      show ((thickObj R I (e + 1) G).left.presheaf.map (homOfLE (U.expWeight_le_chart_weight (e + 1) p j₁ jf jt α.2)).op ≫
          (thickMap R I e G).appLE _ _ hV).hom (((U.gt (e + 1)).t α.1).s (jt α.1)).val =
        ((thickObj R I e G).left.presheaf.map (homOfLE (U.expWeight_le_chart_weight e p j₁ jf jt α.2)).op).hom
          (((U.gt e).t α.1).s (jt α.1)).val
      erw [Scheme.Hom.map_appLE]
      rw [← LBVal.pullGen_val (L := D.toPre.P.L) _ _ ((U.gt (e + 1)).t α.1) (thickMap R I e G) (jt α.1) _ hW]
      exact C2
    have hR2 : (thickMap R I e G).appLE _ _ hV (expR U (e + 1) p j₁ S jf jt g) = expR U e p j₁ S jf jt g := by
      simp only [expR, map_sum, map_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      congr 1
      · exact appLE_pull _ _ _ hq hV _ _ _
      · exact ht α
    rw [map_sub, hL2, hR2, sub_eq_zero] at hres
    exact hres
end ReciprocityTheory.ChartRestriction.G.DVR.TG
