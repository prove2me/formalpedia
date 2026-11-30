-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Chart.isLieBasis_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:26:02.798223+00:00
-- url     : https://prove2.me/submissions/81116c9b-9663-4d82-8bdb-8a54ffd89923

import Definitions.hex_e8.hex_36.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsSecNeObj
import Definitions.hex_11.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushRProdPtsResP
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_13.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaArc
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Theorems.hex_96.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_Chart_eq_of_loc
import Theorems.hex_36.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieComb_iff
import Theorems.hex_6e.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isTan_iff
import Theorems.hex_e3.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isTan_iff_tanS
import Theorems.hex_d5.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_inj
import Theorems.hex_67.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_prodPts_resP
import Theorems.hex_ca.hex_1a.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_resP
import Theorems.hex_40.hex_59.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_spMap
import Theorems.hex_6a.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_Chart_res_scale
import Theorems.hex_c8.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_Chart_scaleS_one
import Theorems.hex_5f.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Chart_scale_prodPts
import Theorems.hex_33.hex_52.Thm_ReciprocityTheory_ChartRestriction_G_Chart_scale_scale
import Theorems.hex_e2.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_id
import Theorems.hex_e2.hex_83.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tanS_prodPts
import Theorems.hex_3c.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tanS_restrict
import Theorems.hex_8d.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tanS_scale
import Theorems.hex_48.hex_55.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tan_prime_uniq
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Chart
attribute [local instance] Over.cartesianMonoidalCategory
namespace ReciprocityTheory.ChartRestriction.G.Chart
theorem _root_.solution {S : Type} [CommRing S] {G : Over (Spec (CommRingCat.of S))} [GrpObj G] [IsCommMonObj G] [Smooth G.hom]
    (hadd : ∀ (a b : S) (w : sp (R₀ := S) (DualNumber S) ⟶ G), IsTan w →
      spMap (scaleD (a + b)) ≫ w = (spMap (scaleD a) ≫ w) * (spMap (scaleD b) ≫ w)) {d : ℕ} {u : Fin d → (Geo.Tor.epsR S ⟶ G)}
    (hT : ∀ i, IsTan (u i)) (hu : ∀ (p : Ideal S) [p.IsPrime], Geo.Tor.IsLieBasis (G := Gp (G := G) p) fun i => resP p (u i)) :
    Geo.Tor.IsLieBasis u := by
  have : ∀ s : S, Smooth (Gs G s).hom := fun s => show Smooth (pullback.snd G.hom _) from inferInstance
  have add : ∀ a b : Fin d → S, prodPts (a + b) u = prodPts a u * prodPts b u := fun a b => by
    simp only [prodPts, List.prod_ofFn, Pi.add_apply, hadd _ _ _ (hT _), Finset.prod_mul_distrib]
  refine ⟨fun i => (isTan_iff _).1 (hT i), fun w hw => ?_⟩
  have hw' : IsTan w := (isTan_iff _).2 hw
  let I : Ideal S :=
    { carrier := {t | ∃ a, spMap (scaleD t) ≫ w = prodPts a u}
      add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [hadd _ _ _ hw', ha, hb, add]⟩
      zero_mem' := ⟨0, by
        have h₁ := hadd 0 0 w hw'
        have h₂ := add 0 0
        rw [add_zero] at h₁ h₂
        rw [mul_eq_left.1 h₁.symm, mul_eq_left.1 h₂.symm]⟩
      smul_mem' := fun r t ⟨a, ha⟩ => ⟨r • a, by
        rw [← scale_prodPts, ← ha]; exact (scale_scale (S := S) r t w).symm⟩ }
  have top : I = ⊤ := by
    by_contra hne
    obtain ⟨p, hp, hI⟩ := Ideal.exists_le_maximal I hne
    obtain ⟨c, hc, -⟩ := (hu p).2 (resP p w) ((isTan_iff _).1 ((isTan_iff_tanS p _).2 (by
      rw [pushR_resP]; exact tanS_restrict _ hw')))
    obtain ⟨⟨q, hq⟩, hqi⟩ := IsLocalization.exist_integer_multiples p.primeCompl (Finset.univ : Finset (Fin d)) c
    choose a ha using fun i => hqi i (Finset.mem_univ _)
    have e : spMap (dualMapS (Algebra.ofId S (Localization.AtPrime p))) ≫ (spMap (scaleD q) ≫ w) =
        spMap (dualMapS (Algebra.ofId S (Localization.AtPrime p))) ≫ prodPts a u := by
      rw [← pushR_prodPts_resP, show (fun i => algebraMap S (Localization.AtPrime p) (a i)) =
        algebraMap S (Localization.AtPrime p) q • c from funext fun i => (ha i).trans (Algebra.smul_def _ _),
        ← scale_prodPts, ← (isLieComb_iff _ _ _).1 hc, pushR_spMap, pushR_resP]
      exact res_scale (Algebra.ofId S (Localization.AtPrime p)) q w
    obtain ⟨r, hr, hs⟩ := tan_prime_uniq p (w := (spMap (scaleD q) ≫ w) * (prodPts a u)⁻¹) (by
      rw [TanS, MonObj.comp_mul, GrpObj.comp_inv, show spMap (TrivSqZeroExt.fstHom S S S) ≫ spMap (scaleD q) ≫ w = 1 from
        tanS_scale (S := S) q hw', show spMap (TrivSqZeroExt.fstHom S S S) ≫ prodPts a u = 1 from tanS_prodPts a hT,
        inv_one, _root_.mul_one]) (by rw [MonObj.comp_mul, GrpObj.comp_inv, e, mul_inv_cancel])
    rw [MonObj.comp_mul, GrpObj.comp_inv, mul_inv_eq_one] at hs
    exact p.primeCompl.mul_mem hr hq (hI ⟨r • a, (scale_scale (S := S) r q w).symm.trans (hs.trans (scale_prodPts r a u))⟩)
  obtain ⟨a, ha⟩ : (1 : S) ∈ I := top ▸ Submodule.mem_top
  have e : w = prodPts a u := by
    rw [← ha, show scaleD (1 : S) = AlgHom.id S _ from scaleS_one (S := S), spMap_id, Category.id_comp]
  refine ⟨a, (isLieComb_iff _ _ _).2 e, fun b hb => funext fun i => ?_⟩
  refine eq_of_loc fun p _ => ?_
  have k : prodPts (fun i => algebraMap S (Localization.AtPrime p) (b i)) (fun i => resP p (u i)) =
      prodPts (fun i => algebraMap S (Localization.AtPrime p) (a i)) (fun i => resP p (u i)) := by
    apply pushR_inj G
    rw [pushR_prodPts_resP, pushR_prodPts_resP, ← e, ← (isLieComb_iff _ _ _).1 hb]
  have t : Geo.Tor.IsTangent (prodPts (fun i => algebraMap S (Localization.AtPrime p) (b i)) fun i => resP p (u i)) :=
    (isTan_iff _).1 (tanS_prodPts _ fun i => (isTan_iff _).2 ((hu p).1 i))
  exact congrFun (((hu p).2 _ t).unique ((isLieComb_iff _ _ _).2 rfl) ((isLieComb_iff _ _ _).2 k)) i
end ReciprocityTheory.ChartRestriction.G.Chart
