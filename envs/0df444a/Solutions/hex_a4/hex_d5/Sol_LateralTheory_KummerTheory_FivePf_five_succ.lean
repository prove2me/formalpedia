-- Prove2me | solution 1 for LateralTheory.KummerTheory.FivePf.five_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:40:33.52825+00:00
-- url     : https://prove2.me/submissions/2234e8d0-3c54-4a91-920e-536ed9195195

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_d9.hex_b7.Def_Development_EtaleCohomology_KummerTheory_FivePf
import Theorems.hex_ea.hex_a1.Thm_LateralTheory_KummerTheory_FivePf_mapc
import Theorems.hex_22.hex_ee.Thm_LateralTheory_KummerTheory_FivePf_natap
import Theorems.hex_f5.hex_35.Thm_LateralTheory_KummerTheory_FivePf_commap
import Theorems.hex_70.hex_63.Thm_P2M_LateralTheory_KummerTheory_FivePf_nat__6e1723f96b8f
import Theorems.hex_ff.hex_cf.Thm_LateralTheory_KummerTheory_FivePf_push

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.FivePf
open LateralTheory.KummerTheory.ContCut
variable {K : Type 1} [Category.{0} K]
variable {J : Type} [SmallCategory J] {D : J ⥤ K}
namespace LateralTheory.KummerTheory.FivePf
theorem _root_.solution [IsFiltered J] (X U V W : ℤ → K ⥤ AddCommGrpCat.{1}) (S : MVSeq X U V W) (c : Cocone D)
    (hU : ∀ n, Lim (U n) c) (hV : ∀ n, Lim (V n) c) (hW : ∀ n, Lim (W n) c) (m : ℤ) : Lim (X (m + 1)) c := by
  constructor
  · intro x
    obtain ⟨j1, u, hu⟩ := (hU (m + 1)).1 (((S.f (m + 1)).app c.pt).hom x)
    obtain ⟨j2, v, hv⟩ := (hV (m + 1)).1 (((S.g (m + 1)).app c.pt).hom x)
    obtain ⟨k, g1, g2, -⟩ := IsFilteredOrEmpty.cocone_objs j1 j2
    have e0 : ((W (m + 1)).map (c.ι.app k)).hom
        (((S.a (m + 1)).app (D.obj k)).hom (((U (m + 1)).map (D.map g1)).hom u) -
          ((S.b (m + 1)).app (D.obj k)).hom (((V (m + 1)).map (D.map g2)).hom v)) = 0 := by
      rw [map_sub, ← natι (S.a (m + 1)), ← natι (S.b (m + 1)), push, push, hu, hv, commap, sub_self]
    obtain ⟨k2, f2, h2⟩ := (hW (m + 1)).2 k _ e0
    rw [map_sub, ← natap (S.a (m + 1)), ← natap (S.b (m + 1)), sub_eq_zero] at h2
    obtain ⟨x', hx1, hx2⟩ := S.exUV (m + 1) (D.obj k2) _ _ h2
    obtain ⟨xi, hxi⟩ : ∃ xi : (X (m + 1)).obj c.pt, xi = ((X (m + 1)).map (c.ι.app k2)).hom x' := ⟨_, rfl⟩
    have hfd : ((S.f (m + 1)).app c.pt).hom (x - xi) = 0 := by
      rw [map_sub, hxi, natι (S.f (m + 1)), hx1, push, push, hu, sub_self]
    have hgd : ((S.g (m + 1)).app c.pt).hom (x - xi) = 0 := by
      rw [map_sub, hxi, natι (S.g (m + 1)), hx2, push, push, hv, sub_self]
    obtain ⟨w, hw⟩ := S.exX m c.pt _ hfd hgd
    obtain ⟨j3, w0, hw0⟩ := (hW m).1 w
    obtain ⟨k4, g3, g4, -⟩ := IsFilteredOrEmpty.cocone_objs k2 j3
    refine ⟨k4, ((X (m + 1)).map (D.map g3)).hom x' + ((X (m + 1)).map (D.map g4)).hom (((S.δ m).app (D.obj j3)).hom w0), ?_⟩
    rw [map_add, push, push, ← natι (S.δ m), hw0, hw, ← hxi]
    exact add_sub_cancel _ _
  · intro j y hy
    have hfy : ((U (m + 1)).map (c.ι.app j)).hom (((S.f (m + 1)).app (D.obj j)).hom y) = 0 := by
      rw [← natι (S.f (m + 1)), hy, map_zero]
    obtain ⟨k1, f1, h1⟩ := (hU (m + 1)).2 j _ hfy
    have hgy : ((V (m + 1)).map (c.ι.app k1)).hom
        (((V (m + 1)).map (D.map f1)).hom (((S.g (m + 1)).app (D.obj j)).hom y)) = 0 := by
      rw [push, ← natι (S.g (m + 1)), hy, map_zero]
    obtain ⟨k2, f2, h2⟩ := (hV (m + 1)).2 k1 _ hgy
    have hf1 : ((S.f (m + 1)).app (D.obj k2)).hom (((X (m + 1)).map (D.map (f1 ≫ f2))).hom y) = 0 := by
      rw [natap, D.map_comp, ← mapc, h1, map_zero]
    have hg1 : ((S.g (m + 1)).app (D.obj k2)).hom (((X (m + 1)).map (D.map (f1 ≫ f2))).hom y) = 0 := by
      rw [natap, D.map_comp, ← mapc, h2]
    obtain ⟨w, hw⟩ := S.exX m (D.obj k2) _ hf1 hg1
    have hdw : ((S.δ m).app c.pt).hom (((W m).map (c.ι.app k2)).hom w) = 0 := by
      rw [natι (S.δ m), hw, push, hy]
    obtain ⟨u, v, huv⟩ := (S.exW m c.pt _).1 hdw
    obtain ⟨j1, u0, hu0⟩ := (hU m).1 u
    obtain ⟨j2, v0, hv0⟩ := (hV m).1 v
    obtain ⟨k3, g1, g2, -⟩ := IsFilteredOrEmpty.cocone_objs j1 j2
    obtain ⟨k4, g3, g4, -⟩ := IsFilteredOrEmpty.cocone_objs k2 k3
    have he : ((W m).map (c.ι.app k4)).hom (((W m).map (D.map g3)).hom w -
        (((S.a m).app (D.obj k4)).hom (((U m).map (D.map (g1 ≫ g4))).hom u0) -
          ((S.b m).app (D.obj k4)).hom (((V m).map (D.map (g2 ≫ g4))).hom v0))) = 0 := by
      rw [map_sub, map_sub, push, ← natι (S.a m), ← natι (S.b m), push, push, hu0, hv0, huv, sub_self]
    obtain ⟨k5, g5, h5⟩ := (hW m).2 k4 _ he
    rw [map_sub, sub_eq_zero, mapc, map_sub, ← natap (S.a m), ← natap (S.b m)] at h5
    refine ⟨k5, (f1 ≫ f2) ≫ g3 ≫ g5, ?_⟩
    rw [D.map_comp, ← mapc, ← hw, ← natap (S.δ m), D.map_comp, h5]
    exact (S.exW m _ _).2 ⟨_, _, rfl⟩
end LateralTheory.KummerTheory.FivePf
