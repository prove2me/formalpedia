-- Prove2me | solution 1 for Formalism.L2.Geo.formsTieX_of_cusp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T19:54:54.404151+00:00
-- url     : https://prove2.me/submissions/3befc5a4-4622-424f-947b-2291de181ce4

import Definitions.hex_e9.hex_94.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedN
import Definitions.hex_ac.hex_00.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_ClsSum
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedP
import Theorems.hex_12.hex_17.Thm_Formalism_L2_Geo_mem_global_sections_transport
import Theorems.hex_eb.hex_71.Thm_Formalism_L2_Geo_vanish_transport
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_90.hex_0c.Thm_Formalism_L2_Geo_datW_N


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Geo
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type}
namespace Formalism.L2.Geo
theorem _root_.solution (X : DivX D) (F : ShimFam D X.geo X.Lev)
    (ePl : ∀ (p : ℕ) [Fact p.Prime], X.PlP p ≃ PlL D p)
    (eC : ∀ j, 1 ≤ j → j ≤ D.R.m → X.Comp j ≃ (F.U (datW D F.κg j)).Comp)
    (hT : TiedX (jC := F.jC) (ng := F.ng) X F.levPr F.levPr_prime F.κg ePl F.U eC)
    (hC : CuspTieX X) : FormsTieX X F eC := by
  intro j h1 h2 w _hn hw c x
  set U := F.U (datW D F.κg j) with hU
  have hwt : (fun τ i => DV.kapW D j τ (Fin.cast (datW_N D F.κg j) i)) = wtOfN (datW D F.κg j).N w := by
    funext τ i
    rw [← hw]
    rfl
  have hFn : ∀ c0 : X.Comp j, X.geo.Fn (X.Yv j c0) = X.geo.Fn (U.alg.Yv (eC j h1 h2 c0)) := fun c0 => by
    rw [hT.geo.yv j h1 h2 c0]
  let t : ∀ c0 : X.Comp j, X.geo.Fn (U.alg.Yv (eC j h1 h2 c0)) := fun c0 => cast (hFn c0) (X.iMj j c0 x)
  have ht : ∀ c0, HEq (t c0) (X.iMj j c0 x) := fun c0 => cast_heq _ _
  let s : ∀ c' : U.Comp, X.geo.Fn (U.alg.Yv c') := fun c' =>
    (eC j h1 h2).apply_symm_apply c' ▸ t ((eC j h1 h2).symm c')
  have hs : ∀ c', HEq (s c') (X.iMj j ((eC j h1 h2).symm c') x) := fun c' => by
    refine HEq.trans ?_ (ht _)
    have key : ∀ {a b : U.Comp} (h : a = b) (v : X.geo.Fn (U.alg.Yv a)),
        HEq (h ▸ v : X.geo.Fn (U.alg.Yv b)) v := by
      intro a b h v; subst h; rfl
    exact key _ _
  have hmem : ∀ c', s c' ∈ X.geo.H0 (U.alg.Yv c') (U.alg.Lw c' (wtOfN (datW D F.κg j).N w)) ∧
      X.geo.vanishOn (U.alg.Yv c') (U.alg.Lw c' (wtOfN (datW D F.κg j).N w)) (s c') (U.alg.Ybd c') := by
    intro c'
    have hyv := hT.geo.yv j h1 h2 ((eC j h1 h2).symm c')
    rw [Equiv.apply_symm_apply] at hyv
    have hlw := hT.geo.lw j h1 h2 ((eC j h1 h2).symm c') (DV.kapW D j)
    have hbd := hT.geo.ybd j h1 h2 ((eC j h1 h2).symm c')
    rw [hwt] at hlw
    have e1 : HEq (U.alg.Lw (eC j h1 h2 ((eC j h1 h2).symm c')) (wtOfN (datW D F.κg j).N w))
        (U.alg.Lw c' (wtOfN (datW D F.κg j).N w)) := by rw [Equiv.apply_symm_apply]
    have e2 : HEq (U.alg.Ybd (eC j h1 h2 ((eC j h1 h2).symm c'))) (U.alg.Ybd c') := by rw [Equiv.apply_symm_apply]
    exact ⟨mem_global_sections_transport X.geo hyv (hlw.trans e1) (X.iMj_mem j _ x) (hs c').symm,
      vanish_transport X.geo hyv (hlw.trans e1) (hbd.trans e2) (hC j h1 h2 _ x) (hs c').symm⟩
  have hspan := F.forms.cmp_span j h1 h2 w s hmem
  have hmap := Submodule.mem_map_of_mem (f := LinearMap.proj (R := D.what₂.LL)
    (φ := fun c' : U.Comp => X.geo.Fn (U.alg.Yv c')) (eC j h1 h2 c)) hspan
  rw [Submodule.map_span] at hmap
  refine ⟨s (eC j h1 h2 c), ?_, ?_⟩
  · refine (Submodule.span_mono ?_) hmap
    rintro _ ⟨_, ⟨G, rfl⟩, rfl⟩
    exact ⟨G, rfl⟩
  · refine HEq.trans ?_ (hs _).symm
    rw [Equiv.symm_apply_apply]
end Formalism.L2.Geo
