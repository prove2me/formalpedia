-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.mulNFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:50:59.667437+00:00
-- url     : https://prove2.me/submissions/0e743f6b-7c44-46f4-ad33-b5acba4a1c49

import Definitions.hex_68.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsSymLiftCore
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
import Definitions.hex_3a.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LevClauses
import Theorems.hex_7b.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isOpen_component
import Theorems.hex_8d.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_moduli_noeth
import Theorems.hex_5a.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GV_inv
import Theorems.hex_98.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_inv
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ce.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_dim_of_preconnected
import Theorems.hex_a8.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sab
import Theorems.hex_0e.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_of_iso
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_86.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_kTriv_pull
import Theorems.hex_b3.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_relAmple_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} (Xo : Moduli D l)
set_option backward.isDefEq.respectTransparency false
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (hM : MulNSt) {N : ℕ} (hN : 1 ≤ N) :
    IsFinite (mulA Xo.univ.t.G N).left ∧ Flat (mulA Xo.univ.t.G N).left ∧ Surjective (mulA Xo.univ.t.G N).left := by
  have := moduli_noeth Xo
  have loc : ∀ y : Xo.univ.t.G.left, ∃ (Y : Scheme.{0}) (φ : Y ⟶ Xo.univ.t.G.left) (m : Y ⟶ Y), IsOpenImmersion φ ∧ (∃ z : Y, φ z = y) ∧
      IsPullback φ m (mulA Xo.univ.t.G N).left φ ∧ IsFinite m ∧ Flat m ∧ Surjective m := fun y => by
    obtain ⟨U, hU, hy, -⟩ := exists_isAffineOpen_mem_and_subset (X := Xo.X) (U := ⊤) (x := Xo.univ.t.G.hom y) trivial
    have : IsAffine U := hU
    have : IsNoetherian U.toScheme := {}
    have : NoetherianSpace U.toScheme := inferInstance
    let V : U.toScheme.Opens := ⟨_, isOpen_component (X := U.toScheme) ⟨_, hy⟩⟩
    have : ConnectedSpace V.toScheme := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    obtain ⟨t, ⟨m⟩⟩ := exists_sab (V.ι ≫ U.ι) Xo.univ.t
    have := t.semi.smooth
    have := t.semi.geomConnected
    obtain ⟨w, gw', -⟩ := m.lin
    have : ConnectedSpace t.G.left := GeometricallyConnected.connectedSpace t.G.hom t.G.hom.isOpenMap
    obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback m.cart.1 y ⟨⟨_, hy⟩, mem_connectedComponent⟩ rfl
    obtain ⟨d, hd⟩ := exists_dim_of_preconnected t.G.hom z
    obtain ⟨-, ws, gs', -⟩ := t.sym
    obtain ⟨a, b, c, -⟩ := hM _
      { A := t.G, g := d, smoothDim := hd, L := t.PP.L, isLB := t.PP.isLB
        ample := relAmple_pull m.cart.1 Xo.univ.t.PP.isLB t.PP.isLB ((isGen_iff w).1 gw') U hU (fun y => (V.ι y).2) Xo.univ.ample
        ktriv := kTriv_pull m.cart Xo.univ.t.PP.isLB t.PP.isLB ((isGen_iff w).1 gw') Xo.univ.ktriv
        isAb := ⟨inferInstance, inferInstance, MorphismProperty.of_isPullback (P := @IsProper) m.cart.1 Xo.univ.proper, ‹_›⟩
        rigid := ⟨t.PP.rig, t.PP.rigGen⟩
        sym := fun _ => ⟨⊤, trivial, gen_of_iso ((isGen_iff ws).1 gs') _⟩ } N hN
    have sq : m.φ ≫ (mulA Xo.univ.t.G N).left = (mulA t.G N).left ≫ m.φ := by
      have e := congrArg (fun q => q.left) (map_pow (pushHom m.cart t.G) (𝟙 t.G) N)
      have e' := congrArg (fun q => q.left) (MonObj.comp_pow (𝟙 Xo.univ.t.G) N (pushHom m.cart t.G (𝟙 t.G)))
      rw [Category.comp_id] at e'
      exact (congrArg (· ≫ _) (Category.id_comp m.φ).symm).trans (e'.trans e.symm)
    exact ⟨_, m.φ, _, MorphismProperty.of_isPullback (P := @IsOpenImmersion) m.cart.1.flip inferInstance, ⟨z, hz⟩,
      (IsPullback.of_bot (by rw [Over.w, Over.w]; exact m.cart.1) sq m.cart.1), a, b, c⟩
  choose Y φ m o c H a b s using loc
  let 𝒰 : Xo.univ.t.G.left.OpenCover := Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) _ Y φ (fun y => ⟨y, c y⟩) o
  have key : ∀ (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtTarget P], (∀ y, P (m y)) → P (mulA Xo.univ.t.G N).left :=
    fun P _ h => IsZariskiLocalAtTarget.of_openCover (𝒰 := 𝒰) fun y =>
      show P (pullback.snd (mulA Xo.univ.t.G N).left (φ y)) from
        (H y).isoPullback_inv_snd ▸ (P.cancel_left_of_respectsIso (H y).isoPullback.inv (m y)).2 (h y)
  exact ⟨key @IsFinite.{0} a, key @Flat.{0} b, key @Surjective.{0} s⟩
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
