-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.loc_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:24:24.503157+00:00
-- url     : https://prove2.me/submissions/94b30a81-bb6c-4174-b92d-1684e1f4fbce

import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_e8.hex_36.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsSecNeObj
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_bf.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gs_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_70.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_comp
import Theorems.hex_13.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_add
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_ee.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_constFn
import Theorems.hex_b1.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_mul
import Theorems.hex_a8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_one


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
variable {S T : Type} [CommRing S] [CommRing T] [Algebra S T] (Sg : Submonoid S) [IsLocalization Sg T] {X X' : Scheme.{0}}
  {p : X ⟶ Sp S} {p' : X' ⟶ Sp T} {φ : X' ⟶ X} (H : IsPullback φ p' p (spMap (algebraMap S T)))
include H
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {V : X.Opens} (hV : IsAffineOpen V) (x : Γ(X', φ ⁻¹ᵁ V)) : ∃ s ∈ Sg, ∃ y : Γ(X, V),
    ∀ z, φ z ∈ V → gs φ z V y = cst (φ ≫ p) z s * gs (𝟙 X') z _ x := by
  have po := (isIso_pushoutSection_iff H (US := ⊤) (UT := ⊤) (UX := V) le_top le_top (UY := φ ⁻¹ᵁ V) (by simp)).1
    (isIso_pushoutSection_of_isAffineOpen H _ _ _ (isAffineOpen_top _) (isAffineOpen_top _) hV)
  have hx : x ∈ (⊤ : Subring Γ(X', φ ⁻¹ᵁ V)) := trivial
  rw [← CommRingCat.closure_range_union_range_eq_top_of_isPushout po] at hx
  have one : ∀ z, φ z ∈ V → gs φ z V 1 = 1 := fun z hz => by rw [gs_eq φ z V hz, map_one, map_one]
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨d, rfl⟩ | ⟨c, rfl⟩
    · exact ⟨1, Sg.one_mem, d, fun z hz => by
        rw [cst_one, _root_.one_mul]
        exact ((gs_appLE φ V _ _ (𝟙 X') z hz d).trans (by rw [Category.id_comp])).symm⟩
    · obtain ⟨⟨a, s⟩, e⟩ := IsLocalization.surj Sg ((Scheme.ΓSpecIso (CommRingCat.of T)).hom.hom c)
      refine ⟨s, s.2, constFn p V a, fun z hz => ?_⟩
      have e₁ : gs (𝟙 X') z _ ((p'.appLE ⊤ (φ ⁻¹ᵁ V) le_top).hom c) =
          cst p' z ((Scheme.ΓSpecIso (CommRingCat.of T)).hom.hom c) := by
        rw [cst, Iso.hom_inv_id_apply]
        exact (gs_appLE p' ⊤ _ _ (𝟙 X') z hz c).trans (by rw [Category.id_comp])
      rw [gs_constFn p V φ z hz, H.w, cst_comp, cst_comp, ← e, cst_mul, mul_comm]
      exact congrArg₂ (· * ·) rfl e₁.symm
  | zero => exact ⟨1, Sg.one_mem, 0, fun z hz => by rw [gs_zero φ z V hz, gs_zero (𝟙 X') z _ hz, mul_zero]⟩
  | one => exact ⟨1, Sg.one_mem, 1, fun z hz => by
      rw [one z hz, cst_one, _root_.one_mul, gs_eq (𝟙 X') z _ hz, map_one, map_one]⟩
  | add x x' _ _ h h' =>
    obtain ⟨s, hs, y, e⟩ := h
    obtain ⟨s', hs', y', e'⟩ := h'
    refine ⟨s * s', Sg.mul_mem hs hs', constFn p V s' * y + constFn p V s * y', fun z hz => ?_⟩
    rw [gs_add φ z V hz, gs_mul φ z V hz, gs_mul φ z V hz, gs_constFn p V φ z hz, gs_constFn p V φ z hz, e z hz, e' z hz,
      gs_add (𝟙 X') z _ hz, cst_mul]
    ring
  | neg x _ h =>
    obtain ⟨s, hs, y, e⟩ := h
    refine ⟨s, hs, -y, fun z hz => ?_⟩
    have := e z hz
    rw [gs_eq φ z V hz, gs_eq (𝟙 X') z _ hz] at this ⊢
    rw [map_neg, map_neg, this, map_neg, map_neg, mul_neg]
  | mul x x' _ _ h h' =>
    obtain ⟨s, hs, y, e⟩ := h
    obtain ⟨s', hs', y', e'⟩ := h'
    refine ⟨s * s', Sg.mul_mem hs hs', y * y', fun z hz => ?_⟩
    rw [gs_mul φ z V hz, e z hz, e' z hz, gs_mul (𝟙 X') z _ hz, cst_mul]
    ring
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
