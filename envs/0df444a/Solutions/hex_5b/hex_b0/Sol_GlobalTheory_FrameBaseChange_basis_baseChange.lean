-- Prove2me | solution 1 for GlobalTheory.FrameBaseChange.basis_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:15:33.238231+00:00
-- url     : https://prove2.me/submissions/7108a08e-4828-4f74-8681-3a2b9a804e33

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_b3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GlobalBasisAlgebra
import Definitions.hex_1c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBaseChangeEigenBasis
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_44.hex_dd.Thm_GlobalTheory_exists_isLieBasis_baseChange
import Theorems.hex_00.hex_b0.Thm_ReciprocityTheory_ChartRestriction_G_Chart_comb_push
import Theorems.hex_de.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tan_push
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.FrameBaseChange
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
private theorem isTangent_iff_isTanAt_of_isGrpPullback {S : Type} [CommRing S] {x : Sp S ⟶ Xo.X} {G' : Over (Sp S)} [GrpObj G']
    {φ : G'.left ⟶ Xo.univ.t.G.left} (h : IsGrpPullback G' Xo.univ.t.G x φ) (w : epsR S ⟶ G') :
    IsTangent w ↔ IsTanAt x (w.left ≫ φ) := by
  rw [Chart.tan_push h w]
  have hw1 : (w.left ≫ φ) ≫ Xo.univ.t.G.hom = spMap (algebraMap S (DualNumber S)) ≫ x := by
    rw [Category.assoc, h.1.w, ← Category.assoc, Over.w w]
    rfl
  exact ⟨fun h2 => ⟨hw1, h2⟩, fun h2 => h2.2⟩
private theorem isLieComb_iff_isCombAt_of_isGrpPullback {S : Type} [CommRing S] {x : Sp S ⟶ Xo.X} {G' : Over (Sp S)} [GrpObj G']
    {φ : G'.left ⟶ Xo.univ.t.G.left} (h : IsGrpPullback G' Xo.univ.t.G x φ) {n : ℕ} (c : Fin n → S)
    (v : Fin n → (epsR S ⟶ G')) (w : epsR S ⟶ G') :
    IsLieComb c v w ↔ IsCombAt x (fun i => (v i).left ≫ φ) c (w.left ≫ φ) := by
  rw [Chart.comb_push h c v w]
  rfl
private theorem exists_tangent_lift_of_isGrpPullback {S : Type} [CommRing S] {x : Sp S ⟶ Xo.X} {G' : Over (Sp S)} [GrpObj G']
    {φ : G'.left ⟶ Xo.univ.t.G.left} (h : IsGrpPullback G' Xo.univ.t.G x φ)
    (w : Sp (DualNumber S) ⟶ Xo.univ.t.G.left) (hw : IsTanAt x w) : ∃ w' : epsR S ⟶ G', w'.left ≫ φ = w :=
  ⟨Over.homMk (h.1.lift w (spMap (algebraMap S (DualNumber S))) hw.1) (h.1.lift_snd _ _ _), h.1.lift_fst _ _ _⟩
variable {T : Type} [CommRing T] {x : Sp T ⟶ Xo.X}
end GlobalTheory.FrameBaseChange
namespace GlobalTheory
open FrameBaseChange
end GlobalTheory
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FrameBaseChange
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
namespace GlobalTheory.FrameBaseChange
theorem _root_.solution {S T : Type} [CommRing S] [CommRing T] (ψ : S →+* T) (x : Sp S ⟶ Xo.X) {n : ℕ}
    (u : Fin n → (Sp (DualNumber S) ⟶ Xo.univ.t.G.left)) (hu : ∀ i, IsTanAt x (u i))
    (hb : ∀ w, IsTanAt x w → ∃! a : Fin n → S, IsCombAt x u a w) :
    (∀ i, IsTanAt (spMap ψ ≫ x) (spMap (dualMap ψ) ≫ u i)) ∧
    ∀ w, IsTanAt (spMap ψ ≫ x) w →
      ∃! a : Fin n → T, IsCombAt (spMap ψ ≫ x) (fun i => spMap (dualMap ψ) ≫ u i) a w := by
  classical
  have hS := isGrpPullback_pullback Xo.univ.t.G x
  have hT0 := isGrpPullback_pullback ((Over.pullback x).obj Xo.univ.t.G) (spMap ψ)
  have hT := hT0.comp hS
  have hsm : Smooth ((Over.pullback x).obj Xo.univ.t.G).hom := by
    have := Xo.univ.t.semi.smooth
    exact inferInstanceAs (Smooth (pullback.snd Xo.univ.t.G.hom x))
  choose vS hvS using fun i => exists_tangent_lift_of_isGrpPullback hS (u i) (hu i)
  have e1 : (fun i => (vS i).left ≫ pullback.fst Xo.univ.t.G.hom x) = u := funext hvS
  have hv : IsLieBasis vS := by
    refine ⟨fun i => (isTangent_iff_isTanAt_of_isGrpPullback hS (vS i)).2 (by rw [hvS i]; exact hu i), fun w hw => ?_⟩
    obtain ⟨a, ha, hu'⟩ := hb _ ((isTangent_iff_isTanAt_of_isGrpPullback hS w).1 hw)
    refine ⟨a, (isLieComb_iff_isCombAt_of_isGrpPullback hS a vS w).2 (by rw [e1]; exact ha), fun a' ha' => hu' a' ?_⟩
    have h2 := (isLieComb_iff_isCombAt_of_isGrpPullback hS a' vS w).1 ha'
    rwa [e1] at h2
  obtain ⟨v', hv', hv'φ⟩ := _root_.GlobalTheory.exists_isLieBasis_baseChange S T ψ _ _ _ hT0 hsm n vS hv
  have hd : Chart.dualMapR ψ = dualMap ψ := RingHom.ext fun r => rfl
  have hvT : ∀ i, (v' i).left ≫ (pullback.fst ((Over.pullback x).obj Xo.univ.t.G).hom (spMap ψ) ≫
      pullback.fst Xo.univ.t.G.hom x) = spMap (dualMap ψ) ≫ u i := by
    intro i
    rw [← Category.assoc, hv'φ i, Category.assoc, hvS i, hd]
  have e2 : (fun i => (v' i).left ≫ (pullback.fst ((Over.pullback x).obj Xo.univ.t.G).hom (spMap ψ) ≫
      pullback.fst Xo.univ.t.G.hom x)) = fun i => spMap (dualMap ψ) ≫ u i := funext hvT
  refine ⟨fun i => ?_, fun w hw => ?_⟩
  · rw [← hvT i]
    exact (isTangent_iff_isTanAt_of_isGrpPullback hT (v' i)).1 (hv'.1 i)
  · obtain ⟨w', hw'⟩ := exists_tangent_lift_of_isGrpPullback hT w hw
    obtain ⟨a, ha, hu'⟩ := hv'.2 w' ((isTangent_iff_isTanAt_of_isGrpPullback hT w').2 (by rw [hw']; exact hw))
    refine ⟨a, ?_, fun a' ha' => hu' a' ?_⟩
    · have h2 := (isLieComb_iff_isCombAt_of_isGrpPullback hT a v' w').1 ha
      rwa [e2, hw'] at h2
    · apply (isLieComb_iff_isCombAt_of_isGrpPullback hT a' v' w').2
      rw [e2, hw']
      exact ha'
end GlobalTheory.FrameBaseChange
