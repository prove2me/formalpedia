-- Prove2me | solution 1 for GlobalTheory.ThetaExtend.exists_unit_root
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:01:24.029519+00:00
-- url     : https://prove2.me/submissions/a9931fcc-3ce3-4d33-9049-70ec16e418aa

import Mathlib
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemOfPolarisedLevel
import Definitions.hex_05.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniversalBasisMoveBaseChange
import Definitions.hex_ae.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsTorsFrameOfSymLift
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UtestGeomNonempty
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFramesOnUniformisedFibreThroughIso
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_7f.hex_70.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ExistsGeneratorOfIsField
import Definitions.hex_8c.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GtPtsVal
import Definitions.hex_c9.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoThrough
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Theorems.hex_fc.hex_a0.Thm_GlobalTheory_ThetaExtend_eq_of_gs
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi
variable {X Y Y' Z : Scheme.{0}}
private theorem portHelper385c06b2784b (f : Y ⟶ X) (y : Y) (U : X.Opens) (h : f y ∈ U) (a : Γ(X, U)) :
    gs f y U a = (Y.presheaf.germ (f ⁻¹ᵁ U) y h).hom ((f.app U).hom a) := by
  unfold gs
  exact dif_pos h
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
end
end


section
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi
variable {X Y Y' Z : Scheme.{0}}
private theorem portHelper96ec7fb333ea (f : Y ⟶ X) (y : Y) {U V : X.Opens} (hle : V ≤ U) (h : f y ∈ V) (a : Γ(X, U)) :
    gs f y V ((X.presheaf.map (homOfLE hle).op).hom a) = gs f y U a := by
  rw [ReciprocityTheory.ChartRestriction.G.Geo.Tor.portHelper385c06b2784b f y V h, ReciprocityTheory.ChartRestriction.G.Geo.Tor.portHelper385c06b2784b f y U (hle h)]
  first
  | (rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply,
      Scheme.Hom.naturality_assoc]
     first
     | (erw [TopCat.Presheaf.germ_res]; done)
     | (simp only [TopCat.Presheaf.germ_res]; done))
  | (rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
      Scheme.Hom.naturality_assoc]
     erw [TopCat.Presheaf.germ_res])
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
end
end


section
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi
variable {X Y Y' Z : Scheme.{0}}
private theorem portHelpera1fcc897aa18 (f : Y ⟶ X) (y : Y) (U : X.Opens) (h : f y ∈ U) (a : Γ(X, U)ˣ) : gs f y U a.val = (gm f y U a).val := by
  rw [ReciprocityTheory.ChartRestriction.G.Geo.Tor.portHelper385c06b2784b f y U h]
  unfold gm
  rw [dif_pos h]
  rfl
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ThetaExtend
open GlobalTheory.ThetaPtMove GlobalTheory.CommPairing GlobalTheory.ConstFam GlobalTheory.GlobalLift
variable {X T Y : Scheme.{0}} [IsIntegral T] {f : Y ⟶ T} {y : Y}

theorem solution [GlobalTheory.IsNormalScheme T] (hg : ∀ V : T.Opens, (V : Set T).Nonempty → f y ∈ V)
    (hf : ∀ t : Y.presheaf.stalk y, ∃ a b : Γ(T, ⊤), b ≠ 0 ∧ t * gs f y ⊤ b = gs f y ⊤ a) [IsDomain (Y.presheaf.stalk y)]
    {W : T.Opens} (β : Γ(T, W)ˣ) {q : ℕ} (hq : q ≠ 0) (t : (Y.presheaf.stalk y)ˣ)
    (ht : f y ∈ W → t ^ q = gm f y W β) : ∃ s : Γ(T, W)ˣ, f y ∈ W → gm f y W s = t := by
  by_cases hW : f y ∈ W
  swap
  · exact ⟨1, fun h => (hW h).elim⟩
  haveI : Nonempty W := ⟨⟨_, hW⟩⟩
  obtain ⟨a, b, hb, e⟩ := hf t.val
  let F : Γ(T, W) →+* Y.presheaf.stalk y := (Y.presheaf.germ (f ⁻¹ᵁ W) y hW).hom.comp (f.app W).hom
  have hF : ∀ c, gs f y W c = F c := fun c => ReciprocityTheory.ChartRestriction.G.Geo.Tor.portHelper385c06b2784b f y W hW c
  have inj : Function.Injective F := fun c d h => eq_of_gs hg hW (by rw [hF, hF, h])
  rw [← ReciprocityTheory.ChartRestriction.G.Geo.Tor.portHelper96ec7fb333ea f y le_top hW a, ← ReciprocityTheory.ChartRestriction.G.Geo.Tor.portHelper96ec7fb333ea f y le_top hW b, hF, hF] at e
  have hb' : F ((T.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom b) ≠ 0 := fun h => hb (eq_of_gs (W := ⊤) hg trivial (by
    rw [← ReciprocityTheory.ChartRestriction.G.Geo.Tor.portHelper96ec7fb333ea f y le_top hW b, hF, h, ReciprocityTheory.ChartRestriction.G.Geo.Tor.portHelper385c06b2784b f y ⊤ trivial, map_zero, map_zero]))
  generalize (T.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom a = a' at e
  generalize (T.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom b = b' at e hb'
  have e₁ : t.val ^ q = F β.val := by
    rw [← hF, ReciprocityTheory.ChartRestriction.G.Geo.Tor.portHelpera1fcc897aa18 f y W hW, ← ht hW, Units.val_pow_eq_pow_val]
  have e₂ : a' ^ q = b' ^ q * β.val := inj (by rw [map_mul, map_pow, map_pow, ← e, ← e₁, mul_pow, mul_comm])
  obtain ⟨s, rfl⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff hq).1 ⟨_, e₂⟩
  have e₃ : F s = t.val := by
    rw [map_mul, mul_comm] at e
    exact (mul_left_cancel₀ hb' e).symm
  have e₄ : s ^ q = β.val := inj (by rw [map_pow, e₃, e₁])
  have hs : IsUnit s := (isUnit_pow_iff hq).1 (e₄ ▸ β.isUnit)
  exact ⟨hs.unit, fun _ => Units.ext ((ReciprocityTheory.ChartRestriction.G.Geo.Tor.portHelpera1fcc897aa18 f y W hW _).symm.trans ((hF _).trans e₃))⟩
