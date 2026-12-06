-- Prove2me | solution 2 for GlobalTheory.ThetaExtend.exists_unit_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:20:00.991485+00:00
-- url     : https://prove2.me/submissions/1fa4936f-a50a-4b5f-b1a0-4cfb3dce4c95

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
import Theorems.hex_fc.hex_a0.Thm_GlobalTheory_ThetaExtend_eq_of_gs
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ThetaExtend
open GlobalTheory.ThetaPtMove GlobalTheory.CommPairing GlobalTheory.ConstFam GlobalTheory.GlobalLift
variable {X T Y : Scheme.{0}} [IsIntegral T] {f : Y ⟶ T} {y : Y}
namespace GlobalTheory.ThetaExtend
theorem _root_.solution [GlobalTheory.IsNormalScheme T] (hg : ∀ V : T.Opens, (V : Set T).Nonempty → f y ∈ V)
    (hf : ∀ t : Y.presheaf.stalk y, ∃ a b : Γ(T, ⊤), b ≠ 0 ∧ t * gs f y ⊤ b = gs f y ⊤ a) [IsDomain (Y.presheaf.stalk y)]
    {W : T.Opens} (β : Γ(T, W)ˣ) {q : ℕ} (hq : q ≠ 0) (t : (Y.presheaf.stalk y)ˣ)
    (ht : f y ∈ W → t ^ q = gm f y W β) : ∃ s : Γ(T, W)ˣ, f y ∈ W → gm f y W s = t := by
  by_cases hW : f y ∈ W
  swap
  · exact ⟨1, fun h => (hW h).elim⟩
  haveI : Nonempty W := ⟨⟨_, hW⟩⟩
  obtain ⟨a, b, hb, e⟩ := hf t.val
  let F : Γ(T, W) →+* Y.presheaf.stalk y := (Y.presheaf.germ (f ⁻¹ᵁ W) y hW).hom.comp (f.app W).hom
  have hF : ∀ c, gs f y W c = F c := fun c => gs_eq f y W hW c
  have inj : Function.Injective F := fun c d h => eq_of_gs hg hW (by rw [hF, hF, h])
  rw [← gs_res f y le_top hW a, ← gs_res f y le_top hW b, hF, hF] at e
  have hb' : F ((T.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom b) ≠ 0 := fun h => hb (eq_of_gs (W := ⊤) hg trivial (by
    rw [← gs_res f y le_top hW b, hF, h, gs_eq f y ⊤ trivial, map_zero, map_zero]))
  generalize (T.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom a = a' at e
  generalize (T.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom b = b' at e hb'
  have e₁ : t.val ^ q = F β.val := by
    rw [← hF, gs_unit f y W hW, ← ht hW, Units.val_pow_eq_pow_val]
  have e₂ : a' ^ q = b' ^ q * β.val := inj (by rw [map_mul, map_pow, map_pow, ← e, ← e₁, mul_pow, mul_comm])
  obtain ⟨s, rfl⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff hq).1 ⟨_, e₂⟩
  have e₃ : F s = t.val := by
    rw [map_mul, mul_comm] at e
    exact (mul_left_cancel₀ hb' e).symm
  have e₄ : s ^ q = β.val := inj (by rw [map_pow, e₃, e₁])
  have hs : IsUnit s := (isUnit_pow_iff hq).1 (e₄ ▸ β.isUnit)
  exact ⟨hs.unit, fun _ => Units.ext ((gs_unit f y W hW _).symm.trans ((hF _).trans e₃))⟩
end GlobalTheory.ThetaExtend
