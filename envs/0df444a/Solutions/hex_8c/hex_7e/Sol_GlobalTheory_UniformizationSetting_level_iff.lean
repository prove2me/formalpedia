-- Prove2me | solution 1 for GlobalTheory.UniformizationSetting.level_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:20:18.749649+00:00
-- url     : https://prove2.me/submissions/c1f1769f-0d10-4cb0-9b34-7dc43e1a1dad

import Mathlib
import Definitions.hex_bb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSemiAbelianOfLevel
import Definitions.hex_e2.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueLevelIso
import Theorems.hex_27.hex_8d.Thm_GlobalTheory_UniformizationSetting_nonempty_symTriv_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UU
open GlobalTheory.IndefiniteRowSideFullHecke.AlgebraLevelSetting (SymTriv Level Step FormalTorus Lv pr torus_w)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UniformizationSetting
variable {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V] {G : Over (Spec (CommRingCat.of V))} [GrpObj G]
  [IsCommMonObj G] {X : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
local notation "𝔪" => IsLocalRing.maximalIdeal V
omit [IsLocalRing V] [Module.Free ℤ X] [Module.Finite ℤ X]
namespace GlobalTheory.UniformizationSetting
theorem _root_.solution {I : Ideal V} {P : CP G} {e : ℕ} {Pe : CP (thickObj V I e G)} (h : IsLevelCP I e Pe P)
    {i : splitTorus (Lv I e) X ⟶ thickObj V I e G} (hi : IsMonHom i) :
    Nonempty (SymTriv P (i.left ≫ pr I e G) (torus_w i)) ↔ ∃ σ : CubTriv Pe.c i, σ.Even := by
  obtain ⟨w, hw⟩ := h
  exact nonempty_symTriv_iff hw _
end GlobalTheory.UniformizationSetting
