-- Prove2me | solution 1 for GlobalTheory.EndOnTorsion.le_minor_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:44:46.795628+00:00
-- url     : https://prove2.me/submissions/782746d4-0558-4f0b-a2be-aab22d3caec1

import Mathlib
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_CardZerosOnTorsionCosetLe
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Theorems.hex_0c.hex_19.Thm_GlobalTheory_EndOnTorsion_val_appLE
import Theorems.hex_c3.hex_c3.Thm_GlobalTheory_EndOnTorsion_le_nonzeroLocus_iff
import Theorems.hex_5e.hex_c6.Thm_GlobalTheory_TorsionZero_val_res
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EndOnTorsion
open CechPic LBGerm TorsionZero
variable {X Y : Scheme.{0}}
variable {F : Type} [Field F]
namespace GlobalTheory.EndOnTorsion
theorem _root_.solution {M : LB X} (f f' : Y ⟶ X) (s t : M.Sec) (z : Sp F ⟶ Y) {x x' : Sp F ⟶ X} (hx : z ≫ f = x)
    (hx' : z ≫ f' = x') (k k' : M.ι) (hk : ⊤ ≤ x ⁻¹ᵁ M.U k) (hk' : ⊤ ≤ x' ⁻¹ᵁ M.U k') :
    ⊤ ≤ z ⁻¹ᵁ nonzeroLocus (minor f f' s t) ↔
      val x _ hk (s.f k) * val x' _ hk' (t.f k') ≠ val x _ hk (t.f k) * val x' _ hk' (s.f k') := by
  subst hx hx'
  have h₁ : ⊤ ≤ z ⁻¹ᵁ (M.pull f).U (fun _ => k) := fun y hy => mem_pull.2 (hk hy)
  have h₂ : ⊤ ≤ z ⁻¹ᵁ (M.pull f').U (fun _ => k') := fun y hy => mem_pull.2 (hk' hy)
  have h : ⊤ ≤ z ⁻¹ᵁ (tens (M.pull f) (M.pull f')).U (fun _ => k, fun _ => k') := fun y hy => ⟨h₁ hy, h₂ hy⟩
  have e : ∀ s t : M.Sec, val z _ h ((tensSec (secPull s f) (secPull t f')).f (fun _ => k, fun _ => k')) =
      val (z ≫ f) _ hk (s.f k) * val (z ≫ f') _ hk' (t.f k') := fun s t =>
    (map_mul _ _ _).trans (congrArg₂ (· * ·) ((val_res z _ h h₁ _).trans (val_appLE z f _ _ _ h₁ hk _))
      ((val_res z _ h h₂ _).trans (val_appLE z f' _ _ _ h₂ hk' _)))
  rw [le_nonzeroLocus_iff _ z _ h, ← e, ← e]
  exact (iff_of_eq (congrArg (· ≠ 0) (map_sub _ _ _))).trans sub_ne_zero
end GlobalTheory.EndOnTorsion
