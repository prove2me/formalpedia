-- Prove2me | solution 1 for GlobalTheory.RigidSections.exists_secPush
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:40:20.900645+00:00
-- url     : https://prove2.me/submissions/cdc251af-2c4b-4888-86bb-4ea578bde5c9

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_41.hex_53.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtIffStalks
import Definitions.hex_d6.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamFieldPull
import Definitions.hex_39.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamOfIsPullDeg
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_bf.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionOfIntegralSectionIsIntegral
import Definitions.hex_d8.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralOfPullAl
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
import Theorems.hex_45.hex_80.Thm_GlobalTheory_RigidSections_exists_invIso
import Theorems.hex_c2.hex_f0.Thm_GlobalTheory_SecPull_existsUnique_secPull
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff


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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RigidSections
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FamFieldPull
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {Φ : X' ⟶ X} {K : Type} [Fintype K]
namespace GlobalTheory.RigidSections
theorem _root_.solution (w : LB.Iso L' (L.pull Φ)) (hw : w.IsGen) (hL : L.IsLB) (hL' : L'.IsLB) [IsIso Φ]
    (φ' : K → (Y' ⟶ X')) (φ : K → (Y ⟶ X)) (ε : K → ℤ) (h : Y' ⟶ Y) [IsIso h] (hc : ∀ κ, φ' κ ≫ Φ = h ≫ φ κ)
    (a : LB.Sec (LB.LinComb L' φ' ε)) : ∃ s, IsSecPull w φ' φ ε h a s := by
  obtain ⟨v, hv, e⟩ := exists_invIso w ((isGen_iff w).1 hw) (inv Φ) (IsIso.inv_hom_id Φ)
  have hc' : ∀ κ, φ κ ≫ inv Φ = inv h ≫ φ' κ := fun κ => by
    rw [IsIso.comp_inv_eq, Category.assoc, hc, IsIso.inv_hom_id_assoc]
  have hc'' : ∀ κ, h ≫ φ κ ≫ inv Φ = φ' κ := fun κ => by rw [hc', IsIso.hom_inv_id_assoc]
  obtain ⟨s, hs, -⟩ := SecPull.existsUnique_secPull X' X Y' Y L' L (inv Φ) hL' hL v ((isGen_iff v).2 hv) K φ φ' ε
    (inv h) hc' a
  refine ⟨s, fun Z r z p q hp hq => ?_⟩
  have m₁ : ∀ κ, (inv Φ) (φ κ ((r ≫ h) z)) ∈ L'.U (q κ) := fun κ => by
    show (h ≫ φ κ ≫ inv Φ) (r z) ∈ _
    rw [hc'']; exact hq κ
  have m₂ : ∀ κ, φ κ ((r ≫ h) z) ∈ L.U (p κ) := fun κ => by
    show (h ≫ φ κ) (r z) ∈ _
    rw [← hc]; exact hp κ
  have e₁ := hs Z (r ≫ h) z q p m₁ m₂
  rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id,
    Finset.prod_congr rfl fun κ _ => congrArg (· ^ ε κ) (e Z ((r ≫ h) ≫ φ κ) z (p κ) (q κ) (m₁ κ) (m₂ κ))] at e₁
  simp only [Category.assoc, hc'', inv_zpow, Finset.prod_inv_distrib] at e₁
  rw [e₁, Units.mul_inv_cancel_left]
end GlobalTheory.RigidSections
