-- Prove2me | solution 1 for GlobalTheory.RigidSections.exists_invIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:37:47.118952+00:00
-- url     : https://prove2.me/submissions/2b8003ab-5bfd-4c06-bee2-ee6da1912010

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
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RigidSections
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FamFieldPull
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {Φ : X' ⟶ X} {K : Type} [Fintype K]
namespace GlobalTheory.RigidSections
theorem _root_.solution (w : LB.Iso L' (L.pull Φ)) (hw : PGen w) (Ψ : X ⟶ X') (hΨ : Ψ ≫ Φ = 𝟙 X) :
    ∃ v : LB.Iso L (L'.pull Ψ), PGen v ∧ ∀ (Z : Scheme.{0}) (r : Z ⟶ X) (z : Z) (j : L.ι) (k : L'.ι),
      Ψ (r z) ∈ L'.U k → r z ∈ L.U j → Geo.Tor.gw v r z k j = (Geo.Tor.gw w (r ≫ Ψ) z j k)⁻¹ := by
  have hp : ∀ x : X, Φ (Ψ x) = x := fun x => congrArg (fun q : X ⟶ X => q x) hΨ
  have le : ∀ (j : L.ι) (k : L'.ι), (L'.pull Ψ).U (fun _ => k) ⊓ L.U j ≤
      Ψ ⁻¹ᵁ ((L.pull Φ).U (fun _ => j) ⊓ L'.U k) := fun j k x hx =>
    ⟨mem_pull.2 (by rw [hp]; exact hx.2), mem_pull.1 hx.1⟩
  let v : LB.Iso L (L'.pull Ψ) :=
    ⟨fun p => (res (le p.2 (p.1 PUnit.unit)) (pullU Ψ _ (w.s (fun _ => p.2, p.1 PUnit.unit))))⁻¹⟩
  have hv : ∀ (Z : Scheme.{0}) (r : Z ⟶ X) (z : Z) (j : L.ι) (k : L'.ι),
      Ψ (r z) ∈ L'.U k → r z ∈ L.U j → Geo.Tor.gw v r z k j = (Geo.Tor.gw w (r ≫ Ψ) z j k)⁻¹ :=
    fun Z r z j k hk hj => by
      have hm : r z ∈ (L'.pull Ψ).U (fun _ => k) ⊓ L.U j := ⟨mem_pull.2 hk, hj⟩
      exact (map_inv _ _).trans (congrArg (·⁻¹) ((gm_res r z (le j k) hm _).trans (gm_pull r Ψ z _ (le j k hm) _)))
  refine ⟨v, fun Z r z k k' j j' hk hk' hj hj' => ?_, hv⟩
  have e := hw Z (r ≫ Ψ) z j j' k k' (show Φ (Ψ (r z)) ∈ _ by rw [hp]; exact hj)
    (show Φ (Ψ (r z)) ∈ _ by rw [hp]; exact hj') hk hk'
  rw [Category.assoc, hΨ, Category.comp_id] at e
  rw [hv Z r z j k hk hj, hv Z r z j' k' hk' hj', e]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel
end GlobalTheory.RigidSections
