-- Prove2me | solution 1 for GlobalTheory.Algebraise.Rel.mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:14:45.668008+00:00
-- url     : https://prove2.me/submissions/19853987-0386-45a0-bafb-06c65b759106

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_de.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecOfCompatible
import Definitions.hex_b5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquivStatement
import Definitions.hex_1c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRing
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HomExtOfSecPullEq
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_2c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfCompatibleAbelianThickenings
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_e6.hex_aa.Thm_GlobalTheory_SectionRingIso_mem_iff_isUnit
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Algebraise
open ReciprocityTheory.ChartRestriction.G.Geo.Tor SectionRingIso TopologicalSpace
variable {X X' Y Y₂ Z : Scheme.{0}} {L : LB X} {L' : LB X'}
namespace GlobalTheory.Algebraise
namespace Rel
theorem _root_.solution (hL : L.IsLB) (hL' : L'.IsLB) {T : ℕ → Scheme.{0}} {g : ∀ e, T e ⟶ X} {g' : ∀ e, T e ⟶ X'}
    {v : ∀ e, LB.Iso (L'.pull (g' e)) (L.pull (g e))} {n : ℕ} {a : H0 L' n} {b : H0 L n} (h : Rel g g' v a b)
    (e : ℕ) (z : T e) : g e z ∈ nonzeroLocus b ↔ g' e z ∈ nonzeroLocus a := by
  obtain ⟨j, hj⟩ := exists_chart hL (g e z)
  obtain ⟨j', hj'⟩ := exists_chart hL' (g' e z)
  have := h e _ (𝟙 _) z j j' hj hj'
  rw [Category.id_comp, Category.id_comp] at this
  rw [mem_iff_isUnit b _ z (j := fun _ => j) hj, mem_iff_isUnit a _ z (j := fun _ => j') hj', this,
    ← Units.val_pow_eq_pow_val, Units.isUnit_units_mul]
end Rel
end GlobalTheory.Algebraise
