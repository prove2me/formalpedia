-- Prove2me | solution 1 for GlobalTheory.FlatNorm.exists_generates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:18:36.227391+00:00
-- url     : https://prove2.me/submissions/03bdce2e-9649-4117-a81a-59a3fca53630

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_a9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SecOnBasicOpenLocalization
import Definitions.hex_77.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecOfFinite
import Theorems.hex_e9.hex_6f.Thm_GlobalTheory_FlatNorm_exists_preimage_le
import Theorems.hex_c9.hex_b0.Thm_GlobalTheory_FlatNorm_germAt_restrict
import Theorems.hex_5f.hex_31.Thm_GlobalTheory_FlatNorm_isUnit_germAt_iff
import Theorems.hex_68.hex_bf.Thm_GlobalTheory_FlatNorm_exists_sec_of_finite
import Theorems.hex_64.hex_dd.Thm_GlobalTheory_FlatNorm_Generates_restrict
import Theorems.hex_47.hex_b3.Thm_GlobalTheory_LBGerm_isUnit_gs_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FlatNorm
open TopologicalSpace GlobalTheory.FiniteAmple GlobalTheory.LB GlobalTheory.LBGerm
variable {X Y : Scheme.{0}} (π : Y ⟶ X)
variable [IsFinite π] [Flat π] [IsLocallyNoetherian X]
omit [Flat π] [IsLocallyNoetherian X]
namespace GlobalTheory.FlatNorm
theorem _root_.solution {L : LB Y} (hL : L.IsLB) (x : X) :
    ∃ (V : X.Opens) (t : SecOn L (π ⁻¹ᵁ V)), x ∈ V ∧ Generates t := by
  obtain ⟨W, hW, hx, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  obtain ⟨t, ht⟩ := exists_sec_of_finite hL (hW.preimage π) (π.finite_preimage_singleton x)
    (π.isDiscrete_preimage_singleton x) (fun y (hy : π y = x) => show π y ∈ W from hy ▸ hx)
  obtain ⟨O, hO, hle⟩ := exists_preimage_le π (x := x) (O := ⨆ i, Y.basicOpen (coord t i))
    fun y hy => Opens.mem_iSup.2 (ht y hy)
  refine ⟨O ⊓ W, SecOn.restrict L (π.preimage_mono inf_le_right) t, ⟨hO, hx⟩, fun i => ?_⟩
  refine Y.toRingedSpace.isUnit_of_isUnit_germ _ _ fun y hy => ?_
  obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (hle hy.1.1)
  have hj' := Y.basicOpen_le _ hj
  have u : IsUnit (germAt j y hj' t) := (isUnit_gs_iff (𝟙 Y) y _ hj' _).2 hj
  rw [isUnit_germAt_iff j i y hj' ⟨hj'.1, hy.2⟩, ← germAt_restrict (π.preimage_mono inf_le_right) i y hy] at u
  exact (gs_eq (𝟙 Y) y _ hy _) ▸ u
end GlobalTheory.FlatNorm
