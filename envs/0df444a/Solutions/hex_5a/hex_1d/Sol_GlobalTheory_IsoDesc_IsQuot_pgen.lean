-- Prove2me | solution 1 for GlobalTheory.IsoDesc.IsQuot.pgen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T15:55:35.120133+00:00
-- url     : https://prove2.me/submissions/daf76b1d-54e4-47bb-ae0e-6625d0d8a2da

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_6d.hex_da.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueCharacterOfMul
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_b9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsCPMapDescends
import Theorems.hex_95.hex_92.Thm_GlobalTheory_IsoDesc_kap_gm
import Theorems.hex_c8.hex_73.Thm_GlobalTheory_IsoDesc_kap_injective
import Theorems.hex_1a.hex_85.Thm_GlobalTheory_IsoDesc_kap_gw
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.IsoDesc
variable {X Y Z : Scheme.{0}}
variable {G B' B : Scheme.{0}} {L : LB G} {M' : LB B'} {M : LB B} {q : G ⟶ B'} {β : B' ⟶ B}
namespace GlobalTheory.IsoDesc
namespace IsQuot
theorem _root_.solution [Flat q] [Surjective q] (hL : L.IsLB) {u : LB.Iso L (M'.pull q)}
    {w : LB.Iso L (M.pull (q ≫ β))} (hu : PGen u) (hw : PGen w) {s} (hs : IsQuot u w s)
    {v : LB.Iso M' (M.pull β)} (hv : ∀ (Y : Scheme.{0}) (f : Y ⟶ G) (y : Y) j i, q (f y) ∈ dom M' M β j i →
      gw v (f ≫ q) y j i = gm f y _ (s j i)) : PGen v := by
  intro Y f y j j' i i' hj hj' hi hi'
  obtain ⟨z, rfl⟩ := (pullback.fst f q).surjective y
  have e : q (pullback.snd f q z) = f (pullback.fst f q z) :=
    congrArg (fun g => g z) (pullback.condition (f := f) (g := q)).symm
  apply kap_injective _ z
  have a := hs.trans hL hu hw (pullback.snd f q) z j j' i i' (e ▸ hj) (e ▸ hj') (e ▸ hi) (e ▸ hi')
  rw [← hv _ _ _ _ _ ⟨mem_pull.2 (e ▸ hj), e ▸ hi⟩, ← hv _ _ _ _ _ ⟨mem_pull.2 (e ▸ hj'), e ▸ hi'⟩,
    ← pullback.condition, Category.assoc] at a
  simp only [map_mul, map_inv, kap_gm, kap_gw]
  exact a
end IsQuot
end GlobalTheory.IsoDesc
