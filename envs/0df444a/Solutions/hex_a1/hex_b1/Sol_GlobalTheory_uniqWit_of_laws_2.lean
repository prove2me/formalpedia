-- Prove2me | solution 2 for GlobalTheory.uniqWit_of_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:59:13.547339+00:00
-- url     : https://prove2.me/submissions/7fca1126-c94a-4504-84a8-019398cb2445

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_26.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsOpenImmersionJKPowerSeries
import Definitions.hex_5a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfPullbackId
import Definitions.hex_5a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsPullDegId
import Definitions.hex_a2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ArcWitMemRangeJKOfMemRangeJ
import Definitions.hex_7f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ArcWitPointEqOfIso
import Definitions.hex_f4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ArcWitAgreeOfIsPullUnif
import Definitions.hex_8a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoUniformisationsOfIsoDegenerationDataStatement
import Definitions.hex_a3.hex_62.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisedArcIsoMatchesLevelPointsStatement
import Definitions.hex_52.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RigidArcOfMono
import Theorems.hex_41.hex_7f.Thm_GlobalTheory_ArcRigidity_core
import Theorems.hex_ec.hex_81.Thm_GlobalTheory_ArcRigidity_exists_generic
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_67.hex_1c.Thm_GlobalTheory_SectionRingIso_core
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : Laws → Laws2 → Laws5 → UniqWitSt := by
  intro hL hL₂ hL₅ E _ _ _ H D l Xo c k _ bF a O _ β Y χ W W' y hy hs
  obtain ⟨-, ψ, h, hA⟩ := ArcRigidity.core hL hL₂ hL₅ W W' y y hy hy hs hs
  refine ⟨ψ, hA fun T g g₁ g₂ h₁ h₂ h₃ => ?_⟩
  obtain rfl : g₁ = g₂ := Y.m0.toSABMap.cart.1.hom_ext h₂ h₃
  obtain ⟨-, τ, hτ⟩ := ArcRigidity.exists_generic W g g₁ h₁
  have w : (g ≫ W.m.cm.F) ≫ Y.t.G.hom = (τ ≫ y) ≫ Y.j := by
    rw [Category.assoc, W.m.cart.1.w, reassoc_of% hτ, Category.assoc, hy]
  obtain ⟨u, u₁, u₂⟩ : ∃ u : T ⟶ Y.oF.t.G.left, u ≫ Y.m.φ = g ≫ W.m.φ ∧ u ≫ Y.oF.t.G.hom = τ ≫ y :=
    ⟨Y.m.cart.1.lift _ _ w, Y.m.cart.1.lift_fst _ _ _, Y.m.cart.1.lift_snd _ _ _⟩
  rw [h T g u u τ hτ u₂ u₁.symm rfl rfl, u₁, h₁]
end GlobalTheory
