-- Prove2me | solution 1 for GlobalTheory.ThetaSpan.transport_of_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:36:58.552146+00:00
-- url     : https://prove2.me/submissions/d1fc7661-9f5b-4a6c-b035-dc019fae1dd8

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_2e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameRatio
import Definitions.hex_42.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsProjectiveRep
import Definitions.hex_09.hex_88.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpBijFAndExpandsFLin
import Definitions.hex_85.hex_22.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_DimEqRankAddDim
import Definitions.hex_ce.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NuGeIffOfIsActOfOfQkToAkU
import Definitions.hex_ad.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGenOfTop
import Definitions.hex_7f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionIdentificationWithPairing
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThetaConst
import Definitions.hex_30.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PrimitiveExpansionThetaPullbackHeisenbergTranslaStatement
import Definitions.hex_7e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationNonnegIffSpanMultiplicationTranslates
import Theorems.hex_28.hex_d2.Thm_GlobalTheory_ThetaSpan_exists_transport
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_79.hex_48.Thm_GlobalTheory_InducingAut_exists_transport
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_28.hex_66.Thm_GlobalTheory_UT_PullDescent_exists_transport
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_fd.hex_06.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_transport


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
open GlobalTheory GlobalTheory.ThetaSpan
namespace GlobalTheory.ThetaSpan
theorem _root_.solution {F Γ E M : Type} [Field F] [CommRing Γ] [AddCommGroup E] [Module F E] [AddCommGroup M]
    [Module Γ M] (κ : F ≃+* Γ) (Y : M → E) (hY : Function.Bijective Y)
    (h : ∀ c a a', Y (κ c • a + a') = c • Y a + Y a') :
    Module.finrank F E = Module.finrank Γ M ∧ ∃ U : (M ≃ₗ[Γ] M) → E ≃ₗ[F] E, (∀ ρ a, U ρ (Y a) = Y (ρ a)) ∧
      ∀ (ρ ρ' : M ≃ₗ[Γ] M) (c : Γ), (∀ a, ρ (ρ' a) = c • ρ' (ρ a)) → ∀ r, U ρ (U ρ' r) = κ.symm c • U ρ' (U ρ r) := by
  let E₀ : M →+ E := AddMonoidHom.mk' Y fun a a' => by
    have := h 1 a a'
    rwa [map_one, one_smul, one_smul] at this
  let Ψ := AddEquiv.ofBijective E₀ hY
  have hΨ : ∀ c a, Ψ (κ c • a) = c • Ψ a := fun c a => by
    have : Ψ (κ c • a + 0) = c • Ψ a + Ψ 0 := h c a 0
    rwa [add_zero, map_zero, add_zero] at this
  choose U hU using fun ρ => exists_transport κ Ψ hΨ ρ
  refine ⟨congrArg Cardinal.toNat (rank_eq_of_equiv_equiv κ Ψ.symm κ.bijective fun c r => ?_), U, hU,
    fun ρ ρ' c hc r => ?_⟩
  · obtain ⟨a, rfl⟩ := Ψ.surjective r
    rw [← hΨ, Ψ.symm_apply_apply, Ψ.symm_apply_apply]
  · obtain ⟨a, rfl⟩ := Ψ.surjective r
    rw [hU, hU, hU, hU, hc, ← hΨ, κ.apply_symm_apply]
end GlobalTheory.ThetaSpan
