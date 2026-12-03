-- Prove2me | solution 1 for GroundTheory.LocalField.lubinTateField_mul_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:11:24.876159+00:00
-- url     : https://prove2.me/submissions/9047e84a-cb5c-42dd-aa7f-a6f897bdf7a9

import Mathlib
import Definitions.hex_df.hex_cb.Def_GroundTheory_LocalFields_ExistenceDictionary
import Definitions.hex_12.hex_69.Def_GroundTheory_LocalFields_LubinTateReciprocity
import Definitions.hex_10.hex_ae.Def_GroundTheory_LocalFields_LubinTateLimit
import Definitions.hex_7c.hex_51.Def_GroundTheory_LocalFields_Existence
import Theorems.hex_bc.hex_e9.Thm_GroundTheory_LocalField_isDiscreteModule_units


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel GroundTheory.LocalField.FormalGroup
open GroundTheory GroundTheory.LocalField
open Abstract
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
  {π : 𝒪[K]} (hπ : Irreducible π) {f : PowerSeries 𝒪[K]} (hf : IsLubinTateSeries π f)
attribute [local instance] isDiscreteModule_units
namespace GroundTheory.LocalField
theorem _root_.solution (n : ℕ)
    (σ τ : lubinTateField Ω hπ hf n ≃ₐ[K] lubinTateField Ω hπ hf n) : σ * τ = τ * σ := by
  have : IsSepClosed Ω := IsSepClosure.sep_closed K
  apply (lubinTateGalEquiv hπ hf n).injective
  rw [map_mul, map_mul]
  exact mul_comm (G := (𝒪[K] ⧸ Ideal.span {π ^ n})ˣ) _ _
end GroundTheory.LocalField
