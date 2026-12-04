-- Prove2me | solution 1 for DiscreteGroups.sglob.DzRed.eq_of_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:52:50.918203+00:00
-- url     : https://prove2.me/submissions/1f2c6e36-0a7f-4c34-9927-ef2ff44fd7c6

import Mathlib
import Definitions.hex_3c.hex_81.Def_Development_DiscreteGroups_GlobalIrreducibility_DzIsoKO
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_16.hex_11.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedInt
import Theorems.hex_0d.hex_c2.Thm_DiscreteGroups_sglob_DzIso_map_mem_KOne
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.GLp GlobalTheory.GLq GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocLanglands
open scoped Pointwise
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
local notation "NK₁[" k ", " m "]" =>
  ((unipB k (Fin m) : Set (GL (Fin m) k)) * (KOne k (Fin m) : Set (GL (Fin m) k)))
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {g : ℕ} [Fact g.Prime]
variable (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i)
include hi
namespace DiscreteGroups.sglob.DzRed
theorem _root_.solution {m : ℕ} (F : GL (Fin m) (w.adicCompletion E) → ℂ)
    (h2 : ∀ x, ∀ k ∈ KOne (w.adicCompletion E) (Fin m), F (x * k) = F x) {a b : GL (Fin m) ℤ_[g]}
    (hab : red g m a = red g m b) : F (phi i m a) = F (phi i m b) := by
  have h0 : red g m (a⁻¹ * b) = 1 := by rw [map_mul, map_inv, hab, inv_mul_cancel]
  have hk : phi i m (a⁻¹ * b) ∈ KOne (w.adicCompletion E) (Fin m) := DzIso.map_mem_KOne i hi _ h0
  rw [← h2 (phi i m a) _ hk, ← map_mul (phi i m), mul_inv_cancel_left]
end DiscreteGroups.sglob.DzRed
