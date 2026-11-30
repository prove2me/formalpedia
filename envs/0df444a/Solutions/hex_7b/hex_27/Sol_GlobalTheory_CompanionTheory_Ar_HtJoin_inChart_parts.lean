-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HtJoin.inChart_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:03:43.541802+00:00
-- url     : https://prove2.me/submissions/0e8bd1b5-6bbe-4150-8920-ec227b8569d2

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_d8.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModelNonempty
import Definitions.hex_7f.hex_6b.Def_Development_WeilBound_CoreStatements_VolumeEquality_RegularFunctionChartAdjoin
import Definitions.hex_36.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueDominatingMapStatement
import Definitions.hex_01.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsNormalisationStatement
import Definitions.hex_91.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteExtensionCoordsCompare
import Theorems.hex_cf.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_HtJoin_ne_zero_parts
import Theorems.hex_9e.hex_3a.Thm_P2M_GlobalTheory_CompanionTheory_Ar_HtJoin_ratio__18855f1b7e65
import Theorems.hex_e2.hex_ef.Thm_P2M_GlobalTheory_CompanionTheory_Ar_HtJoin_ratio__2e361f759686
import Theorems.hex_65.hex_1c.Thm_P2M_GlobalTheory_CompanionTheory_Ar_HtJoin_ratio__e6d71ae70af4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HtJoin
variable {X Y : Scheme.{0}} {Ω : Type} [Field Ω] {κ κ₁ κ₂ κ₃ : Type} {s : κ → Ω} {u₁ : κ₁ → Ω} {u₂ : κ₂ → Ω} {u₃ : κ₃ → Ω}
  {π₁ : κ → κ₁} {π₂ : κ → κ₂} {π₃ : κ → κ₃}
namespace GlobalTheory.CompanionTheory.Ar.HtJoin
theorem _root_.solution (hs : ∀ c, s c = u₁ (π₁ c) * u₂ (π₂ c) * u₃ (π₃ c))
    (ho : ∀ c₁ c₂ c₃, ∃ c, π₁ c = c₁ ∧ π₂ c = c₂ ∧ π₃ c = c₃) {ξ : Spec (CommRingCat.of Ω) ⟶ X} {c : κ} {p : Cpt ξ}
    (h : InChart ξ s c p) : InChart ξ u₁ (π₁ c) p ∧ InChart ξ u₂ (π₂ c) p ∧ InChart ξ u₃ (π₃ c) p := by
  obtain ⟨h1, h2, h3⟩ := ne_zero_parts hs h.1
  refine ⟨⟨h1, fun j => ?_⟩, ⟨h2, fun j => ?_⟩, ⟨h3, fun j => ?_⟩⟩
  · obtain ⟨c', e⟩ := ratio₁ hs ho h.1 j
    exact e ▸ h.2 c'
  · obtain ⟨c', e⟩ := ratio₂ hs ho h.1 j
    exact e ▸ h.2 c'
  · obtain ⟨c', e⟩ := ratio₃ hs ho h.1 j
    exact e ▸ h.2 c'
end GlobalTheory.CompanionTheory.Ar.HtJoin
