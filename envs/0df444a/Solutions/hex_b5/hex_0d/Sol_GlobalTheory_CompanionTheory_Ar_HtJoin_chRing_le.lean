-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HtJoin.chRing_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:09:51.086335+00:00
-- url     : https://prove2.me/submissions/f4308d89-c7dd-495c-86a9-cc54507c1027

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_d8.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModelNonempty
import Definitions.hex_7f.hex_6b.Def_Development_WeilBound_CoreStatements_VolumeEquality_RegularFunctionChartAdjoin
import Definitions.hex_36.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueDominatingMapStatement
import Definitions.hex_01.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsNormalisationStatement
import Definitions.hex_91.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteExtensionCoordsCompare
import Theorems.hex_fa.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_HtJoin_map_adjoin_mem
import Theorems.hex_cf.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_HtJoin_ne_zero_parts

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
theorem _root_.solution (hs : ∀ c, s c = u₁ (π₁ c) * u₂ (π₂ c) * u₃ (π₃ c)) {c : κ} (h : s c ≠ 0) (R : Subring Ω)
    (h1 : ∀ j, u₁ j / u₁ (π₁ c) ∈ R) (h2 : ∀ j, u₂ j / u₂ (π₂ c) ∈ R) (h3 : ∀ j, u₃ j / u₃ (π₃ c) ∈ R) :
    ∀ a ∈ chRing ℤ s c, a ∈ R := by
  obtain ⟨n1, n2, n3⟩ := ne_zero_parts hs h
  refine map_adjoin_mem (RingHom.id Ω) R ?_
  rintro _ ⟨j, rfl⟩
  have e : s j / s c = u₁ (π₁ j) / u₁ (π₁ c) * (u₂ (π₂ j) / u₂ (π₂ c)) * (u₃ (π₃ j) / u₃ (π₃ c)) := by
    rw [hs, hs]
    field_simp
  show s j / s c ∈ R
  rw [e]
  exact mul_mem (mul_mem (h1 _) (h2 _)) (h3 _)
end GlobalTheory.CompanionTheory.Ar.HtJoin
