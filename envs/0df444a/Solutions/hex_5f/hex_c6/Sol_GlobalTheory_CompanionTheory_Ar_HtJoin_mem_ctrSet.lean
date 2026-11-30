-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HtJoin.mem_ctrSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:38:23.68467+00:00
-- url     : https://prove2.me/submissions/963fe818-d183-4138-8ba0-b7fd160f6794

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_d8.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModelNonempty
import Definitions.hex_7f.hex_6b.Def_Development_WeilBound_CoreStatements_VolumeEquality_RegularFunctionChartAdjoin
import Definitions.hex_36.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueDominatingMapStatement
import Definitions.hex_01.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsNormalisationStatement
import Definitions.hex_91.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteExtensionCoordsCompare
import Theorems.hex_fa.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_HtJoin_map_adjoin_mem
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HtJoin
variable {X Y : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
namespace GlobalTheory.CompanionTheory.Ar.HtJoin
theorem _root_.solution {Ω₀ : Type} [Field Ω₀] {ξ' : Spec (CommRingCat.of Ω) ⟶ Y} {κ : Type} {x : κ → Ω₀} (i : Ω₀ →+* Ω)
    {c : κ} {p : Cpt ξ'} (hc : InChart ξ' (fun j => i (x j)) c p) : p ∈ ctrSet ℤ x i ξ' := by
  refine ⟨c, fun h => hc.1 (by simp [h]), map_adjoin_mem i _ ?_⟩
  rintro _ ⟨j, rfl⟩
  have := hc.2 j
  simpa [map_div₀] using this
end GlobalTheory.CompanionTheory.Ar.HtJoin
