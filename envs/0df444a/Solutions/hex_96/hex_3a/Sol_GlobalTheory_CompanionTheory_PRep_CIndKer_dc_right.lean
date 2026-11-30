-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PRep.CIndKer.dc_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:29:04.722987+00:00
-- url     : https://prove2.me/submissions/11bb85f2-419f-48c0-a70d-695d9c8e448f

import Mathlib
import Definitions.hex_cf.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenFixedOfSubgroup
import Definitions.hex_89.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiniteSupport
import Definitions.hex_56.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactInductionTwistedKernel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PRep GlobalTheory.CompanionTheory.PRep.CIndKer
variable {G W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CompanionTheory.PRep.CIndKer
theorem _root_.solution (H K : Subgroup G) (c : G) : ∀ x ∈ K, ∀ g, g * x ∈ dc H K c ↔ g ∈ dc H K c := by
  intro x hx g
  constructor
  · rintro ⟨b, k, hk, e⟩
    refine ⟨b, k * x⁻¹, mul_mem hk (inv_mem hx), ?_⟩
    have : g = (g * x) * x⁻¹ := by group
    rw [this, e]
    group
  · rintro ⟨b, k, hk, rfl⟩
    exact ⟨b, k * x, mul_mem hk hx, by group⟩
end GlobalTheory.CompanionTheory.PRep.CIndKer
