-- Prove2me | solution 1 for GlobalTheory.LinPair.Model.locAug_ne_SB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:48:05.488562+00:00
-- url     : https://prove2.me/submissions/9ff9c1da-27f1-46c2-b186-5a776d4ebe00

import Mathlib
import Definitions.hex_48.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecMapApply
import Definitions.hex_2d.hex_24.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConclusionRankZero_719714706465a47c
import Definitions.hex_5d.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCoinvQuotEmpty
import Theorems.hex_0b.hex_ee.Thm_GlobalTheory_LinPair_Model_locAug_le_ker
import Theorems.hex_52.hex_73.Thm_GlobalTheory_LinPair_secMap_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.WeilM GlobalTheory.Published.HoweDualityFiniteModel
open scoped Matrix
open GlobalTheory GlobalTheory.LinPair GlobalTheory.LinPair.Model
variable {k : Type} [Field k] [Invertible (2 : k)] {E : Type} [Field E] [Algebra k E] {c : E →ₐ[k] E}
  {α β ν κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ν] [DecidableEq ν] [Fintype κ]
  [TopologicalSpace k] [IsTopologicalRing k] [LocallyCompactSpace k] [TopologicalSpace E] [IsModuleTopology k E]
  {ψ : AddChar k ℂ} {ξ : E} {JA : Matrix α α E} {JB : Matrix β β E} {d : Darboux (symp c ξ JA JB) κ} {χ : Eˣ →* Circle}
  {Cy : Matrix β ν E} {om : UG c JA × UG c JB →* Module.End ℂ ((κ → k) → ℂ)} {l : ((κ → k) → ℂ) →ₗ[ℂ] ℂ}
namespace GlobalTheory.LinPair.Model
theorem _root_.solution (h : IsLinPair c ψ ξ JA JB d χ Cy om) (hl : IsYForm c ψ d Cy l) : locAug om ≠ SB (κ → k) := by
  intro e
  obtain ⟨φ, hφ, h0⟩ := hl.2
  have := congrFun (LinearMap.mem_ker.1 (locAug_le_ker h hl.1 (e ▸ hφ))) 1
  rw [secMap_apply, show ((1 : UG c JA), (1 : UG c JB)) = 1 from rfl, map_one] at this
  exact h0 this
end GlobalTheory.LinPair.Model
