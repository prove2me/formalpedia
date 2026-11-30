-- Prove2me | solution 1 for GlobalTheory.LagrFrame.exists_extend_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:34:00.151055+00:00
-- url     : https://prove2.me/submissions/ed0c6c6c-d893-48c6-a60a-c921f7756dca

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_68.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianCombinedIsotropic
import Theorems.hex_cf.hex_49.Thm_GlobalTheory_LagrFrame_form_self
import Theorems.hex_9c.hex_b2.Thm_GlobalTheory_LagrFrame_form_swap
import Theorems.hex_ca.hex_83.Thm_GlobalTheory_LagrFrame_pairMap_apply
import Theorems.hex_4b.hex_63.Thm_GlobalTheory_LagrFrame_finrank_ker_pairMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix Topology
open GlobalTheory
open GlobalTheory.LagrFrame
variable {k : Type} [Field k] {κ : Type} [Fintype κ]
namespace GlobalTheory.LagrFrame
theorem _root_.solution {m : ℕ} (g : Fin m → (κ → k) × (κ → k)) (hg : LinearIndependent k g)
    (hi : Iso g) (hm : m < Fintype.card κ) :
    ∃ v, LinearIndependent k (Fin.snoc g v : Fin (m + 1) → _) ∧ Iso (Fin.snoc g v : Fin (m + 1) → _) := by
  have hnot : ¬ LinearMap.ker (pairMap g) ≤ Submodule.span k (Set.range g) := by
    intro hle
    have h1 := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hg, Fintype.card_fin] at h1
    have h2 := finrank_ker_pairMap g hg
    omega
  obtain ⟨v, hv, hvs⟩ := SetLike.not_le_iff_exists.1 hnot
  refine ⟨v, linearIndependent_finSnoc.2 ⟨hg, hvs⟩, ?_⟩
  rw [LinearMap.mem_ker] at hv
  have hvg : ∀ j, form v (g j) = 0 := fun j => by
    have := congr_fun hv j; rwa [pairMap_apply] at this
  intro i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [form_self]
    | cast j => simp [hvg]
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp only [Fin.snoc_castSucc, Fin.snoc_last]; rw [form_swap, hvg, neg_zero]
    | cast j => simp only [Fin.snoc_castSucc]; exact hi i j
end GlobalTheory.LagrFrame
