-- Prove2me | solution 1 for GlobalTheory.SBInvSpan.exists_smul_int_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:46:33.916114+00:00
-- url     : https://prove2.me/submissions/0b93a875-b2ea-40fd-b1fa-8902b127d26f

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_9d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlLattice
import Theorems.hex_8e.hex_64.Thm_GlobalTheory_SBInvSpan_nhdsNE_zero_neBot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix
open Filter Topology GlobalTheory.SplitWeil GlobalTheory.SplitFlip
noncomputable section
open GlobalTheory GlobalTheory.SBInvSpan
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.SBInvSpan
theorem _root_.solution {m p : Type} [Fintype m] [Fintype p] {S : Set (Matrix m p k)}
    (hS : S ∈ 𝓝 (0 : Matrix m p k)) :
    ∃ c : k, c ≠ 0 ∧ valuation k c < 1 ∧ ∀ B : Matrix m p k, (∀ i j, B i j ∈ 𝒪[k]) → c • B ∈ S := by
  have hev : ∀ᶠ c in 𝓝 (0 : k), ∀ B ∈ {B : Matrix m p k | ∀ i j, B i j ∈ 𝒪[k]}, c • B ∈ S := by
    refine (isCompact_intMatrix (k := k) (m := m) (n := p)).eventually_forall_of_forall_eventually
      fun y _ => ?_
    have hc : Continuous fun z : k × Matrix m p k => z.1 • z.2 := continuous_fst.smul continuous_snd
    have h0 : (fun z : k × Matrix m p k => z.1 • z.2) (0, y) = 0 := by simp
    exact hc.continuousAt.preimage_mem_nhds (by simpa using hS)
  have hv : ∀ᶠ c in 𝓝 (0 : k), valuation k c < 1 :=
    IsOpen.mem_nhds (by simpa using (valuation k).isOpen_ball 1) (by simp)
  haveI := nhdsNE_zero_neBot (k := k)
  obtain ⟨c, ⟨h1, h2⟩, h3⟩ :=
    (((hev.and hv).filter_mono (nhdsWithin_le_nhds (s := {(0 : k)}ᶜ))).and
      (self_mem_nhdsWithin (s := {(0 : k)}ᶜ))).exists
  exact ⟨c, h3, h2, fun B hB => h1 B hB⟩
end GlobalTheory.SBInvSpan
