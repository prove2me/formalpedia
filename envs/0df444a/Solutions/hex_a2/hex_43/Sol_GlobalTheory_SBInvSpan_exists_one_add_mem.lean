-- Prove2me | solution 1 for GlobalTheory.SBInvSpan.exists_one_add_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:05:30.588163+00:00
-- url     : https://prove2.me/submissions/5fb9ab19-4d79-4079-99f2-1adb6027e33f

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_9d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlLattice
import Theorems.hex_82.hex_1e.Thm_GlobalTheory_SBInvSpan_exists_smul_int_subset
import Theorems.hex_3f.hex_2e.Thm_GlobalTheory_SBInvSpan_exists_int_inv_one_add_small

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
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] (K : Subgroup (GL n k))
    (hK : IsOpen (K : Set (GL n k))) :
    ∃ t : k, t ≠ 0 ∧ valuation k t < 1 ∧ ∀ A : Matrix n n k, (∀ i j, A i j ∈ 𝒪[k]) →
      ∃ g ∈ K, (g : Matrix n n k) = 1 + t • A := by
  obtain ⟨O, hO, hOK⟩ := (isEmbedding_val_GL (k := k) (n := n)).isInducing.isOpen_iff.1 hK
  have h1 : (1 : Matrix n n k) ∈ O := by
    have : (1 : GL n k) ∈ (fun g : GL n k => g.val) ⁻¹' O := by rw [hOK]; exact K.one_mem
    simpa using this
  have hS : {E : Matrix n n k | 1 + E ∈ O} ∈ 𝓝 (0 : Matrix n n k) :=
    (hO.preimage (by fun_prop)).mem_nhds (by simpa using h1)
  obtain ⟨t, ht, hv, hE⟩ := exists_smul_int_subset hS
  refine ⟨t, ht, hv, fun A hA => ?_⟩
  have hsmall : ∀ i j, valuation k ((t • A) i j) < 1 := fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul, map_mul]
    calc valuation k t * valuation k (A i j) ≤ valuation k t * 1 :=
          mul_le_mul' le_rfl ((Valuation.mem_integer_iff _ _).1 (hA i j))
      _ < 1 := by rwa [mul_one]
  obtain ⟨N, -, hN⟩ := exists_int_inv_one_add_small (t • A) hsmall
  let g : GL n k := ⟨1 + t • A, N, hN, mul_eq_one_comm.1 hN⟩
  refine ⟨g, ?_, rfl⟩
  have : g ∈ (fun g : GL n k => g.val) ⁻¹' O := hE A hA
  rwa [hOK] at this
end GlobalTheory.SBInvSpan
