-- Prove2me | solution 1 for GlobalTheory.T.exists_highest_weight_vector_alt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:23:36.179828+00:00
-- url     : https://prove2.me/submissions/8fc0aae7-d8e1-4c3b-863e-cf8cf6e3b25b

import Mathlib
import Definitions.hex_84.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJointHighest
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_35.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJointHighestStatement
import Theorems.hex_95.hex_69.Thm_GlobalTheory_LowIrr_blockOp_castAdd
import Theorems.hex_a4.hex_32.Thm_GlobalTheory_LowIrr_blockOp_castAdd_natAdd
import Theorems.hex_c1.hex_15.Thm_GlobalTheory_LowIrr_blockOp_diag
import Theorems.hex_f0.hex_6e.Thm_GlobalTheory_LowIrr_blockOp_lie
import Theorems.hex_6d.hex_0a.Thm_GlobalTheory_LowIrr_blockOp_natAdd
import Theorems.hex_26.hex_4a.Thm_GlobalTheory_LowIrr_blockOp_natAdd_castAdd
import Theorems.hex_a7.hex_f4.Thm_GlobalTheory_LowIrr_rowOp_diag_monomial
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_exists_highest_vector
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH
namespace GlobalTheory.LowIrr
theorem exists_joint_highest : ∀ (P Q R S : ℕ) (N : Submodule ℂ (Formalism.BasicNotions.TH.Pol P Q R S)), FiniteDimensional ℂ N → N ≠ ⊥ → (∀ (c d : Fin R), ∀ w ∈ N, GlobalTheory.Capelli.rowOp ℂ (GlobalTheory.LowIrr.zR P Q R S) c d w ∈ N) → (∀ (c d : Fin S), ∀ w ∈ N, GlobalTheory.Capelli.rowOp ℂ (GlobalTheory.LowIrr.yS P Q R S) c d w ∈ N) → ∃ v ∈ N, v ≠ 0 ∧ (∀ c d : Fin R, c < d → GlobalTheory.Capelli.rowOp ℂ (GlobalTheory.LowIrr.zR P Q R S) c d v = 0) ∧ (∃ α : Fin R → ℂ, ∀ c, GlobalTheory.Capelli.rowOp ℂ (GlobalTheory.LowIrr.zR P Q R S) c c v = α c • v) ∧ (∀ c d : Fin S, c < d → GlobalTheory.Capelli.rowOp ℂ (GlobalTheory.LowIrr.yS P Q R S) c d v = 0) ∧ (∃ β : Fin S → ℂ, ∀ d, GlobalTheory.Capelli.rowOp ℂ (GlobalTheory.LowIrr.yS P Q R S) d d v = β d • v) := by
  classical
  intro P Q R S N hN hN0 hz hy
  have hW : ∀ (t : Unit) (i j : Fin (R + S)), ∀ w ∈ N,
      (fun _ : Unit => blockOp P Q R S) t i j w ∈ N := by
    intro t i j w hw
    induction i using Fin.addCases with
    | left c =>
      induction j using Fin.addCases with
      | left d => simp only [blockOp_castAdd]; exact hz c d w hw
      | right d => simp only [blockOp_castAdd_natAdd]; exact N.zero_mem
    | right c =>
      induction j using Fin.addCases with
      | left d => simp only [blockOp_natAdd_castAdd]; exact N.zero_mem
      | right d => simp only [blockOp_natAdd]; exact hy c d w hw
  have hdiag : ⨆ κ : Unit → Fin (R + S) → ℤ, (⨅ t, ⨅ i, Module.End.eigenspace
      ((fun _ : Unit => blockOp P Q R S) t i i) (κ t i : ℂ)) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    rw [f.as_sum]
    refine Submodule.sum_mem _ fun s _ => ?_
    refine Submodule.mem_iSup_of_mem (fun _ i => ((∑ k, s (zyW P Q R S (i, k)) : ℕ) : ℤ)) ?_
    simp only [Submodule.mem_iInf]
    intro _ i
    rw [Module.End.mem_eigenspace_iff, blockOp_diag, rowOp_diag_monomial]
  haveI := hN
  obtain ⟨v, hvN, hv0, hup, κ, hκ⟩ := GlobalTheory.exists_highest_vector (fun _ : Unit => blockOp P Q R S)
    (fun t t' i k l => by rw [if_pos (Subsingleton.elim t t')]; exact blockOp_lie P Q R S i k l)
    hdiag N hW hN0
  refine ⟨v, hvN, hv0, fun c d hcd => ?_, ⟨fun c => (κ () (Fin.castAdd S c) : ℂ), fun c => ?_⟩,
    fun c d hcd => ?_, ⟨fun d => (κ () (Fin.natAdd R d) : ℂ), fun d => ?_⟩⟩
  · have h := hup () (Fin.castAdd S c) (Fin.castAdd S d)
      (by show (Fin.castAdd S c : ℕ) < Fin.castAdd S d; simp only [Fin.val_castAdd]; exact hcd)
    simpa only [blockOp_castAdd] using h
  · have h := hκ () (Fin.castAdd S c)
    simpa only [blockOp_castAdd] using h
  · have h := hup () (Fin.natAdd R c) (Fin.natAdd R d)
      (by show (Fin.natAdd R c : ℕ) < Fin.natAdd R d; simp only [Fin.val_natAdd]; exact Nat.add_lt_add_left hcd R)
    simpa only [blockOp_natAdd] using h
  · have h := hκ () (Fin.natAdd R d)
    simpa only [blockOp_natAdd] using h
end GlobalTheory.LowIrr
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH
set_option maxHeartbeats 1000000
theorem solution : ∀ (P Q R S : ℕ) (N : Submodule ℂ (Formalism.BasicNotions.TH.Pol P Q R S)), FiniteDimensional ℂ N → N ≠ ⊥ → (∀ (c d : Fin R), ∀ w ∈ N, GlobalTheory.Capelli.rowOp ℂ (GlobalTheory.LowIrr.zR P Q R S) c d w ∈ N) → (∀ (c d : Fin S), ∀ w ∈ N, GlobalTheory.Capelli.rowOp ℂ (GlobalTheory.LowIrr.yS P Q R S) c d w ∈ N) → ∃ v ∈ N, v ≠ 0 ∧ (∀ c d : Fin R, c < d → GlobalTheory.Capelli.rowOp ℂ (GlobalTheory.LowIrr.zR P Q R S) c d v = 0) ∧ (∃ α : Fin R → ℂ, ∀ c, GlobalTheory.Capelli.rowOp ℂ (GlobalTheory.LowIrr.zR P Q R S) c c v = α c • v) ∧ (∀ c d : Fin S, c < d → GlobalTheory.Capelli.rowOp ℂ (GlobalTheory.LowIrr.yS P Q R S) c d v = 0) ∧ (∃ β : Fin S → ℂ, ∀ d, GlobalTheory.Capelli.rowOp ℂ (GlobalTheory.LowIrr.yS P Q R S) d d v = β d • v) := by
  first | exact @GlobalTheory.LowIrr.exists_joint_highest | exact GlobalTheory.LowIrr.exists_joint_highest | (intros; apply GlobalTheory.LowIrr.exists_joint_highest <;> assumption)
