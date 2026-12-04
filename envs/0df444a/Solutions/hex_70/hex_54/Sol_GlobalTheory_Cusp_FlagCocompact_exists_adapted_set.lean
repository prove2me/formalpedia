-- Prove2me | solution 1 for GlobalTheory.Cusp.FlagCocompact.exists_adapted_set
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:23:56.28355+00:00
-- url     : https://prove2.me/submissions/f6300334-a1aa-4afd-932c-e7e103a2e083

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
import Definitions.hex_93.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemExtSubSpanDepth
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cusp GlobalTheory.Cusp.FlagCocompact
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups GlobalTheory.AutFunCompare
namespace GlobalTheory.Cusp.FlagCocompact
theorem _root_.solution {K M : Type} [Field K] [AddCommGroup M] [Module K M] (X : ℕ → Submodule K M)
    (hX : Monotone X) (h0 : X 0 = ⊥) (k : ℕ) :
    ∃ s : Set M, LinearIndepOn K id s ∧ s ⊆ X k ∧ ∀ i ≤ k, X i ≤ Submodule.span K (s ∩ X i) := by
  induction k with
  | zero => exact ⟨∅, linearIndepOn_empty _ _, Set.empty_subset _, fun i hi => by
      rw [Nat.le_zero.1 hi, h0]; exact bot_le⟩
  | succ k ih =>
    obtain ⟨s, hs, h1, h2⟩ := ih
    have h3 : s ⊆ X (k + 1) := h1.trans (hX k.le_succ)
    refine ⟨hs.extend h3, hs.linearIndepOn_extend h3, hs.extend_subset h3, fun i hi => ?_⟩
    rcases Nat.le_succ_iff.1 hi with h | rfl
    · exact (h2 i h).trans (Submodule.span_mono (Set.inter_subset_inter_left _ (hs.subset_extend h3)))
    · rw [Set.inter_eq_left.2 (hs.extend_subset h3)]
      exact hs.subset_span_extend h3
end GlobalTheory.Cusp.FlagCocompact
