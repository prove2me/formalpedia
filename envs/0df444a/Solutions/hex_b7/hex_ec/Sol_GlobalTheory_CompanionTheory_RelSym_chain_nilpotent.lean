-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RelSym.chain_nilpotent
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:21:07.180584+00:00
-- url     : https://prove2.me/submissions/d79cfb7c-6bfc-4f86-8fba-e3a27bcc8e25

import Mathlib
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_5c.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_WildPro
import Definitions.hex_fd.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationSymmetry
import Theorems.hex_6c.hex_65.Thm_GlobalTheory_CompanionTheory_RelSym_comm_sup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RelSym
variable {G : Type*} [Group G]
theorem solution {Q : Type*} [Group Q] [Group.IsNilpotent Q] (C : Subgroup Q)
    (hC : ⁅C, C⁆ = ⊥) (R : Subgroup Q → Prop) (h0 : R ⊤)
    (hs : ∀ D D' : Subgroup Q, R D → C ≤ D' → D' ≤ D → ⁅D, D⁆ ≤ D' → R D') : R C := by
  obtain ⟨n, hn⟩ := nilpotent_iff_lowerCentralSeries.mp (inferInstance : Group.IsNilpotent Q)
  have key : ∀ m, R (C ⊔ (⊤ : Subgroup Q).lowerCentralSeries m) := by
    intro m
    induction m with
    | zero => simpa using h0
    | succ m ih =>
      refine hs _ _ ih le_sup_left (sup_le_sup_left (lowerCentralSeries_antitone _ (Nat.le_succ m)) _) ?_
      have hL : ⁅(⊤ : Subgroup Q).lowerCentralSeries m, ⊤⁆ ≤
          (⊤ : Subgroup Q).lowerCentralSeries (m + 1) := (lowerCentralSeries_succ _ _).ge
      refine le_trans (comm_sup (N := (⊤ : Subgroup Q).lowerCentralSeries (m + 1)) ?_ ?_ ?_) le_sup_right
      · rw [hC]; exact bot_le
      · exact le_trans (Subgroup.commutator_mono le_rfl le_top) hL
      · rw [Subgroup.commutator_comm]
        exact le_trans (Subgroup.commutator_mono le_rfl le_top) hL
  simpa [hn] using key n
