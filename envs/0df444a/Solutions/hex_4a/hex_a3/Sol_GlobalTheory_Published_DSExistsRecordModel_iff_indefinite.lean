-- Prove2me | solution 1 for GlobalTheory.Published.DSExistsRecordModel.iff_indefinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:17:38.118892+00:00
-- url     : https://prove2.me/submissions/06e91354-aa3e-4772-aec5-b82b4d3e60dd

import Mathlib
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_24.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LowestRankThree_f0832d4281715cd2
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasModelOfAntitone
import Definitions.hex_d0.hex_85.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDefinite_9b8e3915dac6f7ef
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_be.hex_d8.Thm_GlobalTheory_CompactDS_exists_isDS_const
import Theorems.hex_1a.hex_20.Thm_GlobalTheory_Published_DSExistsModel_holds_rank_le_one
import Theorems.hex_0f.hex_53.Thm_GlobalTheory_Published_discreteSeriesExists_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta
noncomputable section
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.DSExistsRecordModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Published.DSExistsRecordModel
theorem _root_.solution : DiscreteSeriesExists ↔
    ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ), (∃ a b, ε a ≠ ε b) → Formalism.QuantumDeterminants.IsHCParam lam →
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsDS ε lam σ := by
  rw [discreteSeriesExists_iff]
  refine ⟨fun h n ε lam _ hl => h n ε lam hl, fun h n ε lam hl => ?_⟩
  by_cases hc : ∃ a b, ε a ≠ ε b
  · exact h n ε lam hc hl
  · push Not at hc
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact DSExistsModel.holds_rank_le_one 0 (by norm_num) ε lam hl
    · have : ε = fun _ => ε ⟨0, hn⟩ := funext fun a => hc _ _
      rw [this]
      exact GlobalTheory.CompactDS.exists_isDS_const _ _ _ hl
end GlobalTheory.Published.DSExistsRecordModel
