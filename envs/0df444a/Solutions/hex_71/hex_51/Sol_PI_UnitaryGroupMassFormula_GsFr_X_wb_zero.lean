-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.X_wb_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:40:46.655165+00:00
-- url     : https://prove2.me/submissions/7be2e2f0-8b3b-45dc-8320-ed454376a0c4

import Definitions.hex_70.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_FixOfPos
import Definitions.hex_26.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfIso
import Theorems.hex_e8.hex_6a.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_add
import Theorems.hex_6d.hex_12.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_smul
import Theorems.hex_e0.hex_d0.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_add
import Theorems.hex_b9.hex_8d.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution {v : Fin (2 * r + k + 1) → ℂ} (hX : v ∈ Xsp k r) (hW : inWb k r v) : v = 0 := by
  have hlow : ∀ i : Fin (2 * r + k + 1), r ≤ (i : ℕ) → v i = 0 := by
    clear hW
    unfold Xsp at hX
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      intro i hi
      unfold bvec eI
      dsimp only
      rw [Pi.single_apply, if_neg]
      intro h
      have h1 := congrArg Fin.val h
      simp only [Fin.val_mk] at h1
      have := a.isLt
      omega
    | zero =>
      intro i _
      rfl
    | add x y _ _ hx hy =>
      intro i hi
      simp [hx i hi, hy i hi]
    | smul c x _ hx =>
      intro i hi
      simp [hx i hi]
  funext i
  by_cases hi : (i : ℕ) < r
  · exact hW i (Or.inl hi)
  · exact hlow i (by omega)
end PI.UnitaryGroupMassFormula.GsFr
