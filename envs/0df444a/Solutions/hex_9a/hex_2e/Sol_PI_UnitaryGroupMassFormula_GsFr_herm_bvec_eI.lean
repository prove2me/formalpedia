-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.herm_bvec_eI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:02:24.340531+00:00
-- url     : https://prove2.me/submissions/517e81e9-a03e-4b9f-8852-b5f7e7ac9f56

import Definitions.hex_e0.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_MemXspIff
import Definitions.hex_a0.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HermBvecEI
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key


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
theorem _root_.solution (v : Fin (2 * r + k + 1) → ℂ) (a : Fin r) :
    herm (Hpk k r) v (bvec (eI k r a)) = v (esI k r a) := by
  have ha := a.isLt
  have key : ∀ j, Hpk k r (eI k r a) j = if j = esI k r a then 1 else 0 := by
    intro j
    by_cases hj : j = esI k r a
    · subst hj
      rw [if_pos rfl]
      simp only [Hpk, eI, esI, Fin.val_mk]
      have h3 : ¬ r ≤ (a : ℕ) := by omega
      simp only [h3, false_and, if_false]
      split_ifs <;> first | rfl | (exfalso; omega) | omega
    · rw [if_neg hj]
      have hj' : (j : ℕ) ≠ (esI k r a : ℕ) := fun h => hj (Fin.ext h)
      simp only [Hpk, eI, esI, Fin.val_mk] at hj' ⊢
      have h3 : ¬ r ≤ (a : ℕ) := by omega
      simp only [h3, false_and, if_false]
      split_ifs <;> first | rfl | (exfalso; omega) | omega
  unfold herm bvec
  have hs : star (Pi.single (eI k r a) (1 : ℂ) : Fin (2 * r + k + 1) → ℂ) = Pi.single (eI k r a) 1 := by
    ext i
    by_cases h : i = eI k r a <;> simp [Pi.single_apply, h]
  rw [hs]
  simp [key, Matrix.mulVec, dotProduct, Pi.single_apply]
end PI.UnitaryGroupMassFormula.GsFr
