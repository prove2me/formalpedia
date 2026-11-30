-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.wb_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:29:34.094027+00:00
-- url     : https://prove2.me/submissions/316c0146-3794-4bf6-a98b-1d94e7c740ea

import Definitions.hex_e0.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_MemXspIff
import Definitions.hex_a0.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HermBvecEI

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
theorem _root_.solution {n : B.Mat k r} (hn : n ∈ Nset k r) {v : Fin (2 * r + k + 1) → ℂ}
    (hv : ∀ a : Fin r, v (esI k r a) = 0) : PI.UnitaryGroupMassFormula.GsFr.wbPart k r (n *ᵥ v) = PI.UnitaryGroupMassFormula.GsFr.wbPart k r v := by
  simp only [Formalism.QuantumDeterminants.Nset, Set.mem_setOf_eq] at hn
  obtain ⟨-, h1, h2⟩ := hn
  funext i
  unfold wbPart
  split_ifs with hi
  · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
    · rw [h2 i i hi.1 hi.2 hi.1, if_pos rfl, one_mul]
    · intro j _ hji
      by_cases hj1 : j.val < r
      · have hle : (⟨j.val, hj1⟩ : Fin r).val ≤ i.val := by
          show j.val ≤ i.val
          omega
        have hc := h1 ⟨j.val, hj1⟩ i hle
        have he : eI k r ⟨j.val, hj1⟩ = j := Fin.ext rfl
        rw [he] at hc
        rw [hc, if_neg (fun h => hji h.symm), zero_mul]
      · by_cases hj2 : j.val ≤ r + k
        · rw [h2 i j (by omega) hj2 hi.1, if_neg (fun h => hji h.symm), zero_mul]
        · have hjl := j.isLt
          have hes : j = esI k r ⟨2 * r + k - j.val, by omega⟩ :=
            Fin.ext (by simp only [esI, Fin.val_mk]; omega)
          rw [hes, hv, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rfl
end PI.UnitaryGroupMassFormula.GsFr
