-- Prove2me | solution 1 for PI.AmpOrbQuot.nset_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:17:01.894347+00:00
-- url     : https://prove2.me/submissions/e4826fb3-57b4-4876-beed-52fdebf4e586

import Definitions.hex_48.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_FlagMatLower
import Definitions.hex_0d.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_IsClosedRStab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.AmpOrbQuot
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}
namespace PI.AmpOrbQuot
theorem _root_.solution (a : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) :
    a ∈ Nset k r ↔ a ∈ UH (Hpk k r) ∧ a.BlockTriangular (nβ k r) ∧ NDiag a := by
  have hE : ∀ (j : Fin (2 * r + k + 1)) (hj : j.val < r), eI k r ⟨j.val, hj⟩ = j :=
    fun j hj => Fin.ext rfl
  constructor
  · rintro ⟨hU, h2, h3⟩
    refine ⟨hU, ?_, ?_⟩
    · intro i j hij
      have hne : i ≠ j := by
        rintro rfl
        exact lt_irrefl _ hij
      unfold nβ at hij
      by_cases hj : j.val < r
      · have hle : j.val ≤ i.val := by split_ifs at hij <;> omega
        have := h2 ⟨j.val, hj⟩ i hle
        rw [hE j hj, if_neg hne] at this
        exact this
      · have hj2 : j.val ≤ r + k := by split_ifs at hij <;> omega
        have hi : r ≤ i.val := by split_ifs at hij <;> omega
        have := h3 i j (by omega) hj2 hi
        rw [if_neg hne] at this
        exact this
    · intro i j hij hjr
      unfold nβ at hij hjr
      rw [Matrix.one_apply]
      by_cases hj : j.val < r
      · have hv : i.val = j.val := by split_ifs at hij <;> omega
        have hieq : i = j := Fin.ext hv
        have := h2 ⟨j.val, hj⟩ i (by show j.val ≤ i.val; omega)
        rw [hE j hj] at this
        exact this
      · have hj2 : j.val ≤ r + k := by split_ifs at hjr <;> omega
        have hi : r ≤ i.val := by split_ifs at hij <;> omega
        exact h3 i j (by omega) hj2 hi
  · rintro ⟨hU, hB, hD⟩
    refine ⟨hU, ?_, ?_⟩
    · intro b i hbi
      have hjv : (eI k r b).val = b.val := rfl
      have hb := b.isLt
      by_cases hie : i = eI k r b
      · rw [if_pos hie, hie]
        have := hD (eI k r b) (eI k r b) rfl (by unfold nβ; split_ifs <;> omega)
        rw [this, Matrix.one_apply_eq]
      · rw [if_neg hie]
        have hne : i.val ≠ b.val := fun h => hie (Fin.ext (by rw [h, hjv]))
        apply hB
        unfold nβ
        split_ifs <;> omega
    · intro i j hj1 hj2 hi
      by_cases hij : i = j
      · rw [if_pos hij, hij]
        have := hD j j rfl (by unfold nβ; split_ifs <;> omega)
        rw [this, Matrix.one_apply_eq]
      · rw [if_neg hij]
        have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        by_cases hik : i.val ≤ r + k
        · have := hD i j (by unfold nβ; split_ifs <;> omega) (by unfold nβ; split_ifs <;> omega)
          rw [this, Matrix.one_apply_ne hij]
        · apply hB
          unfold nβ
          split_ifs <;> omega
end PI.AmpOrbQuot
