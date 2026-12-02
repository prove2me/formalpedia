-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.Rad.ret_at
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:38:34.722024+00:00
-- url     : https://prove2.me/submissions/3d6ea5a8-e789-4029-8880-331274de4f13

import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_cb.hex_78.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothLevOfCk
import Definitions.hex_5b.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothnessOnGoodSet
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_38.hex_ce.Def_Formalism_HermitianCurvature_TopDensNonnegOfKappa
import Definitions.hex_da.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeylCellRange_ReflectionMultiplicationOnBigCell
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.Rad
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Ux10
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
theorem _root_.solution {g₀ : B.Mat k r} (hg₀ : g₀ ∈ B.GV k r) : ret g₀ g₀ = g₀  := by
  classical
  have hrow : ∀ i l : Fin (2 * r + k + 1), Hpk k r i l =
      if (i.val < r ∨ r + k < i.val) then (if l.val + i.val = 2 * r + k then 1 else 0)
      else (if i = l then (if i.val = r + k then -1 else 1) else 0) := by
    intro i l
    have := i.isLt
    have := l.isLt
    unfold Hpk
    split_ifs <;> first | rfl | (exfalso; (try simp [Fin.ext_iff] at *); omega)
  have hHH : Hpk k r * Hpk k r = 1 := by
    ext i j
    have := i.isLt
    have := j.isLt
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi : i.val < r ∨ r + k < i.val
    · have hl : (2 * r + k - i.val) < 2 * r + k + 1 := by omega
      have hh : (2 * r + k - i.val < r ∨ r + k < 2 * r + k - i.val) := by omega
      rw [Finset.sum_eq_single ⟨2 * r + k - i.val, hl⟩]
      · rw [hrow i ⟨2 * r + k - i.val, hl⟩, hrow ⟨2 * r + k - i.val, hl⟩ j]
        simp only [if_pos hi, if_pos hh]
        by_cases hij : i = j
        · subst hij
          rw [if_pos (show (i.val + (2 * r + k - i.val) = 2 * r + k) by omega), if_pos rfl]
          rw [if_pos (show (2 * r + k - i.val + i.val = 2 * r + k) by omega)]
          simp
        · have h2 : ¬ (j.val + (2 * r + k - i.val) = 2 * r + k) := by
            intro h; apply hij; ext; omega
          rw [if_neg h2, if_neg hij]
          simp
      · intro l _ hl'
        have := l.isLt
        rw [hrow i l]
        have h3 : ¬ (l.val + i.val = 2 * r + k) := by
          intro h; apply hl'; ext; show l.val = 2 * r + k - i.val; omega
        simp only [if_pos hi, if_neg h3]
        simp
      · simp
    · have hn : ¬ (i.val < r ∨ r + k < i.val) := hi
      push_neg at hi
      rw [Finset.sum_eq_single i]
      · rw [hrow i i, hrow i j]
        simp only [if_neg hn]
        by_cases hij : i = j
        · subst hij
          by_cases h : i.val = r + k <;> simp [h]
        · simp [hij]
      · intro l _ hl'
        rw [hrow i l]
        simp only [if_neg hn, if_neg (Ne.symm hl')]
        simp
      · simp
  have hg : g₀ᴴ * Hpk k r * g₀ = Hpk k r := hg₀
  have hs' : g₀⁻¹ = Hpk k r * g₀ᴴ * Hpk k r := by
    apply Matrix.inv_eq_left_inv
    calc Hpk k r * g₀ᴴ * Hpk k r * g₀ = Hpk k r * (g₀ᴴ * Hpk k r * g₀) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hg, hHH]
  have h1 : g₀⁻¹ * g₀ = 1 := by
    rw [hs']
    calc Hpk k r * g₀ᴴ * Hpk k r * g₀ = Hpk k r * (g₀ᴴ * Hpk k r * g₀) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hg, hHH]
  unfold ret
  rw [h1]
  simp [P.Ux10.kap, P.Ux10.prj, P.Ux10.iot]

