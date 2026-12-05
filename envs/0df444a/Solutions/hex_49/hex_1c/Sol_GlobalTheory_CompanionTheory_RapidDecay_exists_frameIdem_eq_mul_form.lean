-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RapidDecay.exists_frameIdem_eq_mul_form
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:04:13.024522+00:00
-- url     : https://prove2.me/submissions/dd9ac5e2-c7f7-4c74-a0d1-62ba196989dd

import Mathlib
import Definitions.hex_72.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodConstOfAniso
import Definitions.hex_e9.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumFrameIdem
import Definitions.hex_7b.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentFrameLevelTriangular
import Theorems.hex_0a.hex_e6.Thm_GlobalTheory_CompanionTheory_RapidDecay_cT_pre_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RapidDecay
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RapidDecay
variable {E : Type} [Field E] {n r : ℕ} {S : E →+* E} {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}
theorem solution (s : Fin r) {α : FrameIx r} (h : frameLev s α = 0) :
    ∃ Q : Matrix (Fin n) (Fin (s.val + 1)) E, frameIdem S J X Y α = Q * (cT S (pre X s) * J) := by
  rcases α with _ | a | a
  · simp [frameLev] at h
  · by_cases ha : a ≤ s <;> simp [frameLev, ha] at h
  · have ha : a ≤ s := by
      by_contra ha
      simp [frameLev, ha] at h
    have hlt : a.val < s.val + 1 := Nat.lt_succ_of_le (Fin.le_def.1 ha)
    let P : Matrix (Fin r) (Fin (s.val + 1)) E := single a ⟨a.val, hlt⟩ (1 : E)
    refine ⟨Y * P, ?_⟩
    have e : (single a a (1 : E) : Matrix (Fin r) (Fin r) E) * (cT S X * J) = P * (cT S (pre X s) * J) := by
      rw [cT_pre_mul]
      ext i l
      by_cases hi : i = a
      · subst hi
        simp [P, Matrix.mul_apply, Matrix.single_apply]
      · simp [P, Matrix.mul_apply, Matrix.single_apply, Ne.symm hi]
    simp only [frameIdem]
    rw [Matrix.mul_assoc, e, Matrix.mul_assoc]
