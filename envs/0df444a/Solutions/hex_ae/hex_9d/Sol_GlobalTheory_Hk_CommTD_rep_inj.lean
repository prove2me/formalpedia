-- Prove2me | solution 1 for GlobalTheory.Hk.CommTD.rep_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:22:34.414155+00:00
-- url     : https://prove2.me/submissions/3f56d97c-bb7e-4c3c-a344-7e25e46aba36

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_39.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulOfDetZero
import Definitions.hex_54.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamond
import Theorems.hex_25.hex_17.Thm_GlobalTheory_Hk_CommTD_rep_none_entries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
noncomputable section
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.CommTD
namespace GlobalTheory.Hk.CommTD
theorem _root_.solution {q : ℕ} (hp : q.Prime) (w : SL(2, ℤ)) (γ : SL(2, ℤ)) {x y : Option (Fin q)}
    (h : rep q w x = γ.1 * rep q w y) : x = y := by
  have hnd : ¬ (q : ℤ) ∣ 1 := fun h => hp.not_dvd_one (by exact_mod_cast h)
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  have dγ := γ.det_coe
  have dw := w.det_coe
  rw [Matrix.det_fin_two] at dγ dw
  obtain ⟨e00, e01, e10, e11⟩ := rep_none_entries q w
  rcases x with _ | u <;> rcases y with _ | v
  · rfl
  · simp [rep, tri, Matrix.mul_apply, Fin.sum_univ_two, e00, e10] at h00 h10
    exact absurd ⟨w 0 0 * γ 1 1 - γ 0 1 * w 1 0, by rw [← h00, ← h10] at dγ; linear_combination -dγ⟩ hnd
  · simp [rep, tri, Matrix.mul_apply, Fin.sum_univ_two, e00, e10] at h00 h10
    exact absurd ⟨γ 0 0 * w 0 0 + γ 0 1 * w 1 0, by linear_combination h00⟩ hnd
  · simp [rep, tri, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 ⊢
    rw [← h00] at h01
    have : (u : ℤ) ≡ (v : ℤ) [ZMOD q] := (Int.modEq_iff_dvd.2 ⟨γ 0 1, by linear_combination h01⟩).symm
    have h2 : (u : ℕ) ≡ (v : ℕ) [MOD q] := Int.natCast_modEq_iff.1 this
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt h2 u.2 v.2)
end GlobalTheory.Hk.CommTD
