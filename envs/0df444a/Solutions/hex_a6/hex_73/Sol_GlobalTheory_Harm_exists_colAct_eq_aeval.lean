-- Prove2me | solution 1 for GlobalTheory.Harm.exists_colAct_eq_aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T21:30:57.502924+00:00
-- url     : https://prove2.me/submissions/5093072d-e475-4a25-9638-c69c22db1824

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Theorems.hex_9c.hex_6f.Thm_GlobalTheory_Harm_colDer_X_xVar
import Theorems.hex_69.hex_5f.Thm_GlobalTheory_Harm_colDer_X_yVar
import Theorems.hex_5e.hex_e3.Thm_GlobalTheory_Harm_colAct_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} {p q : ℕ} {κ : Type*}
variable [Fintype κ] [DecidableEq κ] [DecidableEq T]
namespace GlobalTheory.Harm
theorem _root_.solution (t : T) {k l : κ} (hkl : k ≠ l) (s : R) :
    ∃ g : T → GL κ R, ∀ P : Poly R T p q κ,
      colAct R T p q κ g P = aeval (fun v => X v + s • colDer R p q t k l (X v)) P := by
  let g₀ : GL κ R := ⟨transvection l k (-s), transvection l k s,
    by rw [transvection_mul_transvection_same _ _ hkl.symm, neg_add_cancel, transvection_zero],
    by rw [transvection_mul_transvection_same _ _ hkl.symm, add_neg_cancel, transvection_zero]⟩
  refine ⟨Pi.mulSingle t g₀, fun P => ?_⟩
  rw [colAct_apply]
  refine DFunLike.congr_fun (MvPolynomial.algHom_ext fun ⟨t', r, j⟩ => ?_) P
  rcases r with a | b
  · rw [colSubst_X_xVar, aeval_X, colDer_X_xVar]
    by_cases ht : t' = t
    · subst ht
      have : (((Pi.mulSingle t' g₀ : T → GL κ R) t')⁻¹ : GL κ R).val j =
          Pi.single j 1 + (if j = l then s else 0) • Pi.single k 1 := by
        ext i
        simp [g₀, transvection, Matrix.one_apply, Matrix.single_apply, Pi.single_apply, eq_comm, ite_and]
        split_ifs <;> simp_all
      rw [this, map_add, map_smul, xForm_single, xForm_single]
      by_cases hj : j = l <;> simp [hj]
    · have : (((Pi.mulSingle t g₀ : T → GL κ R) t')⁻¹ : GL κ R).val j = Pi.single j 1 := by
        ext i
        simp [Pi.mulSingle_eq_of_ne ht, Matrix.one_apply, Pi.single_apply, eq_comm]
      rw [this, xForm_single]; simp [ht]
  · rw [colSubst_X_yVar, aeval_X, colDer_X_yVar]
    by_cases ht : t' = t
    · subst ht
      have : (fun i => (((Pi.mulSingle t' g₀ : T → GL κ R) t') : GL κ R).val i j) =
          Pi.single j 1 + (if j = k then -s else 0) • Pi.single l 1 := by
        ext i
        simp [g₀, transvection, Matrix.one_apply, Matrix.single_apply, Pi.single_apply, eq_comm, ite_and]
        split_ifs <;> simp_all
      rw [this, map_add, map_smul, yForm_single, yForm_single]
      by_cases hj : j = k <;> simp [hj]
    · have : (fun i => (((Pi.mulSingle t g₀ : T → GL κ R) t') : GL κ R).val i j) = Pi.single j 1 := by
        ext i
        simp [Pi.mulSingle_eq_of_ne ht, Matrix.one_apply, Pi.single_apply, eq_comm]
      rw [this, yForm_single]; simp [ht]
end GlobalTheory.Harm
