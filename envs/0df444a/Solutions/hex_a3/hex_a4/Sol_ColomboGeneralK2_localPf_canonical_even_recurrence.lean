-- Prove2me | solution 1 for ColomboGeneralK2.localPf_canonical_even_recurrence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:25:52.121424+00:00
-- url     : https://prove2.me/submissions/890628b4-c672-44b8-87fc-b51a59492489

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Mathlib.Data.List.FinRange
import Definitions.hex_6a.hex_ff.Def_ColomboGeneralK2_PfAgreement
import Theorems.hex_36.hex_ea.Thm_ColomboGeneralK2_localPf_cons
import Theorems.hex_71.hex_6e.Thm_ColomboGeneralK2_canonicalRows_even_cons
import Theorems.hex_94.hex_9c.Thm_ColomboGeneralK2_canonicalTail_get
import Theorems.hex_0f.hex_fd.Thm_ColomboGeneralK2_localPf_canonicalTail_eraseIdx
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply



set_option autoImplicit true
open ColomboGeneralK2
variable {R I J : Type*} [CommRing R]
namespace ColomboGeneralK2
theorem _root_.solution (n : Nat)
    (A : Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) R) :
    localPf A (List.ofFn id) =
      ∑ k : Fin (2 * n + 1),
        (-1 : R) ^ (k : Nat) * A 0 (Fin.succ k) *
          localPf
            (A.submatrix (fun row ↦ Fin.succ (k.succAbove row))
              (fun col ↦ Fin.succ (k.succAbove col)))
            (List.ofFn id) := by
  change localPf (fun row col ↦ A row col) (List.ofFn id) = _
  rw [canonicalRows_even_cons, localPf_cons]
  let tail : List (Fin (2 * (n + 1))) :=
    List.ofFn (fun row : Fin (2 * n + 1) ↦ Fin.succ row)
  let e : Fin tail.length ≃ Fin (2 * n + 1) :=
    finCongr (by simp [tail])
  rw [← e.sum_comp (fun k : Fin (2 * n + 1) ↦
    (-1 : R) ^ (k : Nat) * A 0 (Fin.succ k) *
      localPf
        (A.submatrix (fun row ↦ Fin.succ (k.succAbove row))
          (fun col ↦ Fin.succ (k.succAbove col)))
        (List.ofFn id))]
  apply Fintype.sum_congr
  intro k
  change
    (-1 : R) ^ (k : Nat) * A 0 (tail.get k) * localPf A (tail.eraseIdx k) = _
  have hkval : (e k : Nat) = (k : Nat) := by
    simp [e, finCongr_apply]
  have hget : tail.get k = Fin.succ (e k) := by
    let k' : Fin tail.length :=
      ⟨e k, by simpa [tail] using (e k).isLt⟩
    have hkk : k = k' := by
      apply Fin.ext
      exact hkval.symm
    calc tail.get k = tail.get k' := congrArg tail.get hkk
      _ = Fin.succ (e k) := canonicalTail_get n (e k)
  rw [hget]
  have herase : tail.eraseIdx (k : Nat) = tail.eraseIdx (e k : Nat) := by
    rw [hkval]
  rw [herase]
  rw [show (-1 : R) ^ (k : Nat) = (-1 : R) ^ (e k : Nat) by rw [hkval]]
  exact congrArg
    (fun x ↦ (-1 : R) ^ (e k : Nat) * A 0 (Fin.succ (e k)) * x)
    (localPf_canonicalTail_eraseIdx A (e k))
end ColomboGeneralK2
