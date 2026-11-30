-- Prove2me | solution 1 for ColomboGeneralK2.localPfAux_map
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:23:33.318639+00:00
-- url     : https://prove2.me/submissions/e9487e76-690e-4d51-86d1-de3e9575c281

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Mathlib.Data.List.FinRange
import Definitions.hex_6a.hex_ff.Def_ColomboGeneralK2_PfAgreement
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
theorem _root_.solution (A : I → I → R) (f : J → I) (fuel : Nat) (js : List J) :
    localPfAux A fuel (js.map f) =
      localPfAux (fun i j ↦ A (f i) (f j)) fuel js := by
  induction fuel generalizing js with
  | zero => cases js <;> rfl
  | succ fuel ih =>
      cases js with
      | nil => rfl
      | cons j js =>
          simp only [List.map_cons, localPfAux]
          let e : Fin (List.map f js).length ≃ Fin js.length :=
            finCongr (List.length_map f)
          rw [← e.sum_comp (fun x : Fin js.length ↦
            (-1 : R) ^ (x : Nat) * A (f j) (f (js.get x)) *
              localPfAux (fun i j ↦ A (f i) (f j)) fuel (js.eraseIdx x))]
          apply Fintype.sum_congr
          intro k
          simp only [e, finCongr_apply, List.get_eq_getElem,
            List.getElem_map, List.eraseIdx_map, ih]
          rfl
end ColomboGeneralK2
