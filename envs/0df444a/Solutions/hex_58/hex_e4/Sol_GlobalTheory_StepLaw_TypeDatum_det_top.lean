-- Prove2me | solution 1 for GlobalTheory.StepLaw.TypeDatum.det_top
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:11:37.394291+00:00
-- url     : https://prove2.me/submissions/9034bd1a-2d63-4aee-ae01-0eafff5efc9d

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_4d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePlacesLocalDatumBlockTriangularLaw
import Theorems.hex_b9.hex_f2.Thm_Formalism_L2_DIV_diag_block_det_val
import Theorems.hex_05.hex_95.Thm_Formalism_L2_DIV_upper_block_val_submatrix
import Theorems.hex_3a.hex_cd.Thm_GlobalTheory_StepLaw_TypeDatum_blkOf_eq
import Theorems.hex_f1.hex_34.Thm_GlobalTheory_StepLaw_TypeDatum_blkOf_le
import Theorems.hex_d7.hex_a7.Thm_GlobalTheory_StepLaw_TypeDatum_mem_twoBlockTriangular_of_blockTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StepLaw GlobalTheory.StepLaw.TypeDatum
variable {κ : Type} [CommRing κ] {a b r t j : ℕ}
theorem solution (hab : a ≤ b) (ea : a = r + j * t) (eb : b = r + (j + 1) * t) {g : GL (Fin b) κ}
    (hg : g ∈ blockTri (blkOf r t)) :
    Matrix.GeneralLinearGroup.det g =
      Matrix.GeneralLinearGroup.det (upperLeftBlock hab g) * dBlk (blkOf r t) (j + 1) g := by
  have h2 := mem_twoBlockTriangular_of_blockTriangular ea eb hg
  apply Units.ext
  rw [Units.val_mul, Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_det_apply,
    diag_block_det_val _ hg, upper_block_val_submatrix hab h2,
    Matrix.twoBlockTriangular_det (g : Matrix (Fin b) (Fin b) κ) (fun i => i.val < a) (fun p hp q hq =>
      h2 (show blk2 a q < blk2 a p by simp [blk2, hp, hq]))]
  let e : Fin a ≃ {i : Fin b // i.val < a} :=
    { toFun := fun i => ⟨Fin.castLE hab i, i.2⟩
      invFun := fun i => ⟨i.1.val, i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e' : {i : Fin b // blkOf r t i = j + 1} ≃ {i : Fin b // ¬ i.val < a} :=
    Equiv.subtypeEquivRight fun i =>
      ⟨fun h h' => by have := blkOf_le ea i h'; omega, fun h => blkOf_eq ea eb i (not_lt.1 h)⟩
  rw [← Matrix.det_submatrix_equiv_self e, ← Matrix.det_submatrix_equiv_self e']
  rfl
