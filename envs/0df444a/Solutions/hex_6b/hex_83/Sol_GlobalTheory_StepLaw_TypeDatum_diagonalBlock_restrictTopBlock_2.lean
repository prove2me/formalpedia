-- Prove2me | solution 2 for GlobalTheory.StepLaw.TypeDatum.diagonalBlock_restrictTopBlock
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T20:43:32.634548+00:00
-- url     : https://prove2.me/submissions/3f70f0dd-28c1-4675-b716-9257df7a0519

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_4d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePlacesLocalDatumBlockTriangularLaw
import Theorems.hex_3a.hex_cd.Thm_GlobalTheory_StepLaw_TypeDatum_blkOf_eq
import Theorems.hex_d7.hex_a7.Thm_GlobalTheory_StepLaw_TypeDatum_mem_twoBlockTriangular_of_blockTriangular
import Theorems.hex_fe.hex_20.Thm_GlobalTheory_StepLaw_TypeDatum_top_mem
import Theorems.hex_b9.hex_f2.Thm_Formalism_L2_DIV_diag_block_det_val
import Theorems.hex_05.hex_95.Thm_Formalism_L2_DIV_upper_block_val_submatrix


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
namespace GlobalTheory.StepLaw.TypeDatum
theorem _root_.solution (hab : a ≤ b) (ea : a = r + j * t) (eb : b = r + (j + 1) * t) {g : GL (Fin b) κ}
    (hg : g ∈ blockTri (blkOf r t)) {c : ℕ} (hc : c ≤ j) :
    dBlk (blkOf r t) c (upperLeftBlock hab g) = dBlk (blkOf r t) c g := by
  have h2 := mem_twoBlockTriangular_of_blockTriangular ea eb hg
  apply Units.ext
  rw [diag_block_det_val c (top_mem hab h2 hg), diag_block_det_val c hg, upper_block_val_submatrix hab h2]
  have hlt : ∀ i : {i : Fin b // blkOf r t i = c}, i.1.val < a := fun i => by
    by_contra hi
    have := blkOf_eq ea eb i.1 (not_lt.1 hi)
    have := i.2
    omega
  let e : {i : Fin a // blkOf r t i = c} ≃ {i : Fin b // blkOf r t i = c} :=
    { toFun := fun i => ⟨Fin.castLE hab i.1, i.2⟩
      invFun := fun i => ⟨⟨i.1.val, hlt i⟩, i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Matrix.det_submatrix_equiv_self e]
  rfl
end GlobalTheory.StepLaw.TypeDatum
