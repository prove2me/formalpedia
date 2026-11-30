-- Prove2me | solution 1 for GlobalTheory.Strata.face_face
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:30:24.491802+00:00
-- url     : https://prove2.me/submissions/81b65c3d-1dce-4790-a196-f4a5c5f1d1b0

import Mathlib
import Definitions.hex_44.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReductionUniformizerPoint
import Theorems.hex_89.hex_49.Thm_GlobalTheory_Strata_orderEmbOfFin_erase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.Strata
variable {X : Scheme.{0}} {ι : Type} (I : ι → X.IdealSheafData)
variable [LinearOrder ι]
namespace GlobalTheory.Strata
theorem _root_.solution {s : ℕ} (S : Idx ι (s + 2)) {i j : Fin (s + 2)} (hij : i ≤ j) :
    (face (face S j.succ) i).1 = (face (face S i.castSucc) j).1 := by
  simp only [face]
  rw [orderEmbOfFin_erase, orderEmbOfFin_erase,
    Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.2 hij),
    Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 hij)]
  exact Finset.erase_right_comm
end GlobalTheory.Strata
