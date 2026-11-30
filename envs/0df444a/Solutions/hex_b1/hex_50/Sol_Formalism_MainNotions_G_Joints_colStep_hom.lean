-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.colStep_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:34:16.183225+00:00
-- url     : https://prove2.me/submissions/575252a2-042d-47f4-8ddc-659c926f4e46

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_2e.hex_80.Thm_Formalism_MainNotions_G_Joints_wedgeR_hom
import Theorems.hex_7b.hex_43.Thm_Formalism_MainNotions_G_Joints_contrR_hom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {R : Type*} [CommRing R] {N n : ℕ} {de : Fin N → ℕ} {F G : MvPolynomial (Fin N × Fin n) R}
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (c : ℤ) (hP hN : ℕ) (hne : hP ≠ hN) (j0 : Fin N)
    (K : Finset (Fin n) → MvPolynomial (Fin N × Fin n) R) (hK : ∀ J, HomD de (K J)) (J : Finset (Fin n)) :
    HomD (fun i => (if i = j0 then 1 else 0) + de i) (colStep c hP hN (letVec R j0) K J) := by
  unfold colStep
  split_ifs
  · exact wedgeR_hom j0 K hK J
  · exact contrR_hom j0 K hK J
  · exact contrR_hom j0 K hK J
  · exact wedgeR_hom j0 K hK J
  · omega
end Formalism.MainNotions.G.Joints
