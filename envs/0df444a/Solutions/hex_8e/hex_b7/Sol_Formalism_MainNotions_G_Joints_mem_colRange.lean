-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.mem_colRange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:55:41.03495+00:00
-- url     : https://prove2.me/submissions/5cc9cc03-7e1e-4a6a-a55f-2270f013c23b

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_67.hex_cd.Thm_Formalism_MainNotions_G_Joints_abs_le_alt
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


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
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution {N n : ℕ} (mu : Fin (N + 1) → Fin n → ℤ) {i1 i2 : Fin (N + 1)} {a a' : Fin n} {c : ℤ}
    (h1 : mu i1 a < c) (h2 : c ≤ mu i2 a') : c ∈ colRange mu := by
  have t1 := abs_le_alt mu i1 a
  have t2 := abs_le_alt mu i2 a'
  have t3 := neg_abs_le (mu i1 a)
  have t4 := le_abs_self (mu i2 a')
  show c ∈ Finset.Icc (-(∑ i, ∑ m, |mu i m|)) (∑ i, ∑ m, |mu i m|)
  rw [Finset.mem_Icc]
  constructor <;> linarith
end Formalism.MainNotions.G.Joints
