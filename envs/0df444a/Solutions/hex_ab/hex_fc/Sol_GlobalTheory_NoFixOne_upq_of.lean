-- Prove2me | solution 1 for GlobalTheory.NoFixOne.upq_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:17:34.267885+00:00
-- url     : https://prove2.me/submissions/bef1aaad-1e4e-432e-a538-a91cd30d24b1

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_73.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionVanishing
import Theorems.hex_9b.hex_5f.Thm_GlobalTheory_NoFixOne_jm_comm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.NoFixOne
open MvPolynomial Formalism.BasicNotions.TH
theorem solution {P Q : ℕ} (A : Mat P Q) (hA : IsKC A) (hs : Aᴴ = -A) : A ∈ upq P Q := by
  show Aᴴ * Jm P Q + Jm P Q * A = 0
  rw [hs, jm_comm A hA]; simp
