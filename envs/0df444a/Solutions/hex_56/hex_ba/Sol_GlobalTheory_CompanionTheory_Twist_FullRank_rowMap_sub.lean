-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Twist.FullRank.rowMap_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:05:59.707186+00:00
-- url     : https://prove2.me/submissions/51565585-d691-4539-9623-479ff5970307

import Mathlib
import Definitions.hex_0e.hex_65.Def_Formalism_LatticeRigidity_HeightMinimum_PackingCountGeometricMean
import Definitions.hex_b8.hex_33.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_NormDetLeFactorialMulProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Twist GlobalTheory.CompanionTheory.Twist.FullRank
variable {E : Type} [Field E] {ι : Type} [Fintype ι] {a : ℕ}
namespace GlobalTheory.CompanionTheory.Twist.FullRank
theorem _root_.solution (ε : ι → E →+* ℂ) (A : ι → Matrix (Fin a) (Fin a) ℂ) (v w : Fin a → E) :
    rowMap ε A (v - w) = rowMap ε A v - rowMap ε A w := by
  funext i
  have : (fun j => ε i (v j - w j)) = (fun j => ε i (v j)) - (fun j => ε i (w j)) := by
    funext j; simp
  simp only [rowMap, Pi.sub_apply]
  rw [this, sub_vecMul]
end GlobalTheory.CompanionTheory.Twist.FullRank
