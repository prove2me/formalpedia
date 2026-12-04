-- Prove2me | solution 1 for GlobalTheory.IntTerm.lo_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:14:35.192479+00:00
-- url     : https://prove2.me/submissions/30445cda-3ab4-4a89-844b-1cea414ee4fa

import Mathlib
import Definitions.hex_49.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IndepOfGqNeZero
import Definitions.hex_5c.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMassConst
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_IntTerm_up_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E]
variable {m : ℕ} {u v : Matrix (Fin m) (Fin m) E}
namespace GlobalTheory.IntTerm
theorem _root_.solution (hu : IsLo u) (hv : IsLo v) : IsLo (u * v) := by
  have t {w : Matrix (Fin m) (Fin m) E} (h : IsLo w) : IsUp wᵀ :=
    fun i j => ⟨(h j i).1, fun e => (h j i).2 e.symm⟩
  have := up_mul (t hv) (t hu)
  rw [← Matrix.transpose_mul] at this
  exact fun i j => ⟨(this j i).1, fun e => (this j i).2 e.symm⟩
end GlobalTheory.IntTerm
