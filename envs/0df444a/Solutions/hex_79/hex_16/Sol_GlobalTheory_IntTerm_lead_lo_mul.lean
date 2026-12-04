-- Prove2me | solution 1 for GlobalTheory.IntTerm.lead_lo_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:22:03.765042+00:00
-- url     : https://prove2.me/submissions/de5d147a-064a-4cce-bf3c-95c40d317222

import Mathlib
import Definitions.hex_49.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IndepOfGqNeZero
import Definitions.hex_5c.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMassConst
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap
import Theorems.hex_8d.hex_83.Thm_GlobalTheory_IntTerm_lead_mul_up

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
theorem _root_.solution (Z : Matrix (Fin m) (Fin m) E) (hu : IsLo u) (l : ℕ) (hl : l ≤ m) :
    SgAlg.lead (u * Z) l hl = SgAlg.lead Z l hl := by
  have t (W : Matrix (Fin m) (Fin m) E) : SgAlg.lead Wᵀ l hl = SgAlg.lead W l hl := by
    rw [SgAlg.lead, SgAlg.lead, ← Matrix.det_transpose]; rfl
  rw [← t, Matrix.transpose_mul, lead_mul_up (u := uᵀ) _ (fun i j => ⟨(hu j i).1, fun e => (hu j i).2 e.symm⟩), t]
end GlobalTheory.IntTerm
