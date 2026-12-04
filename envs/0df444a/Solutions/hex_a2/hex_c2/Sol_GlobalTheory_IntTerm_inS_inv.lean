-- Prove2me | solution 1 for GlobalTheory.IntTerm.inS_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:06:56.792499+00:00
-- url     : https://prove2.me/submissions/aec3e241-53b1-41d9-ac09-b42464717a8c

import Mathlib
import Definitions.hex_49.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IndepOfGqNeZero
import Definitions.hex_5c.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMassConst
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap
import Theorems.hex_1f.hex_fb.Thm_GlobalTheory_IntTerm_up_mul_inv
import Theorems.hex_ff.hex_7d.Thm_GlobalTheory_IntTerm_up_inv
import Theorems.hex_18.hex_6c.Thm_GlobalTheory_IntTerm_isUn_inv
import Theorems.hex_6d.hex_81.Thm_GlobalTheory_IntTerm_inS_iff
import Theorems.hex_dc.hex_cd.Thm_GlobalTheory_SgGlob_isUnit_det_of_isUn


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
variable {σ : E →+* E} {n r : ℕ} {J s : Matrix (Fin n) (Fin n) E} {P P' : Matrix (Fin n) (Fin (r + 1)) E}
  {u v : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
namespace GlobalTheory.IntTerm
theorem _root_.solution (hJ : IsUnit J.det) (hs : InS σ J P s) : InS σ J P s⁻¹ := by
  obtain ⟨h1, a, ha, e⟩ := inS_iff.1 hs
  refine inS_iff.2 ⟨isUn_inv hJ h1, a⁻¹, up_inv ha, ?_⟩
  have : P = s * (P * a⁻¹) := by rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, up_mul_inv ha, Matrix.mul_one]
  conv_lhs => rw [this, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_det_of_isUn hJ h1), Matrix.one_mul]
end GlobalTheory.IntTerm
