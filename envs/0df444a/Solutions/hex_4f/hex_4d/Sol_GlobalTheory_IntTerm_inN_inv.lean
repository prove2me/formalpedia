-- Prove2me | solution 1 for GlobalTheory.IntTerm.inN_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:19:12.925177+00:00
-- url     : https://prove2.me/submissions/33813933-1b5d-428a-ab2c-bed6b4280857

import Mathlib
import Definitions.hex_49.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IndepOfGqNeZero
import Definitions.hex_5c.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMassConst
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap
import Theorems.hex_1f.hex_fb.Thm_GlobalTheory_IntTerm_up_mul_inv
import Theorems.hex_ff.hex_7d.Thm_GlobalTheory_IntTerm_up_inv
import Theorems.hex_18.hex_6c.Thm_GlobalTheory_IntTerm_isUn_inv
import Theorems.hex_45.hex_3e.Thm_GlobalTheory_IntTerm_inN_iff
import Theorems.hex_f1.hex_3e.Thm_GlobalTheory_IntTerm_inN_perp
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
theorem _root_.solution (hJ : IsUnit J.det) (hs : InN σ J P s) : InN σ J P s⁻¹ := by
  have k := inN_perp hs
  obtain ⟨h1, ⟨a, ha, e⟩, h3⟩ := inN_iff.1 hs
  have hu := isUnit_det_of_isUn hJ h1
  refine inN_iff.2 ⟨isUn_inv hJ h1, ⟨a⁻¹, up_inv ha, ?_⟩, fun x hx => ?_⟩
  · have : eOf P = s * (eOf P * a⁻¹) := by
      rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, up_mul_inv ha, Matrix.mul_one]
    conv_lhs => rw [this, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  · have e1 : s *ᵥ (s⁻¹ *ᵥ x) = x := by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    obtain ⟨c, hc⟩ := h3 _ ((k (s⁻¹ *ᵥ x)).1 (by rwa [e1]))
    exact ⟨-c, by rw [Matrix.mulVec_neg, ← hc, e1]; abel⟩
end GlobalTheory.IntTerm
