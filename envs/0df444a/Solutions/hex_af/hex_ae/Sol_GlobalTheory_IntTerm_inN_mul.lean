-- Prove2me | solution 1 for GlobalTheory.IntTerm.inN_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:18:24.586483+00:00
-- url     : https://prove2.me/submissions/7bffb7bb-4ce1-4ba2-b9b5-d1ebb965c3da

import Mathlib
import Definitions.hex_49.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IndepOfGqNeZero
import Definitions.hex_5c.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMassConst
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_IntTerm_up_mul
import Theorems.hex_45.hex_3e.Thm_GlobalTheory_IntTerm_inN_iff
import Theorems.hex_f1.hex_3e.Thm_GlobalTheory_IntTerm_inN_perp
import Theorems.hex_95.hex_c2.Thm_GlobalTheory_SgGlob_isUn_mul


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
theorem _root_.solution {t : Matrix (Fin n) (Fin n) E} (hs : InN σ J P s) (ht : InN σ J P t) : InN σ J P (s * t) := by
  have k := inN_perp ht
  obtain ⟨h1, ⟨a, ha, e⟩, h3⟩ := inN_iff.1 hs
  obtain ⟨h2, ⟨b, hb, f⟩, h4⟩ := inN_iff.1 ht
  refine inN_iff.2 ⟨isUn_mul h1 h2, ⟨a * b, up_mul ha hb, by
    rw [Matrix.mul_assoc, f, ← Matrix.mul_assoc, e, Matrix.mul_assoc]⟩, fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := h3 _ ((k x).2 hx)
  obtain ⟨d, hd⟩ := h4 _ hx
  exact ⟨c + d, by rw [Matrix.mulVec_add, ← hc, ← hd, Matrix.mulVec_mulVec]; abel⟩
end GlobalTheory.IntTerm
