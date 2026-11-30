-- Prove2me | solution 1 for GlobalTheory.GramPlacesCS.gram_mk_re
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:46:57.182222+00:00
-- url     : https://prove2.me/submissions/74b67fb5-3374-4939-ab6e-0fbd641fa3f6

import Mathlib
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_46.hex_cb.Def_Formalism_HarderNarasimhan_FinalCor
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_97.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ProdNormGramRLeProdGramDet
import Theorems.hex_6a.hex_eb.Thm_GlobalTheory_GramPlacesCS_det_conjugate
import Theorems.hex_79.hex_00.Thm_GlobalTheory_GramPlacesCS_gram_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues
open scoped Matrix ComplexOrder
noncomputable section
open GlobalTheory
open GlobalTheory.GramPlacesCS
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace GlobalTheory.GramPlacesCS
theorem _root_.solution (K0 : Subfield K) {n j : ℕ} (G : Matrix (Fin n) (Fin n) K)
    (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ) (hX : IsRatHerm K0 G X)
    (e : Fin j → Fin n → K) (φ : K →+* ℂ) :
    (gram X (InfinitePlace.mk φ) e).det.re =
      ((StepBAux.fmat φ e)ᴴ * G.map φ * StepBAux.fmat φ e).det.re := by
  rw [gram_eq K0 G X hX]
  rcases InfinitePlace.embedding_mk_eq φ with h | h
  · rw [h]
  · rw [h, det_conjugate, Complex.conj_re]
end GlobalTheory.GramPlacesCS
