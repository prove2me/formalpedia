-- Prove2me | solution 1 for GlobalTheory.GramPlacesCS.gram_det_re_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:30:26.028319+00:00
-- url     : https://prove2.me/submissions/b556f58d-a052-471e-9f8b-606070997408

import Mathlib
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_46.hex_cb.Def_Formalism_HarderNarasimhan_FinalCor
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_97.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ProdNormGramRLeProdGramDet
import Theorems.hex_79.hex_00.Thm_GlobalTheory_GramPlacesCS_gram_eq
import Theorems.hex_9a.hex_8b.Thm_GlobalTheory_GramPlacesCS_map_posDef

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
    (e : Fin j → Fin n → K) (v : InfinitePlace K) : 0 ≤ (gram X v e).det.re := by
  rw [gram_eq K0 G X hX]
  have h := ((map_posDef K0 G X hX v).posSemidef.conjTranspose_mul_mul_same
    (StepBAux.fmat v.embedding e)).det_nonneg
  exact (Complex.le_def.mp h).1
end GlobalTheory.GramPlacesCS
