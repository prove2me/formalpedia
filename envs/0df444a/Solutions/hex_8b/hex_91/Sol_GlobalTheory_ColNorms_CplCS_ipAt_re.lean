-- Prove2me | solution 1 for GlobalTheory.ColNorms.CplCS.ipAt_re
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:47:16.353763+00:00
-- url     : https://prove2.me/submissions/1c7fc430-bba0-4c4e-a2c4-702a6921e5cc

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_a5.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoupledClassSumCauchySchwarz

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColNorms GlobalTheory.ColNorms.CplCS
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder Matrix
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace GlobalTheory.ColNorms.CplCS
theorem _root_.solution (S : GSD K) (h : S.Ok) (v : InfinitePlace K) (φ : S.D → S.V) :
    (S.ipAt h v φ φ).re = letI := h.fintypeCl
      ∑ c : S.Cl, (((S.toCSD h).wt c : ℕ) : ℝ)⁻¹ * (S.pairAt v (φ (S.outSec.rep c)) (φ (S.outSec.rep c))).re := by
  unfold GSD.ipAt
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Complex.re_ofReal_mul]
  push_cast
  rfl
end GlobalTheory.ColNorms.CplCS
