-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.supp_aeval_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:18:19.624952+00:00
-- url     : https://prove2.me/submissions/94a18856-98be-4a5d-9bfb-7475f98e2e40

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
import Theorems.hex_9c.hex_3f.Thm_Formalism_MainNotions_SelectionLemmas_Pf_aeval_pow_monomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {σ τ R : Type*} [CommRing R]
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (g : σ → τ) (e : σ → ℕ) (x : MvPolynomial σ R) {m' : τ →₀ ℕ}
    (hm' : m' ∈ (aeval (fun v => (X (g v) : MvPolynomial τ R) ^ e v) x).support) :
    ∃ m ∈ x.support, m' = imgMon g e m := by
  classical
  by_contra hne
  push_neg at hne
  apply MvPolynomial.mem_support_iff.mp hm'
  rw [x.as_sum, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [aeval_pow_monomial, MvPolynomial.coeff_monomial, if_neg (fun h => hne m hm h.symm)]
end Formalism.MainNotions.SelectionLemmas.Pf
