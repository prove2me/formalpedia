-- Prove2me | solution 2 for Formalism.MainNotions.Proposition5Numerics.mem_support_sum_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T04:47:51.343306+00:00
-- url     : https://prove2.me/submissions/a6b5ca94-07f2-4fb4-9e2f-7b99c7d2c158

import Definitions.hex_96.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValLamOfSubset
import Definitions.hex_48.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution {A σ α : Type*} [CommRing A] (s : Finset α) (g : α → σ →₀ ℕ) (c : α → A) (m : σ →₀ ℕ)
    (hm : m ∈ (∑ x ∈ s, MvPolynomial.monomial (g x) (c x)).support) : ∃ x ∈ s, g x = m := by
  classical
  obtain ⟨x, hx, hmx⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  exact ⟨x, hx, (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmx)).symm⟩
end Formalism.MainNotions.Proposition5Numerics
