-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.slice_supported
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:14:26.4207+00:00
-- url     : https://prove2.me/submissions/a48c7181-43af-4a61-832f-cffcb8ba6e96

import Definitions.hex_48.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial
import Definitions.hex_e3.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwistSliceCoeff
import Theorems.hex_3d.hex_a7.Thm_Formalism_MainNotions_Proposition5Numerics_onT_support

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
variable {R : Type*} [CommRing R] {ι : Type*} {n : ℕ} (T : Set ι) (F : MvPolynomial (ι × Fin n) R)
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (M : ι × Fin n →₀ ℕ) : sliceT T F M ∈ supported R {v : ι × Fin n | v.1 ∈ T} := by
  refine Subalgebra.sum_mem _ fun mo hmo => ?_
  rw [mem_supported, vars_monomial (mem_support_iff.1 (Finset.mem_filter.1 hmo).1)]
  intro v hv
  exact onT_support T mo v hv
end Formalism.MainNotions.Proposition5Numerics
