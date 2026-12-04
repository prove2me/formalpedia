-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_inner_jB_1fa14b87d7f7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:09:58.685979+00:00
-- url     : https://prove2.me/submissions/fa5a9417-fe2d-448a-9761-2b4a50e72be6

import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_de.hex_f4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowE
import Definitions.hex_cc.hex_29.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowF
import Theorems.hex_86.hex_25.Thm_P2M_Formalism_BasicNotions_Examples__NZ_repr_jB_8730e632e624


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable {K : Type} [Field K] [NumberField K] [StarRing K] (σ : K →+* ℂ)
  (hstar : ∀ z, σ (star z) = starRingEnd ℂ (σ z)) {n : ℕ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (b : OrthonormalBasis (Fin n) ℂ V)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (a x : Fin n → K) :
    inner ℂ (jB σ b a) (jB σ b x) = ∑ i, starRingEnd ℂ (σ (a i)) * σ (x i) := by
  rw [← b.repr.inner_map_map, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [repr_jB, repr_jB, RCLike.inner_apply, mul_comm]
end Formalism.BasicNotions.Examples₂.NZ
