-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_norm_jE_070047b376f7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:30:56.12557+00:00
-- url     : https://prove2.me/submissions/b44e4460-5694-49bc-bef0-03028b9ee918

import Definitions.hex_5c.hex_c4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColC
import Definitions.hex_64.hex_bb.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColH
import Theorems.hex_b2.hex_40.Thm_P2M_Formalism_BasicNotions_Examples__NZ_normAt_std_8d7a62ac9052
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.ND
variable (ι : Type) [Fintype ι] [DecidableEq ι]
variable {ι} {LL : Type} [Field LL] [NumberField LL] [StarRing LL] (σ : LL →+* ℂ)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (x : ι → LL) :
    Formalism.HermitianLatticesTheory.normAt (stdHLat LL ι).b (stdHLat LL ι).X (InfinitePlace.mk σ) x = ‖jE σ x‖ := by
  rw [normAt_std, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [InfinitePlace.norm_embedding_eq, InfinitePlace.apply]
  rfl
end Formalism.BasicNotions.Examples₂.NZ
