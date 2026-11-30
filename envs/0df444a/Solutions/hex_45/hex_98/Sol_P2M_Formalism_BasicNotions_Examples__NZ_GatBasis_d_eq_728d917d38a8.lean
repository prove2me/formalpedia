-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_GatBasis_d_eq_728d917d38a8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:58:11.222631+00:00
-- url     : https://prove2.me/submissions/8535fc5a-47e2-4064-9fce-2679856df9c6

import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_e6.hex_22.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open NumberField Formalism.MainNotions.G
open Formalism.BasicNotions.Examples₂.NZ.GatBasis
variable {D : D7} (B : GatBasis D)
include B
namespace Formalism.BasicNotions.Examples₂.NZ.GatBasis
theorem _root_.solution (u w hg) (hinj : Function.Injective (algebraMap (D.gat u w hg).O (D.gat u w hg).Kf)) :
    (D.gat u w hg).d = Fintype.card ((D.fm u).lat 0).ι := by
  unfold GAtP.d
  rw [← B.bas_span u w hg]
  refine finrank_span_eq_card ?_
  have : FaithfulSMul (D.gat u w hg).O (D.gat u w hg).Kf := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  exact (B.bas_li u w hg).restrict_scalars' (D.gat u w hg).O
end Formalism.BasicNotions.Examples₂.NZ.GatBasis
