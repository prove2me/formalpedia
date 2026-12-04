-- Prove2me | solution 1 for Formalism.L2.Host.split_prime_jacobi_neg_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:48:53.312642+00:00
-- url     : https://prove2.me/submissions/ca9be2c8-0c05-4cb0-8cdf-82e3d6d6f128

import Definitions.hex_df.hex_b1.Def_Formalism_LocalToGlobal_UnitaryNorms_ArtGCut
import Definitions.hex_f8.hex_f1.Def_Formalism_LocalToGlobal_UnitaryNorms_JointCut
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Theorems.hex_ca.hex_80.Thm_Formalism_L2_Host_split_prime_jacobi_of_three_mod_four

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions
variable (D : D7)
namespace Formalism.L2.Host
theorem _root_.solution : jacobiSym (-(D.host.d : ℤ)) (AbsolutelyIrreducibleSpan.q0 D) = 1 := by
  have hh := D.host.hyp
  have h16 := hh.2.2.2.1
  exact split_prime_jacobi_of_three_mod_four D hh.2.1 (by omega) (by
    unfold LevelStarExponents.condE
    exact dvd_mul_left _ _)
end Formalism.L2.Host
