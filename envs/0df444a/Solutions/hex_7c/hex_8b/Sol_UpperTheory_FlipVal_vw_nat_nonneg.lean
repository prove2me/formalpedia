-- Prove2me | solution 1 for UpperTheory.FlipVal.vw_nat_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:19:58.227922+00:00
-- url     : https://prove2.me/submissions/9c1ab8f3-f3f3-4e8c-a97c-ca5d55a358f7

import Mathlib
import Definitions.hex_c8.hex_cb.Def_Formalism_MirabolicMackeyTheory_StatementT
import Definitions.hex_d3.hex_84.Def_Formalism_LocalToGlobal_UnitaryNorms_CharProd
import Definitions.hex_3a.hex_5a.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsPowLocKMulInfEqOneOfLevelLeTwo
import Definitions.hex_71.hex_15.Def_Development_AutomorphicArithmetic_DivisorFrames_IsIntegralCmTypeUnitaryPartMulAbsNormPow
import Definitions.hex_ef.hex_f4.Def_Development_AutomorphicArithmetic_LocalEmbeddings_FlipVal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.DivisionValues (vw)
open UpperTheory UpperTheory.FlipVal
namespace UpperTheory.FlipVal
theorem _root_.solution {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) (q : ℕ) : 0 ≤ vw w (q : K) := by
  rw [← map_natCast (algebraMap (𝓞 K) K), vw, ← FractionalIdeal.coeIdeal_span_singleton]
  exact FractionalIdeal.count_coe_nonneg K w _
end UpperTheory.FlipVal
