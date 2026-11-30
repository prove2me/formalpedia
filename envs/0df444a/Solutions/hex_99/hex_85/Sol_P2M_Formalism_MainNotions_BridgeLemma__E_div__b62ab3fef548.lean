-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__E_div__b62ab3fef548
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:10:05.745345+00:00
-- url     : https://prove2.me/submissions/5e914f54-a2e3-43b2-814a-869c551eb3a5

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {p : HeightOneSpectrum (𝓞 F)} (A : LocAt F E sig p)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (t : E) (a : F) :
    A.ιE (t / algebraMap F E a) = algebraMap A.Fp A.Ep ((A.ιF a)⁻¹) * A.ιE t := by
  have h : t / algebraMap F E a = algebraMap F E a⁻¹ * t := by rw [map_inv₀, div_eq_inv_mul]
  rw [h, map_mul, A.compat, map_inv₀]
end Formalism.MainNotions.BridgeLemma
