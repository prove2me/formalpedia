-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.int_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:12:16.173638+00:00
-- url     : https://prove2.me/submissions/6545cd45-cc4d-48ce-bcc0-751c01c0d5cd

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
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (I : FractionalIdeal (𝓞 E)⁰ E) (b : 𝓞 F) (t : E) (ht : t ∈ I) :
    algebraMap F E (b : F) * t ∈ I := by
  have hb : IsIntegral ℤ (algebraMap F E (b : F)) := by
    first
    | exact IsIntegral.map (algebraMap F E).toIntAlgHom b.isIntegral_coe
    | exact (b.isIntegral_coe).algebraMap
    | exact IsIntegral.map (IsScalarTower.toAlgHom ℤ F E) b.isIntegral_coe
  let z : 𝓞 E := ⟨algebraMap F E (b : F), hb⟩
  have hz : algebraMap F E (b : F) * t = z • t := by
    rw [Algebra.smul_def]
    rfl
  rw [hz]
  first
  | exact (I : Submodule (𝓞 E) E).smul_mem z ht
  | exact Submodule.smul_mem _ z ht
end Formalism.MainNotions.BridgeLemma
