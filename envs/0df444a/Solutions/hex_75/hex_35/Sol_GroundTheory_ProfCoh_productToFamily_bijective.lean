-- Prove2me | solution 1 for GroundTheory.ProfCoh.productToFamily_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:07:50.432063+00:00
-- url     : https://prove2.me/submissions/157887eb-b2cf-4fd7-af79-ce11223545c9

import Mathlib
import Definitions.hex_cc.hex_8b.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Decomposition
import Definitions.hex_f4.hex_24.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Infinite
import Definitions.hex_af.hex_40.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Integral
import Definitions.hex_32.hex_f8.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_ExistsSIdelesCohomologyEqZero
import Definitions.hex_3d.hex_96.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_SDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits IsDedekindDomain NumberField GroundTheory.Global GroundTheory.Global.IdeleGroup
  GroundTheory.Global.SemiLocal GroundTheory.Global.AdeleBaseChange
universe u
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (S : Finset (HeightOneSpectrum (𝓞 K)))
namespace GroundTheory.ProfCoh
theorem _root_.solution : Function.Bijective (productToFamily (L := L) S) := by
  constructor
  · intro p q h
    refine Prod.ext (funext fun v => funext fun w => ?_)
      (Prod.ext (funext fun v => funext fun w => ?_) (funext fun v => funext fun w => ?_))
    · exact congrArg Additive.toMul (congrFun (congrFun h (.inl v)) w)
    · exact congrArg Additive.toMul (congrFun (congrFun h (.inr (.inl v))) w)
    · exact congrArg Additive.toMul (congrFun (congrFun h (.inr (.inr v))) w)
  · intro F
    refine ⟨(fun v w => (F (.inl v) w).toMul, fun v w => (F (.inr (.inl v)) w).toMul,
      fun v w => (F (.inr (.inr v)) w).toMul), funext fun i => ?_⟩
    rcases i with v | v | v <;> rfl
end GroundTheory.ProfCoh
