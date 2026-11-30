-- Prove2me | solution 1 for PI.NRL.diffIdeal_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:26:52.304459+00:00
-- url     : https://prove2.me/submissions/39d3ef61-16f8-413e-a0bb-924f9745e8e0

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_94.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_DiffIdealNeBot
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.NRL
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.NRL
theorem _root_.solution (D : D7) :
    Ideal.map (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) (differentIdeal ℤ (𝓞 D.host.F)) ≠ ⊥ := by
  have h0 : differentIdeal ℤ (𝓞 D.host.F) ≠ ⊥ := by
    first
      | exact differentIdeal_ne_bot
      | exact differentIdeal_ne_bot (A := ℤ)
  first
    | exact Ideal.map_ne_bot_of_ne_bot h0
    | exact fun h => h0 ((Ideal.map_eq_bot_iff_of_injective
        (NoZeroSMulDivisors.algebraMap_injective (𝓞 D.host.F) (𝓞 D.host.E))).mp h)
    | exact fun h => h0 ((Ideal.map_eq_bot_iff_of_injective
        (FaithfulSMul.algebraMap_injective (𝓞 D.host.F) (𝓞 D.host.E))).mp h)
end PI.NRL
