-- Prove2me | solution 1 for PI.VolStabS.ratTup_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:32:38.742126+00:00
-- url     : https://prove2.me/submissions/7eb8ff86-4f5b-4437-ac3a-80a6df9fb6c6

import Mathlib
import Definitions.hex_7a.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_VolStabFromSWS
import Definitions.hex_f2.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InvInvSt
import Definitions.hex_3b.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_MeasOrbSt
import Definitions.hex_7e.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_UnfoldAbsAlt
import Definitions.hex_98.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_Unimod
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_39.hex_cb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_Unfold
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
open PI PI.VolStabS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW Set
open scoped TensorProduct ENNReal Pointwise
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
namespace PI.VolStabS
theorem _root_.solution {a : ℕ} : Function.Injective (ratTup (F := F) (E := E) (M := M) (n := a) (AF F)) := by
  intro X X' h
  funext i j
  exact Algebra.TensorProduct.includeRight_injective (algebraMap F (AF F)).injective
    (congrFun (congrFun h i) j)
end PI.VolStabS
