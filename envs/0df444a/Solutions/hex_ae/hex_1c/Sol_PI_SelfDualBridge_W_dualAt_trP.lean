-- Prove2me | solution 1 for PI.SelfDualBridge.W.dualAt_trP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:31:59.062896+00:00
-- url     : https://prove2.me/submissions/a93577e1-af68-4e65-90e2-275cb9c76b10

import Mathlib
import Definitions.hex_b2.hex_03.Def_Formalism_PeriodIntegrals_SelfDualBridge
import Definitions.hex_17.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_Development
import Definitions.hex_1e.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_SdExAbs
import Definitions.hex_2e.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_AdditiveCharacterNontrivial
import Definitions.hex_bb.hex_4c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_SdDual
import Definitions.hex_d5.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TensTop
import Definitions.hex_1f.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_T2SpaceTensorProductFiniteExtension
import Definitions.hex_5e.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SelfDualContinuity_ContinuousReTupSymm
import Theorems.hex_3d.hex_4f.Thm_PI_SelfDualBridge_W_dualAt_of_equiv
import Theorems.hex_fb.hex_8d.Thm_PI_SelfDualBridge_W_continuous_reTup
import Theorems.hex_0a.hex_f6.Thm_PI_SelfDualBridge_W_continuous_reTup_symm
import Theorems.hex_3c.hex_21.Thm_PI_SelfDualBridge_W_localTracePairing_eq_realBilinearForm
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_fe.hex_5b.Thm_PI_VolStabSW_SdDualW_dualAt_alt
import Theorems.hex_e9.hex_bc.Thm_PI_VolStabSW_SdDualW_nondeg_BR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open PI PI.SelfDualBridge PI.SelfDualBridge.W
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory NumberField IsDedekindDomain
open PI.OmFibreUniq PI.OmFibreUniq.W PI.OmFibreUniq.W.Sd PI.OmFibreUniq.W.SdAbs
open PI.VolStabSW PI.VolStabSW.SdUniqW PI.VolStabSW.SdDualW PI.AdicCompletionValuation
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
namespace PI.SelfDualBridge.W
theorem _root_.solution (ι : Type) [Fintype ι] : DualAt v (trP (E := E) v ι) :=
  dualAt_of_equiv v (reTup v ι) (continuous_reTup v ι) (continuous_reTup_symm v ι) _ _
    (localTracePairing_eq_realBilinearForm v ι)
    (dualAt_alt v (Module.finBasis F E) (AlgHom.id F E) (1 : Matrix (Fin 1) (Fin 1) E)
      (nondeg_BR v (AlgHom.id F E) (fun _ => rfl) (1 : Matrix (Fin 1) (Fin 1) E) (by simp)))
end PI.SelfDualBridge.W
