-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.LocJacTyp.locJacTyp_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:09:51.641627+00:00
-- url     : https://prove2.me/submissions/9a1314bb-f99a-4173-9ddc-edf58f130ea5

import Mathlib
import Definitions.hex_4a.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_Development
import Definitions.hex_9b.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_SdNormHolds
import Definitions.hex_11.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_ExpProductSquareInv
import Definitions.hex_ac.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_CentreVolume
import Definitions.hex_e4.hex_56.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_DeepCongruenceVolume
import Definitions.hex_55.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_ParabolicVolume
import Definitions.hex_f5.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_LocJacTypClosed
import Theorems.hex_d3.hex_73.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_sdNorm_holds
import Theorems.hex_00.hex_41.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_centre_volume
import Theorems.hex_04.hex_71.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_locJacTyp_of
import Theorems.hex_15.hex_06.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_parabolic_volume
import Theorems.hex_02.hex_c0.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_quadraticDifferenceArith
import Theorems.hex_70.hex_10.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_unipotent_volume


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.LocJacTyp
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory NumberField IsDedekindDomain
namespace PI.UnitaryGroupMassFormula.LocJacTyp
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (ψ : AddChar (AF F) ℂ) (v : HeightOneSpectrum (𝓞 F)) :
    PI.LocJacTyp.LocJacTyp σ ψ v :=
  locJacTyp_of σ ψ v (Sd.sdNorm_holds (E := E) (ψ := ψ) (v := v)) (centre_volume σ v) (unipotent_volume σ v)
    (parabolic_volume σ v) (quadraticDifferenceArith v)
end PI.UnitaryGroupMassFormula.LocJacTyp
