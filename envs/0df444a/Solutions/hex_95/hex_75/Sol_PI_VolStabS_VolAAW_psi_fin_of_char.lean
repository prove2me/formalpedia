-- Prove2me | solution 1 for PI.VolStabS.VolAAW.psi_fin_of_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:31:38.075791+00:00
-- url     : https://prove2.me/submissions/76abe908-deac-4a30-bc21-38da267fd1c6

import Mathlib
import Definitions.hex_07.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensVolT
import Definitions.hex_37.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_UnifVSpec
import Definitions.hex_f2.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensSA
import Definitions.hex_15.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensSAChar
import Definitions.hex_7a.hex_d5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensVolS
import Theorems.hex_4c.hex_55.Thm_PI_VolStabS_VolAAW_algebraMap_AF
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
open PI.VolStabS.VolAAW
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes SdUniqW
variable {F : Type} [Field F] [NumberField F]
namespace PI.VolStabS.VolAAW
theorem _root_.solution (ψ : AddChar (AF F) ℂ) (hψ : IsCharAF F ψ) (a : F) (h : ψ (pairA F 0 (algebraMap F (Af F) a)) = 1) :
    chiInf ψ (algebraMap F (InfiniteAdeleRing F) a) = 1 := by
  have h1 := hψ.2.2.1 a
  rw [algebraMap_AF, AddChar.map_add_eq_mul, h, mul_one] at h1
  exact h1
end PI.VolStabS.VolAAW
