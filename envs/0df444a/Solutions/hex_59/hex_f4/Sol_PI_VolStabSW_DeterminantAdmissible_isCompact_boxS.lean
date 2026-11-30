-- Prove2me | solution 1 for PI.VolStabSW.DeterminantAdmissible.isCompact_boxS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:23:34.536808+00:00
-- url     : https://prove2.me/submissions/93babf5a-754c-4a9d-9ec5-cd2c70864c93

import Mathlib
import Definitions.hex_85.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DetAdmA
import Definitions.hex_01.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DetAdmB
import Theorems.hex_6a.hex_c4.Thm_PI_VolStabSW_DeterminantAdmissible_boxS_eq
import Theorems.hex_69.hex_c5.Thm_PI_VolStabSW_DeterminantAdmissible_isCompact_finite_adele_box


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW PI.VolStabSW.DeterminantAdmissible
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory Topology Filter Set
  MeasurableSpace
open scoped TensorProduct ENNReal RestrictedProduct
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι]
namespace PI.VolStabSW.DeterminantAdmissible
theorem _root_.solution {D : ι → ∀ v : HeightOneSpectrum (𝓞 F), Set (Fv F v)} (hD : IsBoxD D) :
    IsCompact (boxS D) := by
  rw [boxS_eq]
  exact isCompact_univ_pi fun c => isCompact_finite_adele_box (fun v => (hD.1 c v).2)
    (by filter_upwards [hD.2] with v hv using hv c)
end PI.VolStabSW.DeterminantAdmissible
