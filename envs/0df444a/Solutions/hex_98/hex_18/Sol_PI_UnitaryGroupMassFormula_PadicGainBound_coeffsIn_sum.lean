-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.PadicGainBound.coeffsIn_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:32:47.85243+00:00
-- url     : https://prove2.me/submissions/d43bdc57-0d46-450a-8c48-6ad323d0e808

import Definitions.hex_83.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_Struct
import Definitions.hex_0c.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_SubstitutionBound
import Theorems.hex_a9.hex_ab.Thm_PI_UnitaryGroupMassFormula_PadicGainBound_coeffsIn_zero
import Theorems.hex_4b.hex_92.Thm_PI_UnitaryGroupMassFormula_PadicGainBound_coeffsIn_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.KernelEntryData Finset
open Formalism.MainNotions.G hiding al g0 gam lg rho
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.PadicGainBound
variable {σ τ Kc : Type} [Field Kc] (Oc : Subring Kc)
namespace PI.UnitaryGroupMassFormula.PadicGainBound
theorem _root_.solution {ι : Type} (s : Finset ι) (f : ι → MvPolynomial τ Kc) (h : ∀ i ∈ s, IntP Oc (f i)) :
    IntP Oc (∑ i ∈ s, f i) :=
  Finset.sum_induction f (IntP Oc) (fun _ _ => coeffsIn_add Oc) (coeffsIn_zero Oc) h
end PI.UnitaryGroupMassFormula.PadicGainBound
