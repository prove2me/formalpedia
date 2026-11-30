-- Prove2me | solution 1 for GlobalTheory.HWL.Disc.exists_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:51:13.153553+00:00
-- url     : https://prove2.me/submissions/d2c781be-c822-4a3e-a649-7d4dcc27571f

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt
import Theorems.hex_5d.hex_70.Thm_GlobalTheory_HWL_Disc_summable_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Disc
open PowerSeries Filter Finset
open scoped PowerSeries.WithPiTopology
variable {K : Type} [NormedField K]
variable [IsUltrametricDist K]
variable [CompleteSpace K]
namespace GlobalTheory.HWL.Disc
theorem _root_.solution {y a : K⟦X⟧} (hy : ‖constantCoeff y‖ < 1) (ha : SC a) : ∃ e, Ev y a e :=
  ⟨PowerSeries.mk fun k => ∑' m : ℕ, coeff m a * coeff k (y ^ m), fun k => by
    rw [coeff_mk]; exact (summable_norm hy ha k).of_norm.hasSum⟩
end GlobalTheory.HWL.Disc
