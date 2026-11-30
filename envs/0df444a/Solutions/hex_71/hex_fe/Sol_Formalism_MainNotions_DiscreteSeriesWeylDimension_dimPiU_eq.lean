-- Prove2me | solution 1 for Formalism.MainNotions.DiscreteSeriesWeylDimension.dimPiU_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:49:38.121005+00:00
-- url     : https://prove2.me/submissions/56b22454-9c53-412e-9f7d-e6f69725da69

import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_51.hex_b9.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLx
import Mathlib
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_c0.hex_e3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesWeylDimension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Finset
open scoped Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DiscreteSeriesWeylDimension
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.DiscreteSeriesWeylDimension
theorem _root_.solution (hW : LocalBesselAndTopKernel.AdmittedWeylDimension) {k : ℕ} {u : Fin k → ℝ} (hu : StrictAnti u) (hE : HasTypeU k u) :
    (dimPiU k u : ℝ) = vand u / ∏ i ∈ Finset.range k, (i.factorial : ℝ) := by
  obtain ⟨H, i1, i2, π, hπ⟩ := hE
  have hmem : dimPiU k u ∈ {d | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (π : Matrix (Fin k) (Fin k) ℂ → (H →L[ℂ] H)), IsHCTypeU k u π ∧ Module.finrank ℂ H = d} :=
    Nat.sInf_mem ⟨_, H, i1, i2, π, hπ, rfl⟩
  obtain ⟨H', j1, j2, π', hπ', hd⟩ := hmem
  rw [← hd]
  exact @hW k u H' j1 j2 π' hu hπ'
end Formalism.MainNotions.DiscreteSeriesWeylDimension
