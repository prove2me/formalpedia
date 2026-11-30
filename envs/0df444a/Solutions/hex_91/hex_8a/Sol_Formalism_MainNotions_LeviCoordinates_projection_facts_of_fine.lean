-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.projection_facts_of_fine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:08:11.720936+00:00
-- url     : https://prove2.me/submissions/24140c5b-aff4-40b4-8a9c-36f7779c46c3

import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_f0.hex_b0.Def_Formalism_FlagUnipotentLattices_CuspThresholdBound
import Definitions.hex_39.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReproUnipotent
import Theorems.hex_01.hex_eb.Thm_Formalism_MainNotions_LeviCoordinates_cuspidal_range_of_fine_facts
import Theorems.hex_ca.hex_77.Thm_Formalism_MainNotions_BridgeLemma_lowest_K_type_projector_exists
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
attribute [instance] cu_NObj.sN cu_NObj.sNf
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (D : Formalism.BasicNotions.D7) (n₀ : ℕ) (A C : ℝ) (hn₀ : 1 ≤ n₀) (hC : 46 ≤ C) (ha2 : adm2 D)
    (ha8 : adm8 D) (hdec : DiscreteSeriesDecayBound D)
    (hPC : ∀ X : CData, X.HypB n₀ A → X.GapAboveThreeHalvesPower → X.GapAboveSquareRootThreshold C → X.ProjStep ∧ X.CountedStep)
    (hcu : cu_StepsCusp n₀ A C) : StepsB n₀ A C := by
  intro X hX h1 h2
  obtain ⟨s1, s2⟩ := hPC X hX h1 h2
  refine ⟨s1, s2, cuspidal_range_of_fine_facts X D hdec hn₀ hC hX h1 h2 (lowest_K_type_projector_exists D ha2 X hX) ?_ (hcu X hX h1 h2)⟩
  intro T hT hP
  obtain ⟨κ, -⟩ := s2 T hT hP
  have hfd : FiniteDimensional ℂ (X.I.eHom X.σs X.μf X.fund X.R X.Re) :=
    ha8 X.I n₀ A X.b X.lam X.g X.g₀ X.e X.H X.σ X.w X.Hs X.σs X.tens X.μf X.fund X.R X.Re hX.1 hX.2.1
  exact Module.Finite.equiv κ
end Formalism.MainNotions.LeviCoordinates
