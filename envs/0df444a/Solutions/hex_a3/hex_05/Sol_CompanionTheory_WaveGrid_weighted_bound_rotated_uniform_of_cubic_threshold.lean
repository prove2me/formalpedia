-- Prove2me | solution 1 for CompanionTheory.WaveGrid.weighted_bound_rotated_uniform_of_cubic_threshold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:17:57.721481+00:00
-- url     : https://prove2.me/submissions/40284ef3-76d1-4d87-a67b-8b1f66347fda

import Definitions.hex_d6.hex_07.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_WeightedUniformRotatedOfExpansion
import Definitions.hex_fd.hex_fe.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_EndpointDifferentTypesThreshold
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_c6.hex_c1.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_ZuckDualTThrS
import Definitions.hex_a4.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DiscreteSeriesUniqueLargeGap
import Definitions.hex_a0.hex_29.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_WeightedBoundRotatedUniformOfCubicThreshold
import Theorems.hex_fc.hex_cd.Thm_CompanionTheory_WaveGrid_wave_bessel_period_threshold
import Theorems.hex_ae.hex_cf.Thm_CompanionTheory_CapEig_capelli_coefficient_continuity
import Theorems.hex_06.hex_3b.Thm_CompanionTheory_D_gk_admitted_k_finite_smooth
import Theorems.hex_c1.hex_7e.Thm_CompanionTheory_WaveGrid_Tied_coefCC1_of
import Theorems.hex_65.hex_12.Thm_CompanionTheory_WaveGrid_WGlue_weighted_uniform_rotated_of_expansion_alt_alt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid
open Formalism.FourierDecayAlt Formalism.BasicNotions CompanionTheory.LimBd.Main
namespace CompanionTheory.WaveGrid
theorem _root_.solution {t : ∀ n : ℕ, (Fin n → Bool) → ℝ} {Ct Cgf : ℝ} (hCt : 0 ≤ Ct)
    (ht : ∀ n ε, 1 ≤ n → t n ε ≤ Ct * (n : ℝ) ^ 3) (hZ : ZuckT t) (hZd : ZuckDualT t) (H : WEnd.In91)
    (hOB : ∀ D : D7, Formalism.MainNotions.FrameBoundFromBesselTorus.OneBesselTor D Cgf) : Formalism.MainNotions.RotatedPoints.WeightedBoundRotatedUniform :=
  WGlue.weighted_uniform_rotated_of_expansion_alt_alt (wave_bessel_period_threshold hCt ht hZ hZd H)
    (Tied.coefCC1_of hCt ht hZ CompanionTheory.D.gk.admitted.k_finite_smooth CompanionTheory.CapEig.capelli_coefficient_continuity) hOB
end CompanionTheory.WaveGrid
