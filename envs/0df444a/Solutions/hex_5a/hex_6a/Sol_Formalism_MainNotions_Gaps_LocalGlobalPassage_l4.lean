-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LocalGlobalPassage.l4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:01:15.26736+00:00
-- url     : https://prove2.me/submissions/11273970-e121-43a1-a85e-4d2f84537d90

import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_2d.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndexDeterminant_NegLogValuation
import Definitions.hex_4d.hex_56.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ThreeForms
import Definitions.hex_27.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBasisOfPid
import Definitions.hex_0e.hex_13.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightParameterMemUnitInterval
import Theorems.hex_3a.hex_eb.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_lw_eq
import Theorems.hex_f9.hex_df.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_sum_ef_le
import Theorems.hex_b5.hex_69.Thm_P2M_Formalism_MainNotions_Gaps_LocalGlobalPassage_lw_nonneg__56a71dd73455
import Theorems.hex_b3.hex_19.Thm_P2M_Formalism_DivisionValues_lw_nonneg__acf346c58d0a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LocalGlobalPassage
variable {K0 K : Type} [Field K0] [NumberField K0] [Field K] [NumberField K] [Algebra K0 K]
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
theorem _root_.solution : SumOverPlacesLeBaseSum K0 K := by
  classical
  intro r hr hs S'
  set u : HeightOneSpectrum (𝓞 K) → HeightOneSpectrum (𝓞 K0) := fun v => v.under (𝓞 K0) with hu
  have h1 : ∑ v ∈ S', Formalism.BasicNotions.lw K v * ((v.asIdeal.ramificationIdx (𝓞 K0) : ℝ) * r (u v)) =
      ∑ la ∈ S'.image u, ∑ v ∈ S' with u v = la,
        Formalism.BasicNotions.lw K v * ((v.asIdeal.ramificationIdx (𝓞 K0) : ℝ) * r (u v)) :=
    (Finset.sum_fiberwise_of_maps_to (fun v hv => Finset.mem_image_of_mem u hv) _).symm
  rw [h1]
  refine le_trans (Finset.sum_le_sum fun la _ => ?_)
    (hs.sum_le_tsum (S'.image u) fun la _ => mul_nonneg (hr la) (lw_nonneg' la))
  have h2 : ∀ v ∈ S'.filter (fun v => u v = la),
      Formalism.BasicNotions.lw K v * ((v.asIdeal.ramificationIdx (𝓞 K0) : ℝ) * r (u v)) =
        (r la * Real.log (Ideal.absNorm la.asIdeal : ℝ) / (finrank ℚ K : ℝ)) *
          ((v.asIdeal.ramificationIdx (𝓞 K0) * v.asIdeal.inertiaDeg (𝓞 K0) : ℕ) : ℝ) := by
    intro v hv
    have hv' : u v = la := (Finset.mem_filter.1 hv).2
    rw [lw_eq (K0 := K0) v, hv']
    have hv'' : v.under (𝓞 K0) = la := hv'
    rw [hv'']
    push_cast
    ring
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, ← Nat.cast_sum]
  have h3 := sum_ef_le la (S'.filter (fun v => u v = la)) (fun v hv => (Finset.mem_filter.1 hv).2)
  have h4 : (0 : ℝ) ≤ r la * Real.log (Ideal.absNorm la.asIdeal : ℝ) / (finrank ℚ K : ℝ) :=
    div_nonneg (mul_nonneg (hr la) (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 h3) h4) (le_of_eq ?_)
  unfold Formalism.BasicNotions.lw
  rw [← Module.finrank_mul_finrank ℚ K0 K]
  have h5 : (finrank ℚ K0 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Module.finrank_pos).ne'
  have h6 : (finrank K0 K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Module.finrank_pos).ne'
  push_cast
  field_simp
end Formalism.MainNotions.Gaps.LocalGlobalPassage
