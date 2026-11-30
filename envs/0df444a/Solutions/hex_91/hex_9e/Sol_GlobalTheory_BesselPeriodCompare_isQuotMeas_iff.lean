-- Prove2me | solution 1 for GlobalTheory.BesselPeriodCompare.isQuotMeas_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:19:24.68904+00:00
-- url     : https://prove2.me/submissions/77ebe5e7-5675-440a-b7a4-2b5931290bf3

import Mathlib
import Definitions.hex_88.hex_13.Def_Formalism_PeriodIntegrals_BesselPeriodGGP
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_e0.hex_fc.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_FormalDegreeHaarQuotient
import Definitions.hex_d8.hex_60.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NodeGapNoncompact
import Definitions.hex_4e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SymmetricMeasureL2NormEqResolutionL2
import Theorems.hex_0d.hex_01.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_param_cloud
import Theorems.hex_ab.hex_ab.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_param_node
import Theorems.hex_06.hex_c1.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_sign_cloud
import Theorems.hex_a3.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_sign_node
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.param_cloud
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.param_node
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.sign_cloud
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.sign_node



set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.BesselPeriodCompare
open Formalism.QuantumDeterminants (Mt lmulM Hpk UH Nset UWset Sset inWb Tz)
open Formalism.FourierDecayAlt.B2 (IsClosedSubgroup mulM invM)
open Formalism.FourierDecayAlt.P.B2x1
open GlobalTheory.IndefiniteRowSideFullHecke.FormalDegreeHaarQuotient (Mat leviW IsClosedMatGroup)
variable {k r : ℕ}
namespace GlobalTheory.BesselPeriodCompare
theorem _root_.solution {G S : Set (Mat k r)} (hG : IsClosedSubgroup G) (hSG : S ⊆ G)
    {μG μS : Measure (Mt k r)} (h1 : μG {x | Matrix.of x ∉ G} = 0)
    (h2 : μS {x | Matrix.of x ∉ S} = 0) (h3 : μS ≠ 0) (ν : Measure (Mt k r)) :
    PI.BesselPeriodGGP.IsQuotMeas μG μS ν ↔ GlobalTheory.IndefiniteRowSideFullHecke.FormalDegreeHaarQuotient.IsQuotRep G μG μS ν := by
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  have hm : MeasurableSet {x : Mt k r | Matrix.of x ∉ G} :=
    (amb_closed hG).measurableSet.compl
  have e := h (Set.indicator {x : Mt k r | Matrix.of x ∉ G} 1) (measurable_one.indicator hm)
  rw [lintegral_indicator_one hm, h1] at e
  have hle : ∫⁻ x, Set.indicator {x : Mt k r | Matrix.of x ∉ G} (fun _ => μS Set.univ) x ∂ν ≤ 0 := by
    rw [e]
    refine lintegral_mono fun x => ?_
    by_cases hx : Matrix.of x ∈ G
    · rw [Set.indicator_of_notMem (by simpa using hx)]
      exact bot_le
    · rw [Set.indicator_of_mem (by simpa using hx), ← lintegral_one]
      refine le_of_eq (lintegral_congr_ae ?_)
      have hae : ∀ᵐ s ∂μS, Matrix.of s ∈ S := by rw [ae_iff]; exact h2
      filter_upwards [hae] with s hs
      rw [Set.indicator_of_mem]
      · rfl
      · intro hsx
        apply hx
        have h4 := hG.mul_mem _ (hG.inv_mem _ (hSG hs)) _ hsx
        have h5 : (Matrix.of s : Mat k r)⁻¹ * (Matrix.of s * Matrix.of x) = Matrix.of x :=
          Matrix.nonsing_inv_mul_cancel_left _ _ (hG.unit _ (hSG hs))
        exact h5 ▸ h4
  rw [lintegral_indicator_const hm, nonpos_iff_eq_zero, mul_eq_zero] at hle
  exact hle.resolve_left fun h' => h3 (Measure.measure_univ_eq_zero.mp h')
end GlobalTheory.BesselPeriodCompare
