-- Prove2me | solution 1 for WlocSk.nu_conc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:17:59.963441+00:00
-- url     : https://prove2.me/submissions/276060fc-45b5-4b11-a9fe-61cbc28fc599

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_72.hex_cc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_Unfold
import Theorems.hex_75.hex_34.Thm_WlocSk_Grp_of_mul_mem
import Theorems.hex_b9.hex_92.Thm_WlocSk_Grp_measurableSet_Gr
import Theorems.hex_c9.hex_3b.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_compl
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
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.SplitPrimeNormLemmas
open scoped ENNReal
open WlocSk
variable {k r : ℕ}
namespace WlocSk
theorem _root_.solution {μG μS ν : Measure (Formalism.QuantumDeterminants.Mt k r)} {T : Set (Mat k r)} (hQ : IsQuotMeas μG μS ν)
    (hG : μG {x | Matrix.of x ∉ Gr k r} = 0) (hS0 : μS ≠ 0) (hSc : μS {x | Matrix.of x ∉ T} = 0)
    (hTG : T ⊆ Gr k r) : ν {x | Matrix.of x ∉ Gr k r} = 0 := by
  set E : Set (Formalism.QuantumDeterminants.Mt k r) := {x | Matrix.of x ∉ Gr k r} with hEdef
  have hE : MeasurableSet E := Grp.measurableSet_Gr.compl
  have hw := hQ (E.indicator 1) (measurable_one.indicator hE)
  rw [lintegral_indicator_one hE, hG] at hw
  have hlow : ∀ x, E.indicator (fun _ => μS Set.univ) x ≤
      ∫⁻ s, E.indicator 1 (fun i j => (Matrix.of s * Matrix.of x) i j) ∂μS := by
    intro x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      have hae : ∀ᵐ s ∂μS, Matrix.of s ∈ T := ae_iff.mpr hSc
      have h1 : ∀ᵐ s ∂μS, E.indicator 1 (fun i j => (Matrix.of s * Matrix.of x) i j) = (1 : ℝ≥0∞) := by
        filter_upwards [hae] with s hs
        apply Set.indicator_of_mem
        intro hsx
        exact hx (Grp.of_mul_mem (hTG hs) hsx)
      rw [lintegral_congr_ae h1, lintegral_one]
    · rw [Set.indicator_of_notMem hx]; exact zero_le
  have h2 := lintegral_mono (μ := ν) hlow
  rw [lintegral_indicator_const hE, ← hw] at h2
  have hpos : μS Set.univ ≠ 0 := by
    intro h0; exact hS0 (Measure.measure_univ_eq_zero.mp h0)
  exact (mul_eq_zero.mp (le_zero_iff.mp h2)).resolve_left hpos
end WlocSk
