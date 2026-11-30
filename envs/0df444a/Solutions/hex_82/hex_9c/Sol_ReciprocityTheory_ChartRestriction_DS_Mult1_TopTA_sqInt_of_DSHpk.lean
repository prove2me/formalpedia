-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.TopTA.sqInt_of_DSHpk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:09:18.65135+00:00
-- url     : https://prove2.me/submissions/a6c8f38c-96cc-4334-9705-ae4bd9aa664e

import Definitions.hex_03.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_L2BoundedOnSmooth
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_77.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothA
import Definitions.hex_89.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_SchurB
import Definitions.hex_a9.hex_cf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ContinuousBlkWConj
import Definitions.hex_76.hex_d7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_UnitaryHaarColumns
import Definitions.hex_ff.hex_34.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_FrameBlockWMem
import Theorems.hex_33.hex_ef.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopTA_haarSK_of
import Theorems.hex_66.hex_62.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_schurB
import Theorems.hex_1f.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_aesm_of_contOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.TopTA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.TopTA
theorem _root_.solution {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ} {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {σ : Mat k r → (H →L[ℂ] H)}
    (h : Formalism.MainNotions.S.IsDSHpk k r ε lam σ) {μ : Measure (Mt k r)} (hμ : IsHaarOn (GV k r) μ) :
    Formalism.MainNotions.S.IsURepOn (GV k r) σ ∧ ∀ v w : H, MemLp (fun g : Mt k r => ⟪w, σ (Matrix.of g) v⟫_ℂ) 2 μ := by
  obtain ⟨hU, d, -, hF⟩ := ReciprocityTheory.ChartRestriction.DS.Lap.schurB k r ε lam H σ μ h (haarSK_of hμ)
  refine ⟨hU, fun v w => ?_⟩
  have hc : ContinuousOn (fun g : Mat k r => ⟪w, σ g v⟫_ℂ) (GV k r) :=
    (continuous_inner.comp (continuous_const.prodMk continuous_id)).comp_continuousOn (hU.2.2 v)
  have hae : AEStronglyMeasurable (fun g : Mt k r => ⟪w, σ (Matrix.of g) v⟫_ℂ) μ :=
    SmoothA.aesm_of_contOn hμ.conc hc
  rw [memLp_two_iff_integrable_sq_norm hae]
  refine ((hF v w v w).1.re).congr (Filter.Eventually.of_forall fun g => ?_)
  show (⟪w, σ (Matrix.of g) v⟫_ℂ * star ⟪w, σ (Matrix.of g) v⟫_ℂ).re = ‖⟪w, σ (Matrix.of g) v⟫_ℂ‖ ^ 2
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
end ReciprocityTheory.ChartRestriction.DS.Mult1.TopTA
