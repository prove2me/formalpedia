-- Prove2me | solution 1 for PI.VolStabSW.RPA.kap_ae
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:26:36.053955+00:00
-- url     : https://prove2.me/submissions/30c5f4fb-fe91-496a-a3e8-8ed4bfabbfb0

import Mathlib
import Definitions.hex_76.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_RestrProdSt
import Definitions.hex_c8.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_ESSymmApply
import Theorems.hex_af.hex_3e.Thm_PI_VolStabSW_RPA_kap_eval_null

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW PI.VolStabSW.RPA
open MeasureTheory Filter Finset
open scoped NNReal ENNReal
variable {ι : Type} {W : ι → Type} [∀ i, MeasurableSpace (W i)]
variable (m : ∀ i, Measure (W i)) (L : ∀ i, Set (W i))
variable {m L}
variable (m L)
variable [∀ i, SigmaFinite (m i)]
variable {m L}
namespace PI.VolStabSW.RPA
theorem _root_.solution [Countable ι] (hLm : ∀ i, MeasurableSet (L i)) (S : Finset ι) :
    ∀ᵐ x ∂kap m L S, ∀ i, (i ∈ S → x i ∉ L i) ∧ (i ∉ S → x i ∈ L i) := by

  rw [ae_all_iff]
  intro i
  by_cases hiS : i ∈ S
  · have h0 : kap m L S {x | x i ∈ L i} = 0 :=
      kap_eval_null (hLm i) (by simp [mu, hiS, Measure.restrict_apply (hLm i)])
    rw [ae_iff]
    simpa [hiS] using h0
  · have h0 : kap m L S {x | x i ∈ (L i)ᶜ} = 0 :=
      kap_eval_null (hLm i).compl (by simp [mu, hiS, Measure.restrict_apply (hLm i).compl])
    rw [ae_iff]
    simpa [hiS] using h0
end PI.VolStabSW.RPA
