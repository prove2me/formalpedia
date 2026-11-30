-- Prove2me | solution 1 for GlobalTheory.ConvSer.SubstSum.exists_decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:29:52.057797+00:00
-- url     : https://prove2.me/submissions/3c8b4869-5187-4bed-bd6f-bdd958164f20

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_4a.hex_16.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesConvergentSubstHasSumAndBounds
import Theorems.hex_26.hex_ff.Thm_GlobalTheory_ConvSer_SubstSum_decay_prod
import Theorems.hex_aa.hex_42.Thm_GlobalTheory_ConvSer_SubstSum_decay_of_small

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer
open GlobalTheory GlobalTheory.ConvSer GlobalTheory.ConvSer.SubstSum
variable {K : Type} [NormedField K] [IsUltrametricDist K] {τ : Type}
namespace GlobalTheory.ConvSer.SubstSum
theorem _root_.solution {σ : Type} [Fintype σ] (s : σ → MvPowerSeries τ K) (hs : ∀ i, Small (s i)) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ (ν : σ →₀ ℕ) (μ : τ →₀ ℕ),
      ‖MvPowerSeries.coeff μ (∏ i, s i ^ ν i)‖ ≤ θ ^ (ν.degree - μ.degree) := by
  classical
  set θ : ℝ := ((Finset.univ.sup fun i => ‖MvPowerSeries.constantCoeff (s i)‖₊ : NNReal) : ℝ)
    with hθdef
  have hsi : ∀ i, Intg (s i) ∧ ‖MvPowerSeries.constantCoeff (s i)‖ < 1 := hs
  have h0 : 0 ≤ θ := NNReal.coe_nonneg _
  have hlt : θ < 1 := by
    have : (Finset.univ.sup fun i => ‖MvPowerSeries.constantCoeff (s i)‖₊) < 1 :=
      (Finset.sup_lt_iff (by simp)).2 fun i _ => by
        have h := (hsi i).2
        rw [← coe_nnnorm] at h
        exact_mod_cast h
    exact_mod_cast this
  have hle : ∀ i, ‖MvPowerSeries.constantCoeff (s i)‖ ≤ θ := fun i => by
    rw [hθdef, ← coe_nnnorm]
    exact_mod_cast Finset.le_sup (f := fun i => ‖MvPowerSeries.constantCoeff (s i)‖₊)
      (Finset.mem_univ i)
  refine ⟨θ, h0, hlt, fun ν μ => ?_⟩
  have h := decay_prod h0 hlt.le Finset.univ s (fun i => decay_of_small (hsi i).1 (hle i)) ν μ
  rwa [← Finsupp.degree_eq_sum] at h
end GlobalTheory.ConvSer.SubstSum
