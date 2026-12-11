-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_coupling
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T21:12:57.564851+00:00
-- url     : https://prove2.me/submissions/bc4eb357-ffd1-4f9a-ad77-2580a9ecb1c4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_89.hex_cf.Def_AdaptiveRefresh_Main_RAMTapeReplay
import Theorems.hex_4a.hex_11.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_replay_law
import Theorems.hex_a2.hex_e2.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_replay_outputs

open MeasureTheory AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation
namespace ReplayNormalization
private local instance : IsProbabilityMeasure
    ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) where
  measure_univ := by
    rw [Measure.restrict_apply_univ, Real.volume_Ico]
    norm_num

private theorem continuousTapeLaw_ae_unit :
    ∀ᵐ ω ∂continuousTapeLaw, ∀ i, ω i ∈ Set.Ico (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  have hf := measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure ℝ).restrict (Set.Ico 0 1)) i
  exact hf.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ico)

private theorem unit_tape_transfer (F : (ℕ → ℝ) → (ℕ → ℝ))
    (hF : MeasurePreserving F continuousTapeLaw continuousTapeLaw) (bad : Set (ℕ → ℝ)) :
    ∃ (F' : (ℕ → ℝ) → (ℕ → ℝ)) (bad' : Set (ℕ → ℝ)),
      MeasurePreserving F' continuousTapeLaw continuousTapeLaw ∧
      continuousTapeLaw bad' ≤ continuousTapeLaw bad ∧
      ∀ ω, F' ω ∉ bad' → (∀ i, ω i ∈ Set.Ico (0:ℝ) 1) ∧ F' ω = F ω ∧
        (∀ i, F ω i ∈ Set.Ico (0:ℝ) 1) ∧ F ω ∉ bad := by
  classical
  let U : Set (ℕ → ℝ) := {ω | ∀ i, ω i ∈ Set.Ico 0 1}
  have meas : MeasurableSet U := by
    change MeasurableSet {ω : ℕ → ℝ | ∀ i, ω i ∈ Set.Ico 0 1}
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ico
  have aeU : ∀ᵐ ω ∂continuousTapeLaw, ω ∈ U := continuousTapeLaw_ae_unit
  let F' := U.piecewise F id
  have eq : F' =ᵐ[continuousTapeLaw] F := aeU.mono fun ω h => Set.piecewise_eq_of_mem U F id h
  refine ⟨F',bad ∪ Uᶜ,⟨hF.measurable.piecewise meas measurable_id,(Measure.map_congr eq).trans hF.map_eq⟩,?_,?_⟩
  · exact (measure_union_le _ _).trans (by rw [show continuousTapeLaw Uᶜ = 0 from ae_iff.mp aeU,add_zero])
  intro ω h
  have hu : F' ω ∈ U := by by_contra hn; exact h (Or.inr hn)
  have hw : ω ∈ U := by
    by_contra hn
    simpa [F',Set.piecewise,hn] using hu
  have he : F' ω = F ω := Set.piecewise_eq_of_mem U F id hw
  exact ⟨hw,he,he ▸ hu,fun hb => h (Or.inl (he ▸ hb))⟩


end ReplayNormalization

theorem solution (K n m T : ℕ) (η c : ℝ) (G : Graph) (S : Strategy)
    (hK : 1 ≤ K) (hη : 0 < η) (hu : η < 1/2) (hg : ValidGraph n G) (hm : G.length ≤ m)
    (hw : ∀ z ∈ G, z.weight = 1) (hS : Measurable S)
    (dense : n < G.length) (sampled : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1) :
    ∃ (S' : Strategy) (F : (ℕ → ℝ) → (ℕ → ℝ)) (bad : Set (ℕ → ℝ)),
      Measurable S' ∧ MeasurePreserving F continuousTapeLaw continuousTapeLaw ∧
      continuousTapeLaw bad ≤ ENNReal.ofReal (budgetFailureHalf m c) ∧
      ∀ ω, F ω ∉ bad → ω ∈ budgetReferenceGood K n m T η G S' (fun _ _ => True) →
        RAMImplementation.SampledExecutionMatches K n m T η G S S' (RAMImplementation.sampledTransferBounds K c) (F ω) ω := by
  let q := 1-budgetSamplingRate K m η (initialMaxDegree n G)
  let F := replayTape K n m T η q G S
  let S' := replayAdversary K n m T η q G S
  obtain ⟨hq,hu',bad,hbad,matchRun⟩ := ram_replay_outputs K n m T η c G S hK hη hu hg hm hw dense sampled
  obtain ⟨hmS,hF⟩ := ram_replay_law K n m T η q G S hS hq hu'
  obtain ⟨F',bad',hF',hb',transfer⟩ := ReplayNormalization.unit_tape_transfer F hF bad
  refine ⟨S',F',bad',hmS,hF',hb'.trans hbad,?_⟩
  intro ω outside good
  obtain ⟨raw,he,ram,hout⟩ := transfer ω outside
  rw [he]
  exact matchRun ω raw ram hout good
