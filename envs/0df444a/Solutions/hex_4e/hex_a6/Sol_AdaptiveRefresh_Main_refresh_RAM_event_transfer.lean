-- Prove2me | solution 1 for AdaptiveRefresh.Main.refresh_RAM_event_transfer
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T21:11:26.01116+00:00
-- url     : https://prove2.me/submissions/8411a54f-3fb9-4a6a-8b25-6cbcd906e391
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_6c.hex_02.Def_AdaptiveRefresh_Main_RAMExecutionBounds
import Theorems.hex_c6.hex_4f.Thm_AdaptiveRefresh_Main_tape_outer_measure_preimage
import Theorems.hex_7e.hex_d1.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_exact_execution
import Theorems.hex_9b.hex_27.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_coupling

open MeasureTheory
namespace AdaptiveRefresh.Main.RAMImplementation

private theorem sampled_failure_of_matches (K n m T : ℕ) (η c : ℝ) (G : Graph) (S S' : Strategy)
    (B : ResourceBounds) (F : (ℕ → ℝ) → (ℕ → ℝ)) (bad : Set (ℕ → ℝ))
    (hdense : n < G.length) (hnp : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1)
    (hF : MeasurePreserving F continuousTapeLaw continuousTapeLaw)
    (hbad : continuousTapeLaw bad ≤ ENNReal.ofReal (budgetFailureHalf m c))
    (hrun : ∀ ω, F ω ∉ bad →
      ω ∈ budgetReferenceGood K n m T η G S' (fun _ _ => True) →
      SampledExecutionMatches K n m T η G S S' B (F ω) ω)
    (Q : Graph → Graph → Prop)
    (hQ : ∀ live live' H H', live.Perm live' → H.Perm H' → Q live H → Q live' H') :
    continuousTapeLaw (Successful (sampledRefreshProgram K) B n m 0 T η G true S Q)ᶜ ≤
      continuousTapeLaw (budgetReferenceGood K n m T η G S' Q)ᶜ +
        ENNReal.ofReal (budgetFailureHalf m c) := by
  let failure := (Successful (sampledRefreshProgram K) B n m 0 T η G true S Q)ᶜ
  let good := budgetReferenceGood K n m T η G S' Q
  have hsub : F ⁻¹' failure ⊆ goodᶜ ∪ F ⁻¹' bad := by
    intro ω hf
    by_contra h
    have hg : ω ∈ good := by by_contra hn; exact h (Or.inl hn)
    have hw : F ω ∉ bad := fun hn => h (Or.inr hn)
    rcases hg with he | he | ⟨hstop,hall⟩
    · cases G <;> simp_all
    · exact hnp he
    obtain ⟨k,first,rest,hd,ho,hi,hs⟩ := hrun ω hw
      (Or.inr (Or.inr ⟨hstop,fun i => ⟨(hall i).1,fun _ => trivial⟩⟩))
    apply hf
    refine ⟨k,hd,first,rest,ho,hi,?_⟩
    intro j o hj
    obtain ⟨hr,hsize,hwork,i,hcomplete,hl,hH⟩ := hs j o hj
    exact ⟨hr,hQ _ _ _ _ hl hH ((hall i).2 hcomplete),hsize,hwork⟩
  calc
    continuousTapeLaw failure = continuousTapeLaw (F ⁻¹' failure) := (tape_outer_measure_preimage hF _).symm
    _ ≤ continuousTapeLaw (goodᶜ ∪ F ⁻¹' bad) := measure_mono hsub
    _ ≤ continuousTapeLaw goodᶜ + continuousTapeLaw (F ⁻¹' bad) := measure_union_le _ _
    _ ≤ _ := by rw [tape_outer_measure_preimage hF]; exact add_le_add le_rfl hbad


end AdaptiveRefresh.Main.RAMImplementation

open AdaptiveRefresh.Main

theorem solution (h : ℕ) (c : ℝ) (hc : 0 < c) (K : ℕ) (hK : 1 ≤ K) :
    ∃ (L : ℕ) (P : OnlineProgram) (B : ResourceBounds),
      1 ≤ L ∧ PositiveBounds B ∧ B.sizeConstant = (10 ^ 4 : ℝ) * L ∧
      B.sizeLogExponent = 2 ∧ B.sizeAccuracyExponent = 2 ∧ ∀ (n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy),
      0 < η → η < 1 / 2 → ValidGraph n G → G.length ≤ m →
      (∀ e ∈ G, e.weight = 1) → T ≤ (n + m + 2) ^ h → Measurable S →
      ∃ S' : Strategy, Measurable S' ∧ ∀ Q : Graph → Graph → Prop,
        (∀ live H, H.Perm live → Q live H) →
        (∀ live live' H H', live.Perm live' → H.Perm H' → Q live H → Q live' H') →
        continuousTapeLaw (Successful P B n m 0 T η G true S Q)ᶜ ≤
          continuousTapeLaw (budgetReferenceGood K n m T η G S' Q)ᶜ +
            ENNReal.ofReal (budgetFailureHalf m c) := by
  let B := RAMImplementation.sampledTransferBounds K c
  have hcost : 0 < B.initConstant := by
    dsimp [B,RAMImplementation.sampledTransferBounds]; positivity
  refine ⟨4*K,RAMImplementation.sampledRefreshProgram K,B,by omega,⟨?_,hcost,hcost⟩,?_,rfl,rfl,?_⟩
  · change 0 < (10^4:ℝ)*(4*K)
    have : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
    positivity
  · simp [B,RAMImplementation.sampledTransferBounds]
  intro n m T η G S hη hu hg hm hw _ hS
  by_cases hex : G.length ≤ n ∨ budgetSamplingRate K m η (initialMaxDegree n G) = 1
  · refine ⟨fun _ => ([], []),measurable_const,?_⟩
    intro Q hQ _
    let success : Set (ℕ → ℝ) := Successful (RAMImplementation.sampledRefreshProgram K) B n m 0 T η G true S Q
    change continuousTapeLaw successᶜ ≤ _
    have he : successᶜ = (∅ : Set (ℕ → ℝ)) :=
      Set.eq_empty_iff_forall_notMem.mpr fun ω hω => hω
        (RAMImplementation.ram_exact_execution K n m T η c G S ω hK hg hm hw hη hu hex Q hQ)
    rw [he,measure_empty]; exact bot_le
  · push Not at hex
    obtain ⟨S',F,bad,hs',hF,hbad,hrun⟩ := RAMImplementation.ram_sampled_execution_coupling
      K n m T η c G S hK hη hu hg hm hw hS hex.1 hex.2
    refine ⟨S',hs',?_⟩
    intro Q _ hQ
    exact RAMImplementation.sampled_failure_of_matches K n m T η c G S S' B F bad
      hex.1 hex.2 hF hbad hrun Q hQ
