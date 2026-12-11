-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.ram_replay_outputs
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T22:15:30.250634+00:00
-- url     : https://prove2.me/submissions/57bc63df-c07b-44f3-87a6-4a14eb74bc8e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ab.hex_18.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_uniform_sampling_horizon
import Theorems.hex_08.hex_9e.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_output_matching_of_sample_limit
open MeasureTheory AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation
namespace ReplayOutputProof
private lemma le_foldl_max (l : List ℝ) (a : ℝ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left a x).trans (ih _)

private lemma mem_le_foldl_max {l : List ℝ} {x a : ℝ} (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact (le_max_right a _).trans (le_foldl_max ys _)
    · exact ih hx

private theorem exactBranch_delta_pos (n : ℕ) (G : Graph) (hG : ValidGraph n G)
    (hw : ∀ e ∈ G, e.weight = 1) (hne : G ≠ []) :
    0 < initialMaxDegree n G := by
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil G hne
  obtain ⟨hu, hv, huv, _⟩ := hG.2 e he
  let eu : Fin n := ⟨e.u, hu⟩
  let ev : Fin n := ⟨e.v, hv⟩
  have h1 : (0 : ℝ) < pairWeights n G eu ev := by
    have hgen : ∀ (L : Graph), (∀ f ∈ L, f.weight = 1) → e ∈ L → 0 < pairWeights n L eu ev := by
      intro L hLw heL
      induction L with
      | nil => cases heL
      | cons x xs ih =>
        unfold pairWeights at ih ⊢
        simp only [List.map_cons, List.sum_cons]
        have hx0 : 0 ≤ if (x.u = eu.val ∧ x.v = ev.val) ∨ (x.v = eu.val ∧ x.u = ev.val)
            then x.weight else 0 := by
          split
          · rw [hLw x List.mem_cons_self]; norm_num
          · exact le_rfl
        rcases List.mem_cons.mp heL with rfl | hxs
        · have hxnonneg : 0 ≤ (xs.map fun f =>
              if (f.u = eu.val ∧ f.v = ev.val) ∨ (f.v = eu.val ∧ f.u = ev.val)
              then f.weight else 0).sum := by
            apply List.sum_nonneg
            intro y hy
            obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hy
            split
            · rw [hLw f (List.mem_cons_of_mem e hf)]; norm_num
            · exact le_rfl
          have hc : (e.u = eu.val ∧ e.v = ev.val) ∨ (e.v = eu.val ∧ e.u = ev.val) :=
            Or.inl ⟨rfl, rfl⟩
          rw [if_pos hc, hLw e List.mem_cons_self]
          linarith
        · have hxs_pos := ih (fun f hf => hLw f (List.mem_cons_of_mem x hf)) hxs
          linarith
    exact hgen G hw he
  have hpw_nonneg : ∀ v : Fin n, 0 ≤ pairWeights n G eu v := by
    intro v
    apply List.sum_nonneg
    intro y hy
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hy
    split
    · rw [hw f hf]; norm_num
    · exact le_rfl
  have hdeg : 0 < degree n G eu := by
    change 0 < ∑ v : Fin n, pairWeights n G eu v
    exact lt_of_lt_of_le h1 (Finset.single_le_sum (fun v _ => hpw_nonneg v) (Finset.mem_univ ev))
  exact lt_of_lt_of_le hdeg (mem_le_foldl_max (List.mem_ofFn.mpr ⟨eu, rfl⟩))
end ReplayOutputProof
open ReplayOutputProof
theorem solution (K n m T : ℕ) (η c : ℝ) (G : Graph) (S : Strategy)
    (hK : 1 ≤ K) (hη : 0 < η) (hu : η < 1/2) (hg : ValidGraph n G) (hm : G.length ≤ m)
    (hw : ∀ z ∈ G, z.weight = 1) (dense : n < G.length)
    (sampled : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1) :
    let q := 1-budgetSamplingRate K m η (initialMaxDegree n G)
    let F := replayTape K n m T η q G S
    let S' := replayAdversary K n m T η q G S
    0 < q ∧ q < 1 ∧ ∃ bad : Set (ℕ → ℝ),
      continuousTapeLaw bad ≤ ENNReal.ofReal (budgetFailureHalf m c) ∧
      ∀ ω, (∀ i, ω i ∈ Set.Ico (0:ℝ) 1) → (∀ i, F ω i ∈ Set.Ico (0:ℝ) 1) →
        F ω ∉ bad → ω ∈ budgetReferenceGood K n m T η G S' (fun _ _ => True) →
        RAMImplementation.SampledExecutionMatches K n m T η G S S' (RAMImplementation.sampledTransferBounds K c) (F ω) ω := by
  dsimp only
  let Δ := initialMaxDegree n G
  let p := budgetSamplingRate K m η Δ
  let q := 1-p
  have hK' : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hd : 0 < Δ := by
    apply exactBranch_delta_pos n G hg hw
    intro hempty
    simp [hempty] at dense
  have hp : 0 < p := by dsimp [p,budgetSamplingRate]; apply lt_min <;> positivity
  have hlt : p < 1 := lt_of_le_of_ne (min_le_left _ _) sampled
  have hq : 0 < q := sub_pos.mpr hlt
  have huq : q < 1 := by dsimp [q]; linarith
  obtain ⟨bad,hbad,hbound⟩ := ram_uniform_sampling_horizon q ⟨hq.le,huq.le⟩ m G.length ⌊Δ⌋₊ hm c
  refine ⟨hq,huq,bad,hbad,?_⟩
  intro ω hraw hram hout good
  exact ram_output_matching_of_sample_limit K n m T η c G S hK hη hu hg hm hw dense sampled ω
    hq huq hraw hram (hbound _ hout hram) good

