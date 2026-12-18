-- Prove2me | solution 1 for DynamicPFClustering.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:25:42.465801+00:00
-- url     : https://prove2.me/submissions/42f57727-22b8-40e4-8480-2c30cb455a5c

import Definitions.hex_5c.hex_53.Def_DynamicPFClustering_Negative

set_option autoImplicit false

open Classical

noncomputable section
namespace DynamicPFClustering

theorem exists_problem_of_finset {Agent X : Type*} [DecidableEq Agent] [MetricSpace X]
    [DecidableEq X] (loc : Agent → X) (F : Finset X) (hF : F.Nonempty) :
    ∃ P : Problem Agent X, P.location = loc ∧ P.feasible = (F : Set X) := by
  -- the enclosing radius of `G` around `y`
  let f : Finset Agent → X → NNReal := fun G y => G.sup fun i => nndist (loc i) y
  have hfle : ∀ G y i, i ∈ G → dist (loc i) y ≤ (f G y : ℝ) := by
    intro G y i hi
    have : nndist (loc i) y ≤ f G y := Finset.le_sup (f := fun i => nndist (loc i) y) hi
    exact_mod_cast this
  have hfge : ∀ G y (r : ℝ), G.Nonempty → (∀ i ∈ G, dist (loc i) y ≤ r) → (f G y : ℝ) ≤ r := by
    intro G y r hG hr
    obtain ⟨j, hj⟩ := hG
    have hr0 : 0 ≤ r := le_trans dist_nonneg (hr j hj)
    have : f G y ≤ r.toNNReal := by
      apply Finset.sup_le
      intro i hi
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0]
      exact_mod_cast hr i hi
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0] at this
    exact this
  have hcen : ∀ G : Finset Agent, ∃ y ∈ F, ∀ z ∈ F, f G y ≤ f G z :=
    fun G => Finset.exists_min_image F (f G) hF
  let bc : Finset Agent → X := fun G => Classical.choose (hcen G)
  have bc_mem : ∀ G, bc G ∈ F := fun G => (Classical.choose_spec (hcen G)).1
  have bc_min : ∀ G z, z ∈ F → f G (bc G) ≤ f G z :=
    fun G => (Classical.choose_spec (hcen G)).2
  let br : Finset Agent → ℝ := fun G => (f G (bc G) : ℝ)
  have br_min : ∀ G y r, G.Nonempty → y ∈ F → (∀ i ∈ G, dist (loc i) y ≤ r) → br G ≤ r := by
    intro G y r hG hy hr
    exact le_trans (by exact_mod_cast bc_min G y hy) (hfge G y r hG hr)
  -- local balls
  have hlb : ∀ (N : Finset Agent) (h : ℕ) (i : Agent), i ∈ N → h ≤ N.card →
      ∃ B ∈ N.powerset.filter (fun S => i ∈ S ∧ h ≤ S.card),
        ∀ S ∈ N.powerset.filter (fun S => i ∈ S ∧ h ≤ S.card), br B ≤ br S := by
    intro N h i hi hh
    apply Finset.exists_min_image
    exact ⟨N, by simp [hi, hh]⟩
  have hlb' : ∀ (N : Finset Agent) (h : ℕ) (i : Agent), ∃ B : Finset Agent, B ⊆ N ∧
      (i ∈ N → h ≤ N.card → i ∈ B ∧ h ≤ B.card ∧
        ∀ S, S ⊆ N → i ∈ S → h ≤ S.card → br B ≤ br S) := by
    intro N h i
    by_cases hc : i ∈ N ∧ h ≤ N.card
    · obtain ⟨B, hB, hmin⟩ := hlb N h i hc.1 hc.2
      simp only [Finset.mem_filter, Finset.mem_powerset] at hB
      refine ⟨B, hB.1, fun _ _ => ⟨hB.2.1, hB.2.2, fun S hS hiS hS' => hmin S (by simp [hS, hiS, hS'])⟩⟩
    · exact ⟨N, le_rfl, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
  let lb : Finset Agent → ℕ → Agent → Finset Agent := fun N h i => Classical.choose (hlb' N h i)
  have hnc : ∀ i : Agent, ∃ y ∈ F, ∀ z ∈ F, dist (loc i) y ≤ dist (loc i) z :=
    fun i => Finset.exists_min_image F (fun y => dist (loc i) y) hF
  refine ⟨{
    location := loc
    feasible := (F : Set X)
    ballCenter := bc
    ballRadius := br
    ballCenter_feasible := fun G => bc_mem G
    ballRadius_nonneg := fun G => NNReal.coe_nonneg _
    ball_contains := fun G i hi => hfle G (bc G) i hi
    ball_minimal := fun G y r hG hy hr => br_min G y r hG hy hr
    localBall := lb
    localBall_subset := ?_
    localBall_mem := ?_
    localBall_card := ?_
    localBall_minimal := ?_
    nearestCenter := fun i => Classical.choose (hnc i)
    nearestCenter_feasible := fun i => (Classical.choose_spec (hnc i)).1
    nearestCenter_minimal := fun i y hy => (Classical.choose_spec (hnc i)).2 y hy }, rfl, rfl⟩
  · intro N h i
    exact (Classical.choose_spec (hlb' N h i)).1
  · intro N h i hi hh
    exact ((Classical.choose_spec (hlb' N h i)).2 hi hh).1
  · intro N h i hi hh
    exact ((Classical.choose_spec (hlb' N h i)).2 hi hh).2.1
  · intro N h i S hi hh hS hiS hS'
    exact ((Classical.choose_spec (hlb' N h i)).2 hi hh).2.2 S hS hiS hS'

end DynamicPFClustering

open DynamicPFClustering in
theorem solution (rule : NaturalRule)
    (hrule : rule = .lsc ∨ rule = .gcccNontruncated) (k : ℕ) (hk : 8 ≤ k) :
    ∃ (P : Problem ℕ ℝ) (moves : ℕ → NaturalMove ℕ ℝ)
      (N : ℕ → Population ℕ) (C : ℕ → CenterSet ℝ),
      IsNaturalInsertionRun P rule k moves N C ∧
      P.SatisfiesPF (N 0) (C 0) 1 1 (Problem.proportionalThreshold (N 0) k) ∧
      ∃ t, ¬ P.SatisfiesPF (N t) (C t) 1 (↑(k / 4) : ℝ)
        (Problem.proportionalThreshold (N t) k) := by
  let C0 : Finset ℝ := (Finset.range k).image (fun j : ℕ => (j : ℝ))
  let C1 : Finset ℝ := (insert (-9 : ℝ) C0).erase 1
  let F : Finset ℝ := insert (-10 : ℝ) (insert (-9 : ℝ) C0)
  let loc : ℕ → ℝ := fun j => if j = 1 then -10 else 0
  obtain ⟨P, hloc, hfeas⟩ := exists_problem_of_finset loc F (Finset.insert_nonempty _ _)
  have memC0 : ∀ x : ℝ, x ∈ C0 ↔ ∃ j, j < k ∧ (j : ℝ) = x := by
    intro x; simp [C0]
  have h0C0 : (0 : ℝ) ∈ C0 := (memC0 0).2 ⟨0, by omega, by simp⟩
  have h1C0 : (1 : ℝ) ∈ C0 := (memC0 1).2 ⟨1, by omega, by simp⟩
  have hnonneg : ∀ c ∈ C0, (0 : ℝ) ≤ c := by
    intro c hc; obtain ⟨j, _, rfl⟩ := (memC0 c).1 hc; exact Nat.cast_nonneg j
  have h9C0 : (-9 : ℝ) ∉ C0 := fun h => by linarith [hnonneg _ h]
  have h10C0 : (-10 : ℝ) ∉ C0 := fun h => by linarith [hnonneg _ h]
  have hC0card : C0.card = k := by
    simp only [C0]
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hC1card : C1.card = k := by
    simp only [C1]
    rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem h1C0),
      Finset.card_insert_of_notMem h9C0, hC0card]; simp
  have h0C1 : (0 : ℝ) ∈ C1 := by simp [C1, h0C0]
  have hmemC1 : ∀ c ∈ C1, c = -9 ∨ c ∈ C0 := by
    intro c hc; simp only [C1, Finset.mem_erase, Finset.mem_insert] at hc; tauto
  have h10C1 : (-10 : ℝ) ∉ C1 := by
    intro h; rcases hmemC1 _ h with h | h
    · norm_num at h
    · exact h10C0 h
  have hfeasC0 : ∀ c ∈ C0, c ∈ P.feasible := by
    intro c hc; rw [hfeas]; simp [F, hc]
  have hfeasC1 : ∀ c ∈ C1, c ∈ P.feasible := by
    intro c hc; rw [hfeas]
    rcases hmemC1 c hc with h | h
    · simp [F, h]
    · simp [F, h]
  have hthr : ∀ n, 1 ≤ n → n ≤ k → Problem.proportionalThreshold (Finset.range n) k = 1 := by
    intro n hn hnk
    simp only [Problem.proportionalThreshold, Finset.card_range]
    rw [Nat.div_eq_iff (by omega)]; omega
  -- distances
  have dist_nm : ∀ c ∈ C0, dist (-10 : ℝ) c = 10 + c := by
    intro c hc; rw [Real.dist_eq, abs_of_neg (by linarith [hnonneg c hc])]; ring
  -- the step at time 0
  let N : ℕ → Finset ℕ := fun t => Finset.range (t + 1)
  let C : ℕ → Finset ℝ := fun t => if t = 0 then C0 else C1
  let moves : ℕ → NaturalMove ℕ ℝ := fun t =>
    { removed := none, added := t + 1, forcedCenter := if t = 0 then some (-9) else none }
  have hblock : IsNewBlockingCenter P (Finset.range 2) k C0 1 (-9) := by
    refine ⟨by rw [hfeas]; simp [F], {1}, by simp, by simp, ?_, ?_⟩
    · rw [hthr 2 (by omega) (by omega)]; simp
    · intro i hi c hc
      simp only [Finset.mem_singleton] at hi; subst hi
      rw [hloc]; simp only [loc, if_pos rfl]
      rw [dist_nm c hc, Real.dist_eq]; norm_num; linarith [hnonneg c hc]
  have hsel : NaturalSelection P rule (Finset.range 2) k (insert (-9) C0) C1 := by
    rcases hrule with rfl | rfl
    · -- LSC
      refine ⟨fun i => if i = 1 then -9 else 0, ?_, 1, Finset.mem_insert_of_mem h1C0, ?_, rfl⟩
      · intro i hi
        simp only [Finset.mem_range] at hi
        interval_cases i
        · refine ⟨Finset.mem_insert_of_mem h0C0, fun c _ => ?_⟩
          rw [hloc]; simp [loc]
        · refine ⟨Finset.mem_insert_self _ _, fun c hc => ?_⟩
          rw [hloc]; simp only [loc, if_pos rfl]
          rcases Finset.mem_insert.1 hc with rfl | hc
          · exact le_rfl
          · rw [dist_nm c hc, Real.dist_eq]; norm_num; linarith [hnonneg c hc]
      · have : support (Finset.range 2) (fun i => if i = 1 then (-9 : ℝ) else 0) 1 = 0 := by
          simp only [support, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x _; split_ifs <;> norm_num
        rw [this]; simp
    · -- non-truncated GCCC
      show GCCCSelection P (Finset.range 2) k false (insert (-9) C0) C1
      have hh : Problem.proportionalThreshold (Finset.range 2) k = 1 := hthr 2 (by omega) (by omega)
      simp only [GCCCSelection, hh]
      refine ⟨{ delta := 1, working := ∅, selected := {-9, 0} }, ?_, by simp, ?_, ?_, hC1card⟩
      · apply Relation.ReflTransGen.tail (b := { delta := 0, working := {1}, selected := {0} })
        · apply Relation.ReflTransGen.single
          refine ⟨le_rfl, le_rfl, Or.inr ⟨0, by simp [h0C0], ?_⟩⟩
          refine ⟨fun r h1 h2 => absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _), ?_, ?_, ?_⟩
          · apply Finset.card_pos.2
            exact ⟨0, by simp [hloc, loc]⟩
          · ext x
            simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range,
              Finset.mem_singleton, hloc, loc]
            constructor
            · rintro rfl; norm_num
            · rintro ⟨h1, h2⟩
              by_contra hx
              have : x = 0 := by omega
              subst this; simp at h2
          · simp
        · refine ⟨by norm_num, by norm_num, Or.inr ⟨-9, by simp [h9C0], ?_⟩⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro r hr1 hr2
            refine ⟨Or.inr ?_, ?_⟩
            · intro c hc
              simp only [Finset.mem_singleton] at hc; subst hc
              simp only [Finset.filter_eq_empty_iff, Finset.mem_singleton]
              rintro x rfl; rw [hloc]; simp only [loc, if_pos rfl]
              rw [Real.dist_eq]; norm_num; linarith
            · intro c hc
              simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert] at hc
              apply Nat.lt_one_iff.2
              simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_singleton]
              rintro x rfl; rw [hloc]; simp only [loc, if_pos rfl]
              rcases hc.1 with rfl | hc'
              · rw [Real.dist_eq]; norm_num; linarith
              · rw [dist_nm c hc']; have := hnonneg c hc'; linarith
          · apply Finset.card_pos.2
            refine ⟨1, ?_⟩
            simp only [Finset.mem_filter, Finset.mem_singleton, true_and, hloc, loc, if_pos rfl]
            rw [Real.dist_eq]; norm_num
          · ext x
            simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_singleton, hloc, loc]
            constructor
            · simp
            · rintro ⟨rfl, h⟩; simp [Real.dist_eq] at h; norm_num at h
          · rfl
      · intro c hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · simp [C1]; norm_num
        · exact h0C1
      · exact Finset.erase_subset _ _
  refine ⟨P, moves, N, C, ⟨?_, ?_⟩, ?_, 1, ?_⟩
  · intro t
    refine ⟨rfl, ⟨by simp [N, moves], ?_⟩, ?_⟩
    · simp only [N]; rw [Finset.range_add_one]
    · rcases Nat.eq_zero_or_pos t with rfl | ht
      · refine Or.inr ⟨-9, by simp [moves], ?_, ?_⟩
        · simpa [N, C, moves] using hblock
        · simpa [N, C, moves] using hsel
      · refine Or.inl ⟨by simp [moves]; omega, by simp [C]; omega, ?_⟩
        rintro ⟨y, _, S, _, haS, _, hS⟩
        have hC : C t = C1 := by simp [C]; omega
        have := hS (t + 1) haS 0 (by rw [hC]; exact h0C1)
        rw [hloc] at this
        simp only [loc, show t + 1 ≠ 1 by omega, if_false, dist_self] at this
        exact absurd this (not_lt.2 dist_nonneg)
  · intro t
    by_cases ht : t = 0
    · simp only [C, if_pos ht]; exact ⟨hfeasC0, hC0card⟩
    · simp only [C, if_neg ht]; exact ⟨hfeasC1, hC1card⟩
  · refine ⟨le_rfl, le_rfl, ?_⟩
    intro S hS hcard y _
    simp only [N, C, if_pos rfl]
    have hS0 : S = {0} := by
      have h1 : S.Nonempty := by
        rw [hthr 1 le_rfl (by omega)] at hcard
        push_cast at hcard
        exact Finset.card_pos.1 (by exact_mod_cast (by linarith : (0:ℝ) < S.card))
      obtain ⟨x, hx⟩ := h1
      have : x = 0 := by have := hS hx; simp [N] at this; exact this
      subst this
      apply Finset.eq_singleton_iff_unique_mem.2 ⟨hx, fun z hz => by
        have := hS hz; simpa [N] using this⟩
    subst hS0
    refine ⟨0, by simp, 0, h0C0, ?_⟩
    rw [hloc]; simp [loc]
  · rintro ⟨_, _, hPF⟩
    have hN1 : N 1 = Finset.range 2 := rfl
    obtain ⟨i, hi, c, hc, hd⟩ := hPF {1} (by simp [N]) (by rw [hN1, hthr 2 (by omega) (by omega)]; simp) (-10)
      (by rw [hfeas]; simp [F])
    simp only [Finset.mem_singleton] at hi; subst hi
    rw [hloc] at hd
    simp only [loc, if_pos rfl, dist_self, mul_zero] at hd
    have : (-10 : ℝ) = c := dist_le_zero.1 hd
    simp only [C, one_ne_zero, if_false] at hc
    exact h10C1 (this ▸ hc)
