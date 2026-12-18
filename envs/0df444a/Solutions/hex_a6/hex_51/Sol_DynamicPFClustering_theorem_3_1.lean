-- Prove2me | solution 1 for DynamicPFClustering.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:22:42.765678+00:00
-- url     : https://prove2.me/submissions/89972965-edff-4a7a-b308-03a6a53cb00b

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
theorem solution (rule : NaturalRule) :
    ∃ (P : Problem ℕ (ℝ × ℝ))
      (A : ReplacementAdversary ℕ (ℝ × ℝ))
      (N0 : Population ℕ) (C0 : CenterSet (ℝ × ℝ)),
      (∃ (N : ℕ → Population ℕ) (C : ℕ → CenterSet (ℝ × ℝ)),
        N 0 = N0 ∧ C 0 = C0 ∧ IsNaturalReplacementRun P rule 4 A N C) ∧
      ∀ (N : ℕ → Population ℕ) (C : ℕ → CenterSet (ℝ × ℝ)),
        N 0 = N0 → C 0 = C0 → IsNaturalReplacementRun P rule 4 A N C →
        ∀ alpha : ℝ, 1 ≤ alpha → ∃ t,
          ¬ P.SatisfiesPF (N t) (C t) 1 alpha (Problem.proportionalThreshold (N t) 4) := by
  let q : ℝ × ℝ := (10, 0)
  let C0 : Finset (ℝ × ℝ) := {(0, 0), (1, 0), (2, 0), (3, 0)}
  let loc : ℕ → ℝ × ℝ := fun j => if j = 0 then q else (0, 0)
  obtain ⟨P, hloc, hfeas⟩ := exists_problem_of_finset loc (insert q C0) (Finset.insert_nonempty _ _)
  have hC0card : C0.card = 4 := by
    simp only [C0]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair] <;>
      simp [Prod.ext_iff] <;> norm_num
  have hqC0 : q ∉ C0 := by simp [q, C0, Prod.ext_iff]
  have hsol : P.IsCenterSolution C0 4 := by
    refine ⟨fun c hc => ?_, hC0card⟩
    rw [hfeas]; exact Finset.mem_coe.2 (Finset.mem_insert_of_mem hc)
  refine ⟨P, fun _ t => { removed := some (t + 1), added := t + 2, forcedCenter := none },
    {0, 1}, C0, ⟨fun t => {0, t + 1}, fun _ => C0, rfl, rfl, ?_, fun _ => hsol⟩, ?_⟩
  · intro t
    refine ⟨t + 1, rfl, ⟨by simp, by simp, ?_⟩, Or.inl ⟨rfl, rfl, ?_⟩⟩
    · ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]; omega
    · rintro ⟨y, _, S, _, haS, _, hS⟩
      have := hS (t + 2) haS (0, 0) (by simp [C0])
      rw [hloc] at this
      simp [loc] at this
      exact absurd this (not_lt.2 dist_nonneg)
  · intro N C hN hC _ alpha _
    refine ⟨0, ?_⟩
    rw [hN, hC]
    rintro ⟨_, _, hPF⟩
    have hthr : Problem.proportionalThreshold ({0, 1} : Finset ℕ) 4 = 1 := by
      simp [Problem.proportionalThreshold]
    obtain ⟨i, hi, c, hc, hd⟩ := hPF {0} (by simp) (by rw [hthr]; simp) q
      (by rw [hfeas]; simp)
    simp only [Finset.mem_singleton] at hi
    subst hi
    rw [hloc] at hd
    simp only [loc, if_pos rfl, dist_self, mul_zero] at hd
    have : q = c := dist_le_zero.1 hd
    exact hqC0 (this ▸ hc)
