-- Prove2me | solution 1 for DynamicPFClustering.theorem_4_3
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:35:38.983622+00:00
-- url     : https://prove2.me/submissions/ae1339f5-36de-44f6-8b1a-2d7a8232615c

import Definitions.hex_8c.hex_ac.Def_DynamicPFClustering_Replacement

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

/-- A singleton is never a tightness violator at threshold one. -/
theorem ballRadius_singleton_le_localRadius {Agent X : Type*} [DecidableEq Agent] [MetricSpace X]
    [DecidableEq X] (P : Problem Agent X) (N : Population Agent) (x : Agent) (hx : x ∈ N) :
    P.ballRadius {x} ≤ P.localRadius N 1 x := by
  have h1 : 1 ≤ N.card := Finset.card_pos.2 ⟨x, hx⟩
  have hmem := P.localBall_mem N 1 x hx h1
  apply P.ball_minimal {x} (P.ballCenter (P.localBall N 1 x)) _ (by simp)
    (P.ballCenter_feasible _)
  intro i hi
  simp only [Finset.mem_singleton] at hi
  subst hi
  exact P.ball_contains _ _ hmem

/-- At threshold one, QualifiedGroupCapture on a singleton input outputs that singleton. -/
theorem qgc_singleton {Agent X : Type*} [DecidableEq Agent] [MetricSpace X]
    [DecidableEq X] (P : Problem Agent X) (N : Population Agent) (x : Agent) (hx : x ∈ N)
    (groups : GroupFamily Agent) (H : QualifiedGroupCapture P N {x} 1 groups) :
    groups = {{x}} := by
  obtain ⟨final, hr, hcard, rfl⟩ := H
  have key : ∀ s, Relation.ReflTransGen (QualifiedCaptureStep P N 1)
      { working := {x}, groups := ∅ } s →
      s = { working := {x}, groups := ∅ } ∨ s = { working := ∅, groups := {{x}} } := by
    intro s hs
    induction hs with
    | refl => exact Or.inl rfl
    | tail _ hst ih =>
      rename_i b c
      rcases ih with rfl | rfl
      · obtain ⟨B, ⟨hBsub, hBcard, _⟩, hcase⟩ := hst
        have hB : B = {x} := Finset.eq_of_subset_of_card_le hBsub (by simp [hBcard])
        subst hB
        have hbad : (({x} : Finset Agent).filter fun i =>
            2 * P.localRadius N 1 i < P.ballRadius {x}) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i hi
          simp only [Finset.mem_singleton] at hi
          subst hi
          have h1 := ballRadius_singleton_le_localRadius P N i hx
          have h2 : 0 ≤ P.localRadius N 1 i := P.ballRadius_nonneg _
          linarith
        rw [hbad] at hcase
        rcases hcase with ⟨hne, _⟩ | ⟨_, hw, hg⟩
        · simp at hne
        · right
          cases b
          simp only at hw hg
          subst hw hg
          simp
      · obtain ⟨B, ⟨hBsub, hBcard, _⟩, _⟩ := hst
        simp only [Finset.subset_empty] at hBsub
        subst hBsub
        simp at hBcard
  rcases key final hr with rfl | rfl
  · simp at hcard
  · rfl

end DynamicPFClustering

open DynamicPFClustering in
theorem solution : ¬ (∀ {Agent X : Type} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]
    (P : Problem Agent X) (k : ℕ) (N0 : Population Agent)
    (hk : 0 < k) (hN0 : N0.Nonempty)
    (henough : ∃ C : CenterSet X, P.IsCenterSolution C k),
    (∀ Nseq : ℕ → Population Agent, Nseq 0 = N0 → IsReplacementStream Nseq →
      ∃ run : ReplacementExecution P k, ∀ t, (run.round t).before.population = Nseq t) ∧
    ∀ run : ReplacementExecution P k, (run.round 0).before.population = N0 →
      (P.SatisfiesPF (run.round 0).before.population (run.round 0).before.centers 1 20 run.h) ∧
      ∀ t,
        P.IsCenterSolution (run.round t).after.centers k ∧
        P.SatisfiesPF (run.round t).after.population (run.round t).after.centers 1 20 run.h ∧
        RecourseAtMost 1 (run.round t).before.centers (run.round t).afterInsertion.centers ∧
        RecourseAtMost 1 (run.round t).afterInsertion.centers (run.round t).after.centers ∧
        RecourseAtMost 2 (run.round t).before.centers (run.round t).after.centers) := by
  intro H
  let a0 : ULift Bool := ULift.up false
  let a1 : ULift Bool := ULift.up true
  let p0 : ULift ℝ := ULift.up 0
  let p1 : ULift ℝ := ULift.up 10
  have hp : p0 ≠ p1 := by
    intro h; have := congrArg ULift.down h; norm_num [p0, p1] at this
  have ha : a0 ≠ a1 := by simp [a0, a1]
  let loc : ULift Bool → ULift ℝ := fun a => if a = a0 then p0 else p1
  obtain ⟨P, hloc, hfeas⟩ := exists_problem_of_finset loc ({p0, p1} : Finset (ULift ℝ)) (by simp)
  have hp0F : p0 ∈ P.feasible := by rw [hfeas]; simp
  have hp1F : p1 ∈ P.feasible := by rw [hfeas]; simp
  have hloc0 : P.location a0 = p0 := by rw [hloc]; simp [loc]
  have hloc1 : P.location a1 = p1 := by rw [hloc]; simp [loc, ha.symm]
  -- the true center of {a0} is p0 and the nearest center to a1 is p1
  have hbc0 : P.ballCenter {a0} = p0 := by
    have hr : P.ballRadius {a0} ≤ 0 := P.ball_minimal {a0} p0 0 (by simp) hp0F
      (by intro i hi; simp only [Finset.mem_singleton] at hi; subst hi; rw [hloc0]; simp)
    have := P.ball_contains {a0} a0 (by simp)
    rw [hloc0] at this
    exact (dist_le_zero.1 (le_trans this hr)).symm
  have hnc1 : P.nearestCenter a1 = p1 := by
    have := P.nearestCenter_minimal a1 p1 hp1F
    rw [hloc1, dist_self] at this
    exact (dist_le_zero.1 this).symm
  let Nseq : ℕ → Population (ULift Bool) := fun t => if t % 2 = 0 then {a0} else {a1}
  have hstream : IsReplacementStream Nseq := by
    intro t
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · refine ⟨a0, a1, by simp [Nseq, h], by simp [Nseq, h, ha.symm], ?_⟩
      have h' : (t + 1) % 2 = 1 := by omega
      simp [Nseq, h, h']
    · refine ⟨a1, a0, by simp [Nseq, h], by simp [Nseq, h, ha], ?_⟩
      have h' : (t + 1) % 2 = 0 := by omega
      simp [Nseq, h, h']
  obtain ⟨run, hrun⟩ := (H P 1 {a0} one_pos (by simp) ⟨{p0}, by
    refine ⟨fun c hc => ?_, by simp⟩; simp only [Finset.mem_singleton] at hc; subst hc; exact hp0F⟩).1
    Nseq rfl hstream
  -- analyse round 0
  set r := run.round 0 with hr
  have hpop0 : r.before.population = {a0} := by simpa [Nseq] using hrun 0
  have hpop1 : r.after.population = {a1} := by
    have := hrun 1
    rw [run.continuous 0] at this
    simpa [Nseq] using this
  have hh : run.h = 1 := by
    rw [run.threshold_eq, ← hr, hpop0]; simp [Problem.proportionalThreshold]
  obtain ⟨hqgc, hserve, hsub, hsol⟩ := run.initial
  rw [hh, ← hr, hpop0] at hqgc
  have hgroups := qgc_singleton P {a0} a0 (by simp) _ hqgc
  -- the initial centers are exactly {p0}
  have hcent : r.before.centers = {p0} := by
    have hmem : p0 ∈ r.before.centers := by
      apply hsub
      simp only [servingCenters, ← hr, hgroups, Finset.image_singleton, Finset.mem_singleton]
      rw [hserve {a0} (by rw [← hr, hgroups]; simp), hbc0]
    have hcard : r.before.centers.card = 1 := hsol.2
    obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hcard
    rw [hc] at hmem ⊢
    simp only [Finset.mem_singleton] at hmem
    rw [hmem]
  obtain ⟨hdel, hadd, hins, _⟩ := run.valid 0
  rw [← hr] at hdel hadd hins
  rw [hpop0, Finset.mem_singleton] at hdel
  have hadd1 : r.added = a1 := by
    rw [hpop0, Finset.mem_singleton] at hadd
    cases h : r.added with
    | up b => cases b
              · exact absurd h hadd
              · rfl
  obtain ⟨hinsert, fresh, hfresh, hgroupsI, hserveS, hserveF, hcase⟩ := hins
  rw [hadd1] at hinsert hserveF
  have hpopI : r.afterInsertion.population = {a1, a0} := by
    rw [hinsert.2, hpop0]
  -- the survivors are {{a0}}
  have hsurv : (r.before.groups.filter fun G => IsQualified P r.afterInsertion.population 1 G)
      = {{a0}} := by
    rw [hgroups, Finset.filter_singleton, if_pos]
    refine ⟨by rw [hpopI]; simp, by simp, ?_⟩
    intro i hi
    simp only [Finset.mem_singleton] at hi; subst hi
    have h1 := ballRadius_singleton_le_localRadius P r.afterInsertion.population a0
      (by rw [hpopI]; simp)
    have h2 : 0 ≤ P.localRadius r.afterInsertion.population 1 a0 := P.ballRadius_nonneg _
    linarith
  try rw [hh] at hfresh
  try rw [hh] at hgroupsI
  try rw [hh] at hserveS
  rw [hsurv] at hfresh hgroupsI hserveS
  have hun : r.afterInsertion.population \ covered {{a0}} = {a1} := by
    rw [hpopI]; ext z; simp [covered]; constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd h1 h2
    · rintro rfl; exact ⟨Or.inl rfl, ha.symm⟩
  rw [hun] at hfresh
  have hfr := qgc_singleton P _ a1 (by rw [hpopI]; simp) fresh hfresh
  subst hfr
  have hreq : servingCenters r.afterInsertion.serve r.afterInsertion.groups = {p0, p1} := by
    rw [hgroupsI]
    simp only [servingCenters, Finset.singleton_union, Finset.image_insert,
      Finset.image_singleton]
    rw [hserveS {a0} (by simp), hserveF {a1} (by simp), hserve {a0} (by rw [hgroups]; simp), hbc0, hnc1]
  rw [hreq, hcent, hadd1, hnc1] at hcase
  rcases hcase with ⟨hne, _⟩ | ⟨_, hod⟩
  · simp at hne
  · rcases hod with ⟨hm, _⟩ | ⟨_, d, hd, hdn, _⟩
    · simp only [Finset.mem_singleton] at hm; exact hp hm.symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hd hdn
      tauto
