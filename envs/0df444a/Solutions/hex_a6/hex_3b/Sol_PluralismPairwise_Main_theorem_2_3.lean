-- Prove2me | solution 1 for PluralismPairwise.Main.theorem_2_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:14:54.682271+00:00
-- url     : https://prove2.me/submissions/6891f2f2-4532-4989-8c87-1fa5f3a0410e

import Theorems.hex_67.hex_39.Thm_PluralismPairwise_Main_lemma_2_2
import Theorems.hex_7e.hex_06.Thm_PluralismPairwise_Main_lemma_A_1

open PluralismPairwise.Main

/-- Zero-threshold responses for a model with nonnegative weights (no normalization needed). -/
private lemma zeroResponse_formula {X : Type*} [DecidableEq X] {Y : X → Type*}
    {I : Type*} [Fintype I] (h : LinkFunction) (beta : ℝ)
    (phi : RuleAggregator (Rule X Y)) (M : PriorityModel I (Rule X Y))
    (hw : ∀ i, 0 ≤ M.weight i) (q : Query X Y) :
    zeroResponse h beta phi M q = fun w => match w with
      | .prefer => scaledLink h beta (decisiveness phi M q)
      | .reverse => scaledLink h beta (-decisiveness phi M q)
      | .indifferent | .conflict => 0 := by
  have hr : 0 ≤ valence phi M q := by
    unfold valence directionalMinus directionalPlus
    apply add_nonneg <;> apply Finset.sum_nonneg <;> intro i _ <;>
      exact mul_nonneg (hw i) (le_max_right _ _)
  have h0 : 0 ≤ valence phi M q - 0 := by linarith
  have hr' : ¬ (valence phi M q - 0 < 0) := by linarith
  funext w
  cases w
  · simp only [zeroResponse, baselineResponse, if_pos h0]; simp
  · simp only [zeroResponse, baselineResponse, if_pos h0]; simp
  · simp only [zeroResponse, baselineResponse, if_neg hr']
  · simp only [zeroResponse, baselineResponse, if_pos h0]
    simp only [zero_mul, sub_zero, scaledLink, mul_neg]
    rw [h.symmetric]; ring

/-- Decisiveness of a model with background-independent gaps (unanimous aggregator). -/
private lemma decisiveness_const {X : Type*} [DecidableEq X] {Y : X → Type*}
    {I : Type*} [Fintype I] (phi : RuleAggregator (Rule X Y))
    (hunanimous : Unanimous phi) (M : PriorityModel I (Rule X Y))
    (q : Query X Y) (delta : I → ℝ) (hgap : ∀ j F, gap M j F q = delta j) :
    decisiveness phi M q = ∑ j, M.weight j * delta j := by
  have hswap : ∀ j F, gap M j F q.swap = -delta j := by
    intro j F
    rw [← hgap j F]
    simp only [gap, Query.swap]
    ring
  unfold decisiveness directionalMinus directionalPlus
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : (fun F => gap M j F q) = fun _ => delta j := funext fun F => hgap j F
  have e2 : (fun F => gap M j F q.swap) = fun _ => -delta j := funext fun F => hswap j F
  rw [e1, e2, hunanimous, hunanimous, ← mul_sub]
  congr 1
  unfold PluralismPairwise.Main.posPart
  rcases le_total 0 (delta j) with hd | hd
  · rw [max_eq_left hd, max_eq_right (by linarith)]; ring
  · rw [max_eq_right hd, max_eq_left (by linarith)]; ring

/-- Response formula equals the S-RUM once the decisiveness is the score gap. -/
private lemma formula_eq_srum {X : Type*} {Y : X → Type*} (h : LinkFunction) (beta k : ℝ)
    (V : (x : X) → Y x → ℝ) (q : Query X Y) (hk : k = V q.x q.y - V q.x q.y') :
    (fun w => match w with
      | .prefer => scaledLink h beta k
      | .reverse => scaledLink h beta (-k)
      | .indifferent | .conflict => 0 : Response → ℝ) = srumResponse h beta V q := by
  funext w
  cases w
  · simp only [srumResponse, hk]
  · simp only [srumResponse, scaledLink, mul_neg, hk, h.symmetric]
  · rfl
  · rfl

/-- Updating one coordinate changes an additive objective by one summand. -/
private lemma sum_update {X : Type*} [Fintype X] [DecidableEq X] {Y : X → Type*}
    (V : (x : X) → Y x → ℝ) (F : Rule X Y) (x : X) (y : Y x) :
    ∑ x', V x' (Function.update F x y x') = (∑ x', V x' (F x')) - V x (F x) + V x y := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  have : ∑ x' ∈ Finset.univ.erase x, V x' (Function.update F x y x') =
      ∑ x' ∈ Finset.univ.erase x, V x' (F x') := by
    refine Finset.sum_congr rfl fun x' hx' => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx')]
  rw [this]; simp; ring

/-- Telescoping for an objective whose one-coordinate changes are background independent. -/
private lemma telescope {X : Type*} [Fintype X] [DecidableEq X] {Y : X → Type*}
    (f : Rule X Y → ℝ)
    (hf : ∀ (F G : Rule X Y) (x : X) (y y' : Y x),
      f (Function.update F x y) - f (Function.update F x y') =
        f (Function.update G x y) - f (Function.update G x y'))
    (F0 F : Rule X Y) :
    ∑ x, (f (Function.update F0 x (F x)) - f F0) = f F - f F0 := by
  have key : ∀ s : Finset X, f (fun x => if x ∈ s then F x else F0 x) - f F0 =
      ∑ x ∈ s, (f (Function.update F0 x (F x)) - f F0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, ← ih]
      set G : Rule X Y := fun x => if x ∈ s then F x else F0 x with hG
      have h1 : (fun x => if x ∈ insert a s then F x else F0 x) = Function.update G a (F a) := by
        funext x
        by_cases hx : x = a
        · subst hx; simp
        · simp [Function.update_of_ne hx, hG, hx]
      have h2 : G = Function.update G a (F0 a) := by
        funext x
        by_cases hx : x = a
        · subst hx; simp [hG, ha]
        · simp [Function.update_of_ne hx]
      have h3 := hf G F0 a (F a) (F0 a)
      rw [Function.update_eq_self] at h3
      have h4 : f G = f (Function.update G a (F0 a)) := congrArg f h2
      rw [h1]
      linarith
  have := key Finset.univ
  simp only [Finset.mem_univ, if_true] at this
  rw [← this]

private lemma argMaxOn_add_const {R : Type*} (S : Set R) (f : R → ℝ) (c : ℝ) :
    argMaxOn S (fun F => f F + c) = argMaxOn S f := by
  ext F
  simp only [argMaxOn, Set.mem_ofPred_eq, add_le_add_iff_right]

theorem solution {X : Type*} [Fintype X] [DecidableEq X]
    {Y : X → Type*} [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    (h : LinkFunction) (beta : ℝ) (hbeta : 0 < beta)
    (phi : RuleAggregator (Rule X Y)) (hperm : PermutationInvariant phi)
    (hunanimous : Unanimous phi) :
    (∀ V : (x : X) → Y x → ℝ, NonnegativeScore V →
      ∃ MV : PriorityModel (Fin 1) (Rule X Y), IsPriorityModel MV ∧
        PerfectlySeparableModel MV ∧
        (∀ q, zeroResponse h beta phi MV q = srumResponse h beta V q) ∧
        (∀ S : Set (Rule X Y),
          argMaxOn S (fun F => ∑ x, V x (F x)) = argMaxOn S (aggregateUtility MV))) ∧
    (∀ (I : Type) (_ : Fintype I) (M : PriorityModel I (Rule X Y)),
      IsPriorityModel M → IsNormalized M → PerfectlySeparableModel M →
      ∃ VM : (x : X) → Y x → ℝ, NonnegativeScore VM ∧
        (∀ q, zeroResponse h beta phi M q = srumResponse h beta VM q) ∧
        (∀ S : Set (Rule X Y),
          argMaxOn S (fun F => ∑ x, VM x (F x)) = argMaxOn S (aggregateUtility M))) := by
  refine ⟨fun V _ => ?_, fun I _ M hmodel hnorm hsep => ?_⟩
  · -- forward direction: one priority with utility `∑ x, V x (F x)`
    let MV : PriorityModel (Fin 1) (Rule X Y) :=
      { utility := fun _ F => ∑ x, V x (F x), weight := fun _ => 1 }
    have hgap : ∀ (j : Fin 1) (F : Rule X Y) (q : Query X Y),
        gap MV j F q = V q.x q.y - V q.x q.y' := by
      intro j F q
      simp only [gap, project, MV, sum_update]
      ring
    refine ⟨MV, ⟨fun _ => zero_le_one, by simp [MV]⟩,
      fun j q => ⟨_, fun F => hgap j F q⟩, fun q => ?_, fun S => ?_⟩
    · rw [zeroResponse_formula h beta phi MV (fun _ => zero_le_one) q]
      apply formula_eq_srum
      rw [decisiveness_const phi hunanimous MV q (fun _ => V q.x q.y - V q.x q.y')
        (fun j F => hgap j F q)]
      simp [MV]
    · congr 1
      funext F
      simp [aggregateUtility, MV]
  · -- reverse direction: local scores read off at a fixed background rule `F0`
    classical
    let F0 : Rule X Y := fun x => Classical.arbitrary (Y x)
    let U : Rule X Y → ℝ := aggregateUtility M
    choose delta hdelta using hsep
    have hUgap : ∀ (F : Rule X Y) (x : X) (y y' : Y x),
        U (Function.update F x y) - U (Function.update F x y') =
          ∑ j, M.weight j * delta j ⟨x, y, y'⟩ := by
      intro F x y y'
      simp only [U, aggregateUtility]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_sub]
      congr 1
      exact hdelta j ⟨x, y, y'⟩ F
    let VM : (x : X) → Y x → ℝ := fun x y => U (Function.update F0 x y) - U F0 + 1
    refine ⟨VM, ?_, fun q => ?_, fun S => ?_⟩
    · intro x y
      have hlow : -1 ≤ U (Function.update F0 x y) - U F0 := by
        simp only [U, aggregateUtility]
        rw [← Finset.sum_sub_distrib]
        calc (-1 : ℝ) = ∑ j, M.weight j * (-1) := by
              rw [← Finset.sum_mul, hmodel.2]; ring
          _ ≤ ∑ j, (M.weight j * M.utility j (Function.update F0 x y) -
                M.weight j * M.utility j F0) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [← mul_sub]
              exact mul_le_mul_of_nonneg_left
                (abs_le.1 (hnorm j _ _)).1 (hmodel.1 j)
      show 0 ≤ U (Function.update F0 x y) - U F0 + 1
      linarith
    · rw [(lemma_2_2 h beta hbeta phi M hmodel hnorm q).2.2.2.2]
      apply formula_eq_srum
      rw [lemma_A_1 phi hunanimous M hmodel hnorm q (fun j => delta j q)
        (fun j F => hdelta j q F)]
      have := hUgap F0 q.x q.y q.y'
      simp only [VM]
      rw [show (q : Query X Y) = ⟨q.x, q.y, q.y'⟩ from rfl]
      linarith
    · have hobj : (fun F => ∑ x, VM x (F x)) =
          fun F => U F + ((Fintype.card X : ℝ) - U F0) := by
        funext F
        have ht := telescope U (fun F G x y y' => by rw [hUgap, hUgap]) F0 F
        simp only [VM]
        rw [Finset.sum_add_distrib, ht]
        simp
        ring
      rw [hobj, argMaxOn_add_const]
