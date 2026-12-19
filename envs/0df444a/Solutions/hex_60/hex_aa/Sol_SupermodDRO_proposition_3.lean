-- Prove2me | solution 1 for SupermodDRO.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-19T16:44:03.025952+00:00
-- url     : https://prove2.me/submissions/87b26c32-ee22-4370-905a-703d05988cf2

import Mathlib
import Definitions.hex_c2.hex_da.Def_MDPFinance_StructuredModels_Supermodular
import Definitions.hex_32.hex_81.Def_SupermodDRO_secondStageCost
import Definitions.hex_1e.hex_45.Def_SupermodDRO_scenarioWorstCase
import Definitions.hex_af.hex_24.Def_SupermodDRO_ScenarioAssumptions
import Definitions.hex_e7.hex_62.Def_SupermodDRO_algorithm1
import Theorems.hex_e8.hex_bb.Thm_SupermodDRO_g_convex_in_z
import Theorems.hex_03.hex_af.Thm_SupermodDRO_proposition_1
import Theorems.hex_83.hex_a1.Thm_SupermodDRO_proposition_2
import Theorems.hex_ca.hex_00.Thm_SupermodDRO_algorithm1_weights

open MeasureTheory SupermodDRO
open scoped BigOperators ENNReal

namespace SupermodDROProp3

/-! ### Part 1: Basic properties of `ScenarioAssumptions`, `levelMass`, and `EReal` -/

private lemma vec3_eval {α : Type*} (a b c : α) :
    ![a, b, c] 0 = a ∧ ![a, b, c] 1 = b ∧ ![a, b, c] 2 = c := ⟨rfl, rfl, rfl⟩

private lemma strict_of_lt {n : ℕ} {μ δ zl zu : Fin n → ℝ}
    (hsc : ScenarioAssumptions μ δ zl zu) {i : Fin n} (hlt : zl i < zu i) :
    zl i < μ i ∧ μ i < zu i ∧ 0 < δ i := by
  have h1 : zl i ≤ μ i := hsc.ordered.1 i
  have h2 : μ i ≤ zu i := hsc.ordered.2 i
  have h3 : 0 ≤ δ i := hsc.delta_nonneg i
  have hne_l : μ i ≠ zl i := fun heq => by have := (hsc.wlog_mean i (Or.inr heq)).1; linarith
  have hne_u : μ i ≠ zu i := fun heq => by have := (hsc.wlog_mean i (Or.inl heq)).1; linarith
  have hne_d : δ i ≠ 0 := fun heq => by have := hsc.wlog_delta i heq; linarith
  exact ⟨lt_of_le_of_ne h1 hne_l.symm, lt_of_le_of_ne h2 hne_u, lt_of_le_of_ne h3 hne_d.symm⟩

private lemma eq_of_not_lt {n : ℕ} {μ δ zl zu : Fin n → ℝ}
    (hsc : ScenarioAssumptions μ δ zl zu) {i : Fin n} (h : ¬ zl i < zu i) :
    zl i = μ i ∧ μ i = zu i := by
  have h1 : zl i ≤ μ i := hsc.ordered.1 i
  have h2 : μ i ≤ zu i := hsc.ordered.2 i
  have hle : zu i ≤ zl i := le_of_not_gt h
  exact ⟨by linarith, by linarith⟩

private lemma deltaHat_bounds {n : ℕ} {μ δ zl zu : Fin n → ℝ}
    (hsc : ScenarioAssumptions μ δ zl zu) {i : Fin n} (hlt : zl i < zu i) :
    0 < deltaHat (μ i) (δ i) (zl i) (zu i) ∧
      deltaHat (μ i) (δ i) (zl i) (zu i) ≤ δ i ∧
      deltaHat (μ i) (δ i) (zl i) (zu i) ≤
        2 * (zu i - μ i) * (μ i - zl i) / (zu i - zl i) := by
  obtain ⟨hl, hu, hd⟩ := strict_of_lt hsc hlt
  unfold deltaHat
  exact ⟨lt_min hd (by positivity), min_le_left _ _, min_le_right _ _⟩

private lemma levelMass_nonneg {n : ℕ} {μ δ zl zu : Fin n → ℝ}
    (hsc : ScenarioAssumptions μ δ zl zu) (i : Fin n) (j : Fin 3) :
    0 ≤ levelMass (μ i) (δ i) (zl i) (zu i) j := by
  unfold levelMass
  split_ifs with hlt
  · obtain ⟨hl, hu, _⟩ := strict_of_lt hsc hlt
    obtain ⟨hd_pos, _, hd_ub⟩ := deltaHat_bounds hsc hlt
    fin_cases j
    · dsimp; positivity
    · dsimp
      have hden : 0 < 2 * (zu i - μ i) * (μ i - zl i) := by positivity
      have hmul : deltaHat (μ i) (δ i) (zl i) (zu i) * (zu i - zl i) ≤
          2 * (zu i - μ i) * (μ i - zl i) :=
        (le_div_iff₀ (by linarith)).mp hd_ub
      have hdiv : deltaHat (μ i) (δ i) (zl i) (zu i) * (zu i - zl i) /
          (2 * (zu i - μ i) * (μ i - zl i)) ≤ 1 := (div_le_one hden).mpr hmul
      linarith
    · dsimp; positivity
  · fin_cases j <;> norm_num

private lemma levelMass_two_pos_of_lt {n : ℕ} {μ δ zl zu : Fin n → ℝ}
    (hsc : ScenarioAssumptions μ δ zl zu) {i : Fin n} (hlt : zl i < zu i) :
    0 < levelMass (μ i) (δ i) (zl i) (zu i) 2 := by
  obtain ⟨hl, hu, _⟩ := strict_of_lt hsc hlt
  obtain ⟨hd_pos, _, _⟩ := deltaHat_bounds hsc hlt
  unfold levelMass
  rw [if_pos hlt]
  rw [(vec3_eval _ _ _).2.2]
  positivity

private lemma levelMass_sum {n : ℕ} {μ δ zl zu : Fin n → ℝ}
    (hsc : ScenarioAssumptions μ δ zl zu) (i : Fin n) :
    ∑ j : Fin 3, levelMass (μ i) (δ i) (zl i) (zu i) j = 1 := by
  rw [Fin.sum_univ_three]
  unfold levelMass
  split_ifs with hlt
  · obtain ⟨hl, hu, _⟩ := strict_of_lt hsc hlt
    dsimp
    have h1 : μ i - zl i ≠ 0 := by linarith
    have h2 : zu i - μ i ≠ 0 := by linarith
    field_simp; ring
  · have hv := vec3_eval (1 : ℝ) 0 0
    rw [hv.1, hv.2.1, hv.2.2]; norm_num

private lemma levelMass_mean {n : ℕ} {μ δ zl zu : Fin n → ℝ}
    (hsc : ScenarioAssumptions μ δ zl zu) (i : Fin n) :
    ∑ j : Fin 3, levelMass (μ i) (δ i) (zl i) (zu i) j *
      levelValue (μ i) (zl i) (zu i) j = μ i := by
  rw [Fin.sum_univ_three]
  unfold levelMass levelValue
  split_ifs with hlt
  · obtain ⟨hl, hu, _⟩ := strict_of_lt hsc hlt
    dsimp
    have h1 : μ i - zl i ≠ 0 := by linarith
    have h2 : zu i - μ i ≠ 0 := by linarith
    field_simp; ring
  · obtain ⟨h1, _⟩ := eq_of_not_lt hsc hlt
    have hv0 := vec3_eval (1 : ℝ) 0 0
    have hv1 := vec3_eval (zl i) (μ i) (zu i)
    rw [hv0.1, hv0.2.1, hv0.2.2, hv1.1, hv1.2.1, hv1.2.2]; linarith

private lemma levelMass_mad {n : ℕ} {μ δ zl zu : Fin n → ℝ}
    (hsc : ScenarioAssumptions μ δ zl zu) (i : Fin n) :
    ∑ j : Fin 3, levelMass (μ i) (δ i) (zl i) (zu i) j *
      |levelValue (μ i) (zl i) (zu i) j - μ i| ≤ δ i := by
  rw [Fin.sum_univ_three]
  unfold levelMass levelValue
  split_ifs with hlt
  · obtain ⟨hl, hu, _⟩ := strict_of_lt hsc hlt
    obtain ⟨_, hd_le, _⟩ := deltaHat_bounds hsc hlt
    dsimp
    have h1 : |zl i - μ i| = μ i - zl i := by rw [abs_of_neg (by linarith)]; ring
    have h2 : |zu i - μ i| = zu i - μ i := abs_of_pos (by linarith)
    rw [h1, h2, sub_self, abs_zero, mul_zero, add_zero]
    have hne1 : μ i - zl i ≠ 0 := by linarith
    have hne2 : zu i - μ i ≠ 0 := by linarith
    have hcalc : deltaHat (μ i) (δ i) (zl i) (zu i) / (2 * (μ i - zl i)) * (μ i - zl i) +
        deltaHat (μ i) (δ i) (zl i) (zu i) / (2 * (zu i - μ i)) * (zu i - μ i) =
        deltaHat (μ i) (δ i) (zl i) (zu i) := by field_simp; ring
    linarith
  · obtain ⟨h1, _⟩ := eq_of_not_lt hsc hlt
    have hv0 := vec3_eval (1 : ℝ) 0 0
    have hv1 := vec3_eval (zl i) (μ i) (zu i)
    rw [hv0.1, hv0.2.1, hv0.2.2, hv1.1, hv1.2.1, hv1.2.2, h1, sub_self, abs_zero]
    have hd : 0 ≤ δ i := hsc.delta_nonneg i
    linarith

private lemma ereal_coe_toENNReal (r : ℝ) : (r : EReal).toENNReal = ENNReal.ofReal r := by
  by_cases h : 0 ≤ r
  · lift r to NNReal using h
    simp
  · have hlt : r < 0 := lt_of_not_ge h
    rw [ENNReal.ofReal_of_nonpos (le_of_lt hlt)]
    exact EReal.toENNReal_of_nonpos (EReal.coe_nonpos.mpr (le_of_lt hlt))

private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma ereal_mul_ne_bot_of_nonneg {a : ℝ} (ha : 0 ≤ a) {x : EReal} (hx : x ≠ ⊥) :
    (a : EReal) * x ≠ ⊥ := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · simp
  · induction x using EReal.rec with
    | bot => exact False.elim (hx rfl)
    | top => rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr hpos)]; exact top_ne_bot
    | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _

private lemma ereal_add_ne_bot {x y : EReal} (hx : x ≠ ⊥) (hy : y ≠ ⊥) : x + y ≠ ⊥ := by
  induction x using EReal.rec with
  | bot => exact False.elim (hx rfl)
  | top => rw [EReal.top_add_of_ne_bot hy]; exact top_ne_bot
  | coe r =>
    induction y using EReal.rec with
    | bot => exact False.elim (hy rfl)
    | top => rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot r)]; exact top_ne_bot
    | coe s => rw [← EReal.coe_add]; exact EReal.coe_ne_bot _

private lemma ereal_sum_ne_bot {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ereal_add_ne_bot (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma ereal_add_mul_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {x : EReal} (hx : x ≠ ⊥) :
    ((a + b : ℝ) : EReal) * x = (a : EReal) * x + (b : EReal) * x := by
  induction x using EReal.rec with
  | bot => exact False.elim (hx rfl)
  | top =>
    rcases eq_or_lt_of_le ha with rfl | hap
    · simp
    · rcases eq_or_lt_of_le hb with rfl | hbp
      · simp
      · rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr hap),
          EReal.mul_top_of_pos (EReal.coe_pos.mpr hbp),
          EReal.mul_top_of_pos (EReal.coe_pos.mpr (by linarith))]
        rfl
  | coe r =>
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, add_mul]

private lemma ereal_sum_mul_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {x : EReal} (hx : x ≠ ⊥) :
    ((∑ i ∈ s, f i : ℝ) : EReal) * x = ∑ i ∈ s, (f i : EReal) * x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ereal_add_mul_of_nonneg (hf a (Finset.mem_insert_self a s))
        (Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)) hx,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-! ### Part 2: Algorithm 1 exact level marginals and monotonicity -/

private lemma exists_min_fin {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) :
    ∃ r : Fin n, v r = ⨅ i, v i := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨r, _, hr⟩ := Finset.exists_min_image Finset.univ v hne
  refine ⟨r, le_antisymm ?_ ?_⟩
  · exact le_ciInf fun i => hr i (Finset.mem_univ i)
  · exact ciInf_le (Set.finite_range v).bddBelow r

private lemma levelUp_ge (j : Fin 3) : j ≤ levelUp j := by
  fin_cases j <;> decide

private lemma algorithm1State_level_mono {n : ℕ} (μ δ zl zu : Fin n → ℝ) :
    Monotone (fun t => (algorithm1State μ δ zl zu t).1) := by
  refine monotone_nat_of_le_succ fun t => ?_
  intro i
  change (algorithm1State μ δ zl zu t).1 i ≤
    (algorithm1Step μ δ zl zu (algorithm1State μ δ zl zu t)).1 i
  unfold algorithm1Step
  dsimp only
  split_ifs with h
  · dsimp only
    by_cases hi : i = Fin.find _ h
    · subst hi; rw [Function.update_self]; exact levelUp_ge _
    · rw [Function.update_of_ne hi]
  · exact le_rfl

private noncomputable def remMass {n : ℕ} (μ δ zl zu : Fin n → ℝ) (i : Fin n) (j : Fin 3) : ℝ :=
  if j = 0 then levelMass (μ i) (δ i) (zl i) (zu i) 1 + levelMass (μ i) (δ i) (zl i) (zu i) 2
  else if j = 1 then levelMass (μ i) (δ i) (zl i) (zu i) 2
  else 0

private lemma remMass_nonneg {n : ℕ} {μ δ zl zu : Fin n → ℝ}
    (hsc : ScenarioAssumptions μ δ zl zu) (i : Fin n) (j : Fin 3) :
    0 ≤ remMass μ δ zl zu i j := by
  unfold remMass
  split_ifs
  · exact add_nonneg (levelMass_nonneg hsc i 1) (levelMass_nonneg hsc i 2)
  · exact levelMass_nonneg hsc i 2
  · exact le_rfl

private noncomputable def stepWeight {n : ℕ} (μ δ zl zu : Fin n → ℝ) (s : ℕ) : ℝ :=
  ⨅ i, (algorithm1State μ δ zl zu s).2 i

private noncomputable def accWeight {n : ℕ} (μ δ zl zu : Fin n → ℝ)
    (t : ℕ) (i : Fin n) (j : Fin 3) : ℝ :=
  ∑ s ∈ (Finset.range t).filter (fun s => (algorithm1State μ δ zl zu s).1 i = j),
    stepWeight μ δ zl zu s

private noncomputable def cumWeight {n : ℕ} (μ δ zl zu : Fin n → ℝ) (t : ℕ) : ℝ :=
  ∑ s ∈ Finset.range t, stepWeight μ δ zl zu s

private lemma accWeight_succ {n : ℕ} (μ δ zl zu : Fin n → ℝ) (t : ℕ) (i : Fin n) (j : Fin 3) :
    accWeight μ δ zl zu (t + 1) i j =
      accWeight μ δ zl zu t i j +
        if (algorithm1State μ δ zl zu t).1 i = j then stepWeight μ δ zl zu t else 0 := by
  unfold accWeight
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.sum_insert (by simp)]
    ring
  · ring

private lemma algorithm1_invariant {n : ℕ} {μ δ zl zu : Fin n → ℝ}
    (hsc : ScenarioAssumptions μ δ zl zu) (hn : 0 < n) :
    ∀ t ≤ 2 * n,
      (∀ i, 0 ≤ (algorithm1State μ δ zl zu t).2 i) ∧
      ((∀ i, (algorithm1State μ δ zl zu t).2 i +
          remMass μ δ zl zu i ((algorithm1State μ δ zl zu t).1 i) =
          1 - cumWeight μ δ zl zu t) ∧
        ∑ i : Fin n, ((algorithm1State μ δ zl zu t).1 i : ℕ) = t ∧
        (∀ i j, j < (algorithm1State μ δ zl zu t).1 i →
          accWeight μ δ zl zu t i j = levelMass (μ i) (δ i) (zl i) (zu i) j) ∧
        (∀ i, accWeight μ δ zl zu t i ((algorithm1State μ δ zl zu t).1 i) +
          (algorithm1State μ δ zl zu t).2 i =
          levelMass (μ i) (δ i) (zl i) (zu i) ((algorithm1State μ δ zl zu t).1 i)) ∧
        (∀ i j, (algorithm1State μ δ zl zu t).1 i < j →
          accWeight μ δ zl zu t i j = 0) ∨
       (cumWeight μ δ zl zu t = 1 ∧
        (∃ i0, zl i0 = zu i0 ∧ (algorithm1State μ δ zl zu t).2 i0 = 0) ∧
        ∀ i j, accWeight μ δ zl zu t i j = levelMass (μ i) (δ i) (zl i) (zu i) j)) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨fun i => levelMass_nonneg hsc i 0, Or.inl ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · intro i
      simp only [algorithm1State, remMass, if_true, cumWeight, Finset.range_zero, Finset.sum_empty,
        sub_zero]
      have hs := levelMass_sum hsc i
      rw [Fin.sum_univ_three] at hs
      linarith
    · simp [algorithm1State]
    · intro i j hj
      simp only [algorithm1State] at hj
      exact False.elim (Fin.not_lt_zero j hj)
    · intro i
      unfold accWeight
      rw [Finset.range_zero, Finset.sum_filter, Finset.sum_empty, zero_add]
      rfl
    · intro i j _
      unfold accWeight
      rw [Finset.range_zero, Finset.sum_filter, Finset.sum_empty]
  | succ t ih =>
    intro ht
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨hq_nn, hphase⟩ := ih (Nat.le_of_succ_le ht)
    set S := algorithm1State μ δ zl zu t
    set p := stepWeight μ δ zl zu t
    have hex : ∃ i, S.2 i = ⨅ a, S.2 a := exists_min_fin hn S.2
    set r := Fin.find (fun i => S.2 i = ⨅ a, S.2 a) hex
    have hr_eq : S.2 r = p := Fin.find_spec hex
    have hp_le : ∀ i, p ≤ S.2 i := fun i => ciInf_le (Set.finite_range S.2).bddBelow i
    have hp_nn : 0 ≤ p := le_ciInf fun i => hq_nn i
    have hstep_eq : algorithm1State μ δ zl zu (t + 1) =
        (Function.update S.1 r (levelUp (S.1 r)),
          Function.update (fun i => S.2 i - p) r
            (levelMass (μ r) (δ r) (zl r) (zu r) (levelUp (S.1 r)))) := by
      change algorithm1Step μ δ zl zu S = _
      unfold algorithm1Step
      dsimp only
      rw [dif_pos hex]
      rfl
    have hq'_nn : ∀ i, 0 ≤ (algorithm1State μ δ zl zu (t + 1)).2 i := by
      intro i
      rw [hstep_eq]; dsimp only
      by_cases hi : i = r
      · subst hi; rw [Function.update_self]; exact levelMass_nonneg hsc r _
      · rw [Function.update_of_ne hi]; linarith [hp_le i]
    have hcum_succ : cumWeight μ δ zl zu (t + 1) = cumWeight μ δ zl zu t + p := by
      unfold cumWeight
      rw [Finset.sum_range_succ]
    refine ⟨hq'_nn, ?_⟩
    rcases hphase with ⟨hbal, hsumL, hlt_acc, heq_acc, hgt_acc⟩ | ⟨hcum1, ⟨i0, hi0_eq, hi0_q0⟩, hall_acc⟩
    · -- Active phase
      by_cases hr2 : S.1 r = 2
      · -- Transition to Exhausted phase
        right
        have hrem_r : remMass μ δ zl zu r (S.1 r) = 0 := by simp [remMass, hr2]
        have hp_val : p = 1 - cumWeight μ δ zl zu t := by
          have := hbal r; rw [hr_eq, hrem_r, add_zero] at this; exact this
        have hcum1' : cumWeight μ δ zl zu (t + 1) = 1 := by linarith [hcum_succ, hp_val]
        have hall_rem0 : ∀ i, remMass μ δ zl zu i (S.1 i) = 0 ∧ S.2 i = p := by
          intro i
          have hbi := hbal i
          have hri := remMass_nonneg hsc i (S.1 i)
          have hle := hp_le i
          exact ⟨by linarith, by linarith⟩
        have hex_i0 : ∃ i0, zl i0 = zu i0 ∧ (algorithm1State μ δ zl zu (t + 1)).2 i0 = 0 := by
          have hex_lt2 : ∃ i0 : Fin n, (S.1 i0 : ℕ) < 2 := by
            by_contra hall
            push Not at hall
            have hge : 2 * n ≤ ∑ i : Fin n, (S.1 i : ℕ) := by
              calc 2 * n = ∑ _i : Fin n, 2 := by simp [mul_comm]
                _ ≤ ∑ i : Fin n, (S.1 i : ℕ) := Finset.sum_le_sum fun i _ => hall i
            omega
          rcases hex_lt2 with ⟨i0, hi0_lt⟩
          have hi0_ne_r : i0 ≠ r := by
            intro heq; subst heq; rw [hr2] at hi0_lt; omega
          have hrem0 := (hall_rem0 i0).1
          have hm2_zero : levelMass (μ i0) (δ i0) (zl i0) (zu i0) 2 = 0 := by
            unfold remMass at hrem0
            have hnn1 := levelMass_nonneg hsc i0 1
            have hnn2 := levelMass_nonneg hsc i0 2
            generalize hL : S.1 i0 = j at hi0_lt hrem0
            fin_cases j
            · simp at hrem0; linarith
            · simp at hrem0; exact hrem0
            · simp at hi0_lt
          have hnotlt : ¬ zl i0 < zu i0 := fun hlt =>
            ne_of_gt (levelMass_two_pos_of_lt hsc hlt) hm2_zero
          obtain ⟨h1, h2⟩ := eq_of_not_lt hsc hnotlt
          refine ⟨i0, by linarith, ?_⟩
          rw [hstep_eq]; dsimp only
          rw [Function.update_of_ne hi0_ne_r, (hall_rem0 i0).2, sub_self]
        refine ⟨hcum1', hex_i0, ?_⟩
        intro i j
        rw [accWeight_succ]
        rcases lt_trichotomy j (S.1 i) with hj_lt | rfl | hj_gt
        · rw [if_neg (ne_of_gt hj_lt), add_zero]
          exact hlt_acc i j hj_lt
        · rw [if_pos rfl, show stepWeight μ δ zl zu t = p from rfl, ← (hall_rem0 i).2]
          exact heq_acc i
        · rw [if_neg (ne_of_lt hj_gt), add_zero, hgt_acc i j hj_gt]
          have hrem0 := (hall_rem0 i).1
          have hnn1 := levelMass_nonneg hsc i 1
          have hnn2 := levelMass_nonneg hsc i 2
          unfold remMass at hrem0
          generalize hL : S.1 i = L at hj_gt hrem0
          fin_cases L <;> fin_cases j <;> simp at hj_gt hrem0 ⊢ <;> linarith
      · -- Stay in Active phase (S.1 r < 2)
        left
        have hr_up_val : (levelUp (S.1 r) : ℕ) = (S.1 r : ℕ) + 1 := by
          generalize hL : S.1 r = L at hr2
          fin_cases L <;> simp [levelUp] at hr2 ⊢
        have hrem_step : levelMass (μ r) (δ r) (zl r) (zu r) (levelUp (S.1 r)) +
            remMass μ δ zl zu r (levelUp (S.1 r)) = remMass μ δ zl zu r (S.1 r) := by
          generalize hL : S.1 r = L at hr2
          fin_cases L <;> simp [levelUp, remMass] at hr2 ⊢
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro i
          rw [hstep_eq]; dsimp only
          by_cases hi : i = r
          · subst hi; rw [Function.update_self, Function.update_self, hrem_step]
            have := hbal r; rw [hr_eq] at this; linarith [hcum_succ]
          · rw [Function.update_of_ne hi, Function.update_of_ne hi]
            linarith [hbal i, hcum_succ]
        · rw [hstep_eq]; dsimp only
          have hsplit := Finset.add_sum_erase Finset.univ
            (fun i : Fin n => ((Function.update S.1 r (levelUp (S.1 r)) i) : ℕ)) (Finset.mem_univ r)
          have hsplit0 := Finset.add_sum_erase Finset.univ
            (fun i : Fin n => (S.1 i : ℕ)) (Finset.mem_univ r)
          have herase : ∑ i ∈ Finset.univ.erase r,
                ((Function.update S.1 r (levelUp (S.1 r)) i) : ℕ) =
              ∑ i ∈ Finset.univ.erase r, (S.1 i : ℕ) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          rw [← hsplit, Function.update_self, herase, hr_up_val]
          omega
        · intro i j hj
          rw [hstep_eq] at hj; dsimp only at hj
          rw [accWeight_succ]
          by_cases hi : i = r
          · subst hi; rw [Function.update_self] at hj
            have hle : j ≤ S.1 r := by
              have : (j : ℕ) < (levelUp (S.1 r) : ℕ) := hj
              rw [hr_up_val] at this
              exact Fin.le_iff_val_le_val.mpr (by omega)
            rcases lt_or_eq_of_le hle with hj_lt | rfl
            · rw [if_neg (ne_of_gt hj_lt), add_zero]
              exact hlt_acc r j hj_lt
            · rw [if_pos rfl, show stepWeight μ δ zl zu t = p from rfl, ← hr_eq]
              exact heq_acc r
          · rw [Function.update_of_ne hi] at hj
            rw [if_neg (ne_of_gt hj), add_zero]
            exact hlt_acc i j hj
        · intro i
          rw [hstep_eq]; dsimp only
          rw [accWeight_succ]
          by_cases hi : i = r
          · subst hi; rw [Function.update_self, Function.update_self]
            have hlt_r : S.1 r < levelUp (S.1 r) :=
              Fin.lt_def.mpr (by omega)
            rw [if_neg (ne_of_lt hlt_r), add_zero, hgt_acc r _ hlt_r, zero_add]
          · rw [Function.update_of_ne hi, Function.update_of_ne hi, if_pos rfl,
              show stepWeight μ δ zl zu t = p from rfl]
            linarith [heq_acc i]
        · intro i j hj
          rw [hstep_eq] at hj; dsimp only at hj
          rw [accWeight_succ]
          by_cases hi : i = r
          · subst hi; rw [Function.update_self] at hj
            have hlt_r : S.1 r < j := lt_of_le_of_lt (levelUp_ge _) hj
            rw [if_neg (ne_of_lt hlt_r), add_zero]
            exact hgt_acc r j hlt_r
          · rw [Function.update_of_ne hi] at hj
            rw [if_neg (ne_of_lt hj), add_zero]
            exact hgt_acc i j hj
    · -- Exhausted phase
      right
      have hp0 : p = 0 := le_antisymm (by rw [← hi0_q0]; exact hp_le i0) hp_nn
      refine ⟨by linarith [hcum_succ, hp0], ?_, ?_⟩
      · refine ⟨i0, hi0_eq, ?_⟩
        rw [hstep_eq]; dsimp only
        by_cases hri : i0 = r
        · subst hri; rw [Function.update_self]
          have hnotlt : ¬ zl r < zu r := not_lt.mpr (le_of_eq hi0_eq.symm)
          unfold levelMass; rw [if_neg hnotlt]
          generalize S.1 r = L; fin_cases L <;> simp [levelUp]
        · rw [Function.update_of_ne hri, hi0_q0, hp0, sub_zero]
      · intro i j
        rw [accWeight_succ, show stepWeight μ δ zl zu t = p from rfl, hp0]
        simp [hall_acc i j]

private lemma algorithm1_level_marginals {n : ℕ} {μ δ zl zu : Fin n → ℝ}
    (hsc : ScenarioAssumptions μ δ zl zu) (hn : 0 < n) (i : Fin n) (j : Fin 3) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * n + 1) =>
      (algorithm1State μ δ zl zu k).1 i = j), algorithm1Weight μ δ zl zu k =
      levelMass (μ i) (δ i) (zl i) (zu i) j := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hconv :
      ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * n + 1) =>
        (algorithm1State μ δ zl zu k).1 i = j), algorithm1Weight μ δ zl zu k =
      accWeight μ δ zl zu (2 * n + 1) i j := by
    unfold accWeight algorithm1Weight stepWeight
    rw [Finset.sum_filter, Finset.sum_filter, ← Fin.sum_univ_eq_sum_range]
  rw [hconv, accWeight_succ]
  obtain ⟨hq_nn, hphase⟩ := algorithm1_invariant hsc hn (2 * n) le_rfl
  set S := algorithm1State μ δ zl zu (2 * n)
  set p := stepWeight μ δ zl zu (2 * n)
  have hp_le : ∀ a, p ≤ S.2 a := fun a => ciInf_le (Set.finite_range S.2).bddBelow a
  have hp_nn : 0 ≤ p := le_ciInf fun a => hq_nn a
  rcases hphase with ⟨hbal, hsumL, hlt_acc, heq_acc, _⟩ | ⟨_, ⟨i0, _, hi0_q0⟩, hall_acc⟩
  · have hall2 : ∀ a : Fin n, S.1 a = 2 := by
      intro a
      by_contra hne
      have ha_le : (S.1 a : ℕ) ≤ 1 := by have := (S.1 a).isLt; omega
      have hsum_lt : ∑ b : Fin n, (S.1 b : ℕ) < 2 * n := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun b : Fin n => (S.1 b : ℕ)) (Finset.mem_univ a)
        have hrest : ∑ b ∈ Finset.univ.erase a, (S.1 b : ℕ) ≤ 2 * (n - 1) := by
          calc ∑ b ∈ Finset.univ.erase a, (S.1 b : ℕ)
              ≤ ∑ _b ∈ Finset.univ.erase a, 2 := Finset.sum_le_sum fun b _ => by have := (S.1 b).isLt; omega
            _ = (Finset.univ.erase a).card * 2 := by simp
            _ = (n - 1) * 2 := by simp
            _ = 2 * (n - 1) := mul_comm _ _
        omega
      omega
    have hq_const : ∀ a : Fin n, S.2 a = 1 - cumWeight μ δ zl zu (2 * n) := by
      intro a
      have := hbal a
      rw [hall2 a] at this
      simp [remMass] at this
      exact this
    have hp_eq : p = S.2 i := by
      dsimp [p, stepWeight]
      rw [hq_const i]
      apply le_antisymm
      · exact (hq_const i) ▸ ciInf_le (Set.finite_range S.2).bddBelow i
      · exact le_ciInf fun a => by rw [hq_const a]
    have hLi : S.1 i = 2 := hall2 i
    by_cases hj2 : j = 2
    · subst hj2
      rw [if_pos hLi, hp_eq, ← hLi]
      exact heq_acc i
    · have hj_lt : j < S.1 i := by
        rw [hLi]; have := j.isLt; exact Fin.lt_def.mpr (by omega)
      rw [if_neg (ne_of_gt hj_lt), add_zero]
      exact hlt_acc i j hj_lt
  · have hp0 : p = 0 := le_antisymm (by rw [← hi0_q0]; exact hp_le i0) hp_nn
    rw [hp0]
    simp [hall_acc i j]

/-! ### Part 3: Lower bound via the Algorithm 1 measure -/

private noncomputable def algMeasure {n : ℕ} (μ δ zl zu : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  ∑ k : Fin (2 * n + 1),
    ENNReal.ofReal (algorithm1Weight μ δ zl zu k) • Measure.dirac (algorithm1Point μ δ zl zu k)

private lemma algMeasure_lower_bound {l m r n : ℕ} (W : Matrix (Fin r) (Fin l) ℝ)
    (U : Matrix (Fin r) (Fin m) ℝ) (V : Matrix (Fin r) (Fin n) ℝ) (v0 : Fin r → ℝ)
    (b : Fin m → ℝ) (x : Fin l → ℝ) {μ δ zl zu : Fin n → ℝ}
    (hsc : ScenarioAssumptions μ δ zl zu) (hn : 0 < n)
    (hbot : ∀ z, secondStageCost W U V v0 b x z ≠ ⊥) :
    ∑ k, ((algorithm1Weight μ δ zl zu k : ℝ) : EReal) *
        secondStageCost W U V v0 b x (algorithm1Point μ δ zl zu k) ≤
      scenarioWorstCase (secondStageCost W U V v0 b x) μ δ zl zu := by
  obtain ⟨hw_bounds, hw_sum⟩ := SupermodDRO.algorithm1_weights μ δ zl zu hsc hn
  have hw_nn : ∀ k, 0 ≤ algorithm1Weight μ δ zl zu k := fun k => (hw_bounds k).1
  have hmem_Icc : ∀ k, algorithm1Point μ δ zl zu k ∈ Set.Icc zl zu := by
    intro k
    constructor <;> intro i <;>
    · dsimp [algorithm1Point, levelValue]
      generalize (algorithm1State μ δ zl zu k).1 i = j
      fin_cases j
      · first | exact le_rfl | exact le_trans (hsc.ordered.1 i) (hsc.ordered.2 i)
      · first | exact hsc.ordered.1 i | exact hsc.ordered.2 i
      · first | exact le_trans (hsc.ordered.1 i) (hsc.ordered.2 i) | exact le_rfl
  have happly : ∀ {s : Set (Fin n → ℝ)}, MeasurableSet s →
      algMeasure μ δ zl zu s =
        ∑ k, ENNReal.ofReal (algorithm1Weight μ δ zl zu k) *
          s.indicator 1 (algorithm1Point μ δ zl zu k) := by
    intro s hs
    unfold algMeasure
    rw [Measure.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  have hprob : IsProbabilityMeasure (algMeasure μ δ zl zu) := by
    constructor
    rw [happly MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hw_nn k), hw_sum, ENNReal.ofReal_one]
  have hint_fn : ∀ (f : (Fin n → ℝ) → ℝ), Measurable f →
      ∫ z, f z ∂(algMeasure μ δ zl zu) =
        ∑ k, algorithm1Weight μ δ zl zu k * f (algorithm1Point μ δ zl zu k) := by
    intro f hf
    unfold algMeasure
    have hint : ∀ k ∈ (Finset.univ : Finset (Fin (2 * n + 1))),
        Integrable f (ENNReal.ofReal (algorithm1Weight μ δ zl zu k) •
          Measure.dirac (algorithm1Point μ δ zl zu k)) := by
      intro k _
      have : IsFiniteMeasure (ENNReal.ofReal (algorithm1Weight μ δ zl zu k) •
          Measure.dirac (algorithm1Point μ δ zl zu k)) := ⟨by simp [ENNReal.ofReal_lt_top]⟩
      exact Integrable.smul_measure (integrable_dirac (by simp)) (by simp)
    rw [integral_finsetSum_measure hint]
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw_nn k),
      integral_dirac' _ _ hf.stronglyMeasurable, smul_eq_mul]
  have hmem_scen : algMeasure μ δ zl zu ∈ scenarioSet μ δ zl zu := by
    refine ⟨hprob, ?_, ?_, ?_⟩
    · rw [happly measurableSet_Icc]
      have h1 : ∀ k, (Set.Icc zl zu).indicator (1 : (Fin n → ℝ) → ℝ≥0∞)
          (algorithm1Point μ δ zl zu k) = 1 := fun k => Set.indicator_of_mem (hmem_Icc k) _
      simp_rw [h1, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hw_nn k), hw_sum, ENNReal.ofReal_one]
    · intro i
      rw [hint_fn (fun z => z i) (continuous_apply i).measurable]
      have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := (Finset.univ : Finset (Fin 3)))
        (g := fun k : Fin (2 * n + 1) => (algorithm1State μ δ zl zu k).1 i)
        (fun _ _ => Finset.mem_univ _)
        (f := fun k => algorithm1Weight μ δ zl zu k * algorithm1Point μ δ zl zu k i)
      rw [← hpart]
      have hrew : ∀ j : Fin 3,
          ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * n + 1) =>
              (algorithm1State μ δ zl zu k).1 i = j),
            algorithm1Weight μ δ zl zu k * algorithm1Point μ δ zl zu k i =
          levelMass (μ i) (δ i) (zl i) (zu i) j * levelValue (μ i) (zl i) (zu i) j := by
        intro j
        rw [← algorithm1_level_marginals hsc hn i j, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k hk
        simp [algorithm1Point, (Finset.mem_filter.mp hk).2]
      simp_rw [hrew]
      exact levelMass_mean hsc i
    · intro i
      rw [hint_fn (fun z => |z i - μ i|)
        (((continuous_apply i).sub continuous_const).abs).measurable]
      have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := (Finset.univ : Finset (Fin 3)))
        (g := fun k : Fin (2 * n + 1) => (algorithm1State μ δ zl zu k).1 i)
        (fun _ _ => Finset.mem_univ _)
        (f := fun k => algorithm1Weight μ δ zl zu k * |algorithm1Point μ δ zl zu k i - μ i|)
      rw [← hpart]
      have hrew : ∀ j : Fin 3,
          ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * n + 1) =>
              (algorithm1State μ δ zl zu k).1 i = j),
            algorithm1Weight μ δ zl zu k * |algorithm1Point μ δ zl zu k i - μ i| =
          levelMass (μ i) (δ i) (zl i) (zu i) j * |levelValue (μ i) (zl i) (zu i) j - μ i| := by
        intro j
        rw [← algorithm1_level_marginals hsc hn i j, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k hk
        simp [algorithm1Point, (Finset.mem_filter.mp hk).2]
      simp_rw [hrew]
      exact levelMass_mad hsc i
  have hexp_alg : DupacovaWets.Consistency.expect (algMeasure μ δ zl zu)
      (secondStageCost W U V v0 b x) =
      ∑ k, ((algorithm1Weight μ δ zl zu k : ℝ) : EReal) *
        secondStageCost W U V v0 b x (algorithm1Point μ δ zl zu k) := by
    set g := secondStageCost W U V v0 b x
    have hlint : ∀ h : (Fin n → ℝ) → ℝ≥0∞,
        ∫⁻ z, h z ∂(algMeasure μ δ zl zu) =
          ∑ k, ENNReal.ofReal (algorithm1Weight μ δ zl zu k) * h (algorithm1Point μ δ zl zu k) := by
      intro h
      unfold algMeasure
      rw [lintegral_finsetSum_measure]
      apply Finset.sum_congr rfl
      intro k _
      rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    unfold DupacovaWets.Consistency.expect
    rw [hlint, hlint]
    by_cases hinf : ∃ k, 0 < algorithm1Weight μ δ zl zu k ∧ g (algorithm1Point μ δ zl zu k) = ⊤
    · rcases hinf with ⟨k0, hk0, hg0⟩
      have hsum_top : ∑ k, ENNReal.ofReal (algorithm1Weight μ δ zl zu k) *
          (g (algorithm1Point μ δ zl zu k)).toENNReal = ∞ := by
        rw [ENNReal.sum_eq_top]
        refine ⟨k0, Finset.mem_univ k0, ?_⟩
        rw [hg0, EReal.toENNReal_top, ENNReal.mul_top]
        exact (ENNReal.ofReal_pos.mpr hk0).ne'
      rw [if_pos hsum_top]
      symm
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun k => ((algorithm1Weight μ δ zl zu k : ℝ) : EReal) * g (algorithm1Point μ δ zl zu k))
        (Finset.mem_univ k0)
      rw [← hsplit, hg0, EReal.mul_top_of_pos (EReal.coe_pos.mpr hk0),
        EReal.top_add_of_ne_bot (ereal_sum_ne_bot _ _ fun k _ =>
          ereal_mul_ne_bot_of_nonneg (hw_nn k) (hbot _))]
    · push Not at hinf
      have hpos : ∀ k, ENNReal.ofReal (algorithm1Weight μ δ zl zu k) *
            (g (algorithm1Point μ δ zl zu k)).toENNReal =
          ENNReal.ofReal (algorithm1Weight μ δ zl zu k *
            max (g (algorithm1Point μ δ zl zu k)).toReal 0) := by
        intro k
        rcases eq_or_lt_of_le (hw_nn k) with h0 | hp
        · rw [← h0]; simp
        · set r := (g (algorithm1Point μ δ zl zu k)).toReal
          have heq : (r : EReal) = g (algorithm1Point μ δ zl zu k) := EReal.coe_toReal (hinf k hp) (hbot _)
          rw [← heq, ereal_coe_toENNReal, ← ENNReal.ofReal_mul (hw_nn k)]
          by_cases hr : 0 ≤ r
          · rw [max_eq_left hr]
          · rw [max_eq_right (le_of_not_ge hr), mul_zero,
              ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (hw_nn k) (le_of_not_ge hr)),
              ENNReal.ofReal_zero]
      have hneg : ∀ k, ENNReal.ofReal (algorithm1Weight μ δ zl zu k) *
            (-g (algorithm1Point μ δ zl zu k)).toENNReal =
          ENNReal.ofReal (algorithm1Weight μ δ zl zu k *
            max (-(g (algorithm1Point μ δ zl zu k)).toReal) 0) := by
        intro k
        rcases eq_or_lt_of_le (hw_nn k) with h0 | hp
        · rw [← h0]; simp
        · set r := (g (algorithm1Point μ δ zl zu k)).toReal
          have heq : (r : EReal) = g (algorithm1Point μ δ zl zu k) := EReal.coe_toReal (hinf k hp) (hbot _)
          rw [← heq, ← EReal.coe_neg, ereal_coe_toENNReal, ← ENNReal.ofReal_mul (hw_nn k)]
          by_cases hr : 0 ≤ -r
          · rw [max_eq_left hr]
          · rw [max_eq_right (le_of_not_ge hr), mul_zero,
              ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (hw_nn k) (le_of_not_ge hr)),
              ENNReal.ofReal_zero]
      simp_rw [hpos, hneg]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (hw_nn k) (le_max_right _ _)),
        ← ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (hw_nn k) (le_max_right _ _)),
        if_neg ENNReal.ofReal_ne_top, EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal]
      have hnn1 : 0 ≤ ∑ k, algorithm1Weight μ δ zl zu k *
          max (g (algorithm1Point μ δ zl zu k)).toReal 0 :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hw_nn k) (le_max_right _ _)
      have hnn2 : 0 ≤ ∑ k, algorithm1Weight μ δ zl zu k *
          max (-(g (algorithm1Point μ δ zl zu k)).toReal) 0 :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hw_nn k) (le_max_right _ _)
      rw [max_eq_left hnn1, max_eq_left hnn2, ← EReal.coe_sub]
      have hreal :
          (∑ k, algorithm1Weight μ δ zl zu k * max (g (algorithm1Point μ δ zl zu k)).toReal 0) -
            (∑ k, algorithm1Weight μ δ zl zu k * max (-(g (algorithm1Point μ δ zl zu k)).toReal) 0) =
          ∑ k, algorithm1Weight μ δ zl zu k * (g (algorithm1Point μ δ zl zu k)).toReal := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k _
        rw [← mul_sub]; congr 1
        by_cases h0 : 0 ≤ (g (algorithm1Point μ δ zl zu k)).toReal
        · rw [max_eq_left h0, max_eq_right (by linarith), sub_zero]
        · rw [max_eq_right (le_of_not_ge h0), max_eq_left (by linarith)]; ring
      rw [hreal, ereal_coe_sum]
      apply Finset.sum_congr rfl
      intro k _
      rcases eq_or_lt_of_le (hw_nn k) with h0 | hp
      · rw [← h0]; simp
      · rw [EReal.coe_mul, EReal.coe_toReal (hinf k hp) (hbot _)]
  rw [← hexp_alg]
  exact le_iSup₂_of_le (algMeasure μ δ zl zu) hmem_scen le_rfl

/-! ### Part 4: Uniqueness of chain-supported couplings -/

private lemma exists_min_of_chain {α : Type*} [PartialOrder α] (S : Finset α)
    (hne : S.Nonempty) (hchain : ∀ a ∈ S, ∀ b ∈ S, a ≤ b ∨ b ≤ a) :
    ∃ m ∈ S, ∀ a ∈ S, m ≤ a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hne
  | insert x s hx ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm_mem, hm_min⟩ := ih hs fun a ha b hb =>
        hchain a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
      rcases hchain x (Finset.mem_insert_self x s) m (Finset.mem_insert_of_mem hm_mem) with hxm | hmx
      · refine ⟨x, Finset.mem_insert_self x s, fun a ha => ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | has
        · exact le_rfl
        · exact le_trans hxm (hm_min a has)
      · refine ⟨m, Finset.mem_insert_of_mem hm_mem, fun a ha => ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | has
        · exact hmx
        · exact hm_min a has
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨x, Finset.mem_singleton_self x, fun a ha => by rw [Finset.mem_singleton.mp ha]⟩

private lemma exists_max_of_chain {α : Type*} [PartialOrder α] (S : Finset α)
    (hne : S.Nonempty) (hchain : ∀ a ∈ S, ∀ b ∈ S, a ≤ b ∨ b ≤ a) :
    ∃ m ∈ S, ∀ a ∈ S, a ≤ m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hne
  | insert x s hx ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm_mem, hm_max⟩ := ih hs fun a ha b hb =>
        hchain a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
      rcases hchain x (Finset.mem_insert_self x s) m (Finset.mem_insert_of_mem hm_mem) with hxm | hmx
      · refine ⟨m, Finset.mem_insert_of_mem hm_mem, fun a ha => ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | has
        · exact hxm
        · exact hm_max a has
      · refine ⟨x, Finset.mem_insert_self x s, fun a ha => ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | has
        · exact le_rfl
        · exact le_trans (hm_max a has) hmx
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨x, Finset.mem_singleton_self x, fun a ha => by rw [Finset.mem_singleton.mp ha]⟩

private lemma chain_coupling_unique {n : ℕ} (hn : 0 < n) (m : Fin n → ℕ) :
    ∀ N : ℕ, ∀ (π₁ π₂ : ((i : Fin n) → Fin (m i)) → ℝ),
      (Finset.univ.filter (fun w => 0 < π₁ w)).card +
        (Finset.univ.filter (fun w => 0 < π₂ w)).card ≤ N →
      (∀ w, 0 ≤ π₁ w) → (∀ w, 0 ≤ π₂ w) →
      (∀ i j, ∑ w ∈ Finset.univ.filter (fun w => w i = j), π₁ w =
        ∑ w ∈ Finset.univ.filter (fun w => w i = j), π₂ w) →
      (∀ w w', 0 < π₁ w → 0 < π₁ w' → w ≤ w' ∨ w' ≤ w) →
      (∀ w w', 0 < π₂ w → 0 < π₂ w' → w ≤ w' ∨ w' ≤ w) →
      π₁ = π₂ := by
  intro N
  induction N with
  | zero =>
    intro π₁ π₂ hcard hnn1 hnn2 _ _ _
    have h1 : Finset.univ.filter (fun w => 0 < π₁ w) = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    have h2 : Finset.univ.filter (fun w => 0 < π₂ w) = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    funext w
    have hz1 : π₁ w = 0 := by
      by_contra hnz
      have hp : 0 < π₁ w := lt_of_le_of_ne (hnn1 w) (Ne.symm hnz)
      have : w ∈ Finset.univ.filter (fun u => 0 < π₁ u) := by simp [hp]
      rw [h1] at this; simp at this
    have hz2 : π₂ w = 0 := by
      by_contra hnz
      have hp : 0 < π₂ w := lt_of_le_of_ne (hnn2 w) (Ne.symm hnz)
      have : w ∈ Finset.univ.filter (fun u => 0 < π₂ u) := by simp [hp]
      rw [h2] at this; simp at this
    rw [hz1, hz2]
  | succ N ih =>
    intro π₁ π₂ hcard hnn1 hnn2 hmarg hc1 hc2
    set S₁ := Finset.univ.filter (fun w => 0 < π₁ w)
    set S₂ := Finset.univ.filter (fun w => 0 < π₂ w)
    have htot : ∑ w, π₁ w = ∑ w, π₂ w := by
      let i0 : Fin n := ⟨0, hn⟩
      rw [← Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset ((i : Fin n) → Fin (m i))))
        (t := (Finset.univ : Finset (Fin (m i0))))
        (g := fun w => w i0) (fun _ _ => Finset.mem_univ _),
        ← Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset ((i : Fin n) → Fin (m i))))
        (t := (Finset.univ : Finset (Fin (m i0))))
        (g := fun w => w i0) (fun _ _ => Finset.mem_univ _)]
      exact Finset.sum_congr rfl fun j _ => hmarg i0 j
    by_cases hS1 : S₁.Nonempty
    · have hsum_pos : 0 < ∑ w, π₁ w := by
        obtain ⟨w0, hw0⟩ := hS1
        exact lt_of_lt_of_le (Finset.mem_filter.mp hw0).2
          (Finset.single_le_sum (fun u _ => hnn1 u) (Finset.mem_univ w0))
      have hS2 : S₂.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hz : ∑ w, π₂ w = 0 := Finset.sum_eq_zero fun w _ => by
          by_contra hnz
          have hp : 0 < π₂ w := lt_of_le_of_ne (hnn2 w) (Ne.symm hnz)
          have : w ∈ S₂ := by simp [S₂, hp]
          rw [hempty] at this; simp at this
        linarith
      obtain ⟨w₁, hw₁_mem, hw₁_min⟩ := exists_min_of_chain S₁ hS1 fun a ha b hb =>
        hc1 a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
      obtain ⟨w₂, hw₂_mem, hw₂_min⟩ := exists_min_of_chain S₂ hS2 fun a ha b hb =>
        hc2 a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
      have hw₁_pos : 0 < π₁ w₁ := (Finset.mem_filter.mp hw₁_mem).2
      have hw₂_pos : 0 < π₂ w₂ := (Finset.mem_filter.mp hw₂_mem).2
      have hw_eq : w₁ = w₂ := by
        funext i
        apply le_antisymm
        · by_contra hlt
          have hlt' : w₂ i < w₁ i := lt_of_not_ge hlt
          have hpos2 : 0 < ∑ w ∈ Finset.univ.filter (fun w => w i = w₂ i), π₂ w :=
            lt_of_lt_of_le hw₂_pos
              (Finset.single_le_sum (fun u _ => hnn2 u) (by simp))
          have hz1 : ∑ w ∈ Finset.univ.filter (fun w => w i = w₂ i), π₁ w = 0 := by
            apply Finset.sum_eq_zero
            intro w hw
            by_contra hnz
            have hp : 0 < π₁ w := lt_of_le_of_ne (hnn1 w) (Ne.symm hnz)
            have hle := hw₁_min w (by simp [S₁, hp]) i
            rw [(Finset.mem_filter.mp hw).2] at hle
            exact not_lt_of_ge hle hlt'
          linarith [hmarg i (w₂ i)]
        · by_contra hlt
          have hlt' : w₁ i < w₂ i := lt_of_not_ge hlt
          have hpos1 : 0 < ∑ w ∈ Finset.univ.filter (fun w => w i = w₁ i), π₁ w :=
            lt_of_lt_of_le hw₁_pos
              (Finset.single_le_sum (fun u _ => hnn1 u) (by simp))
          have hz2 : ∑ w ∈ Finset.univ.filter (fun w => w i = w₁ i), π₂ w = 0 := by
            apply Finset.sum_eq_zero
            intro w hw
            by_contra hnz
            have hp : 0 < π₂ w := lt_of_le_of_ne (hnn2 w) (Ne.symm hnz)
            have hle := hw₂_min w (by simp [S₂, hp]) i
            rw [(Finset.mem_filter.mp hw).2] at hle
            exact not_lt_of_ge hle hlt'
          linarith [hmarg i (w₁ i)]
      subst hw_eq
      set c := min (π₁ w₁) (π₂ w₁)
      let π₁' := Function.update π₁ w₁ (π₁ w₁ - c)
      let π₂' := Function.update π₂ w₁ (π₂ w₁ - c)
      have hnn1' : ∀ w, 0 ≤ π₁' w := fun w => by
        dsimp [π₁']; by_cases h : w = w₁
        · subst h; rw [Function.update_self]; linarith [min_le_left (π₁ w) (π₂ w)]
        · rw [Function.update_of_ne h]; exact hnn1 w
      have hnn2' : ∀ w, 0 ≤ π₂' w := fun w => by
        dsimp [π₂']; by_cases h : w = w₁
        · subst h; rw [Function.update_self]; linarith [min_le_right (π₁ w) (π₂ w)]
        · rw [Function.update_of_ne h]; exact hnn2 w
      have hsub1 : Finset.univ.filter (fun w => 0 < π₁' w) ⊆ S₁ := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁] at hw ⊢
        by_cases h : w = w₁
        · subst h; exact hw₁_pos
        · dsimp [π₁'] at hw; rw [Function.update_of_ne h] at hw; exact hw
      have hsub2 : Finset.univ.filter (fun w => 0 < π₂' w) ⊆ S₂ := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₂] at hw ⊢
        by_cases h : w = w₁
        · subst h; exact hw₂_pos
        · dsimp [π₂'] at hw; rw [Function.update_of_ne h] at hw; exact hw
      have hcard' : (Finset.univ.filter (fun w => 0 < π₁' w)).card +
          (Finset.univ.filter (fun w => 0 < π₂' w)).card ≤ N := by
        rcases le_total (π₁ w₁) (π₂ w₁) with hle | hle
        · have hnot : w₁ ∉ Finset.univ.filter (fun w => 0 < π₁' w) := by
            simp [π₁', c, min_eq_left hle]
          have hlt1 : (Finset.univ.filter (fun w => 0 < π₁' w)).card < S₁.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub1, fun heq => hnot (heq ▸ hw₁_mem)⟩)
          have hle2 := Finset.card_le_card hsub2
          omega
        · have hnot : w₁ ∉ Finset.univ.filter (fun w => 0 < π₂' w) := by
            simp [π₂', c, min_eq_right hle]
          have hlt2 : (Finset.univ.filter (fun w => 0 < π₂' w)).card < S₂.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub2, fun heq => hnot (heq ▸ hw₂_mem)⟩)
          have hle1 := Finset.card_le_card hsub1
          omega
      have hmarg' : ∀ i j, ∑ w ∈ Finset.univ.filter (fun w => w i = j), π₁' w =
          ∑ w ∈ Finset.univ.filter (fun w => w i = j), π₂' w := by
        intro i j
        have hupd : ∀ (φ : ((i : Fin n) → Fin (m i)) → ℝ),
            ∑ w ∈ Finset.univ.filter (fun w => w i = j), Function.update φ w₁ (φ w₁ - c) w =
              ∑ w ∈ Finset.univ.filter (fun w => w i = j), φ w - if w₁ i = j then c else 0 := by
          intro φ
          have h1 : ∀ w, Function.update φ w₁ (φ w₁ - c) w = φ w - if w = w₁ then c else 0 := by
            intro w; by_cases h : w = w₁
            · subst h; simp
            · simp [h]
          simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq']
          simp
        dsimp [π₁', π₂']
        rw [hupd π₁, hupd π₂, hmarg i j]
      have heq' : π₁' = π₂' := ih π₁' π₂' hcard' hnn1' hnn2' hmarg'
        (fun a b ha hb => hc1 a b (Finset.mem_filter.mp (hsub1 (by simp [ha]))).2
          (Finset.mem_filter.mp (hsub1 (by simp [hb]))).2)
        (fun a b ha hb => hc2 a b (Finset.mem_filter.mp (hsub2 (by simp [ha]))).2
          (Finset.mem_filter.mp (hsub2 (by simp [hb]))).2)
      funext w
      have h := congr_fun heq' w
      dsimp [π₁', π₂'] at h
      by_cases hw : w = w₁
      · subst hw; simp at h; linarith
      · simpa [Function.update_of_ne hw] using h
    · rw [Finset.not_nonempty_iff_eq_empty] at hS1
      have hz1 : ∀ w, π₁ w = 0 := fun w => by
        by_contra hnz
        have hp : 0 < π₁ w := lt_of_le_of_ne (hnn1 w) (Ne.symm hnz)
        have : w ∈ S₁ := by simp [S₁, hp]
        rw [hS1] at this; simp at this
      have hsum2 : ∑ w, π₂ w = 0 := by rw [← htot]; exact Finset.sum_eq_zero fun w _ => hz1 w
      funext w
      rw [hz1 w]
      symm
      by_contra hnz
      have hp : 0 < π₂ w := lt_of_le_of_ne (hnn2 w) (Ne.symm hnz)
      have := lt_of_lt_of_le hp (Finset.single_le_sum (fun u _ => hnn2 u) (Finset.mem_univ w))
      linarith

/-! ### Part 5: Box finiteness from endpoints (supermodularity + convexity) -/

private lemma supermod_convex_box_ne_top {l m r n : ℕ} (W : Matrix (Fin r) (Fin l) ℝ)
    (U : Matrix (Fin r) (Fin m) ℝ) (V : Matrix (Fin r) (Fin n) ℝ) (v0 : Fin r → ℝ)
    (b : Fin m → ℝ) (x : Fin l → ℝ)
    (hsm : MDPFinance.StructuredModels.SupermodularOn Set.univ (secondStageCost W U V v0 b x))
    (hbot : ∀ z, secondStageCost W U V v0 b x z ≠ ⊥)
    {u v : Fin n → ℝ} (huv : u ≤ v)
    (hu : secondStageCost W U V v0 b x u ≠ ⊤)
    (hv : secondStageCost W U V v0 b x v ≠ ⊤) :
    ∀ k : ℕ, ∀ z ∈ Set.Icc u v,
      (Finset.univ.filter (fun i : Fin n => z i ≠ u i ∧ z i ≠ v i)).card ≤ k →
      secondStageCost W U V v0 b x z ≠ ⊤ := by
  set g := secondStageCost W U V v0 b x
  intro k
  induction k with
  | zero =>
    intro z hz hcard
    have hempty : Finset.univ.filter (fun i : Fin n => z i ≠ u i ∧ z i ≠ v i) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hvert : ∀ i : Fin n, z i = u i ∨ z i = v i := by
      intro i
      by_contra hne
      push Not at hne
      have : i ∈ Finset.univ.filter (fun j : Fin n => z j ≠ u j ∧ z j ≠ v j) := by simp [hne]
      rw [hempty] at this; simp at this
    let z' : Fin n → ℝ := fun i => if z i = u i then v i else u i
    have hinf : z ⊓ z' = u := by
      funext i; dsimp [z']
      rcases hvert i with h1 | h2
      · rw [if_pos h1, h1, min_eq_left (huv i)]
      · by_cases h1 : z i = u i
        · rw [if_pos h1, h1, min_eq_left (huv i)]
        · rw [if_neg h1, h2, min_eq_right (huv i)]
    have hsup : z ⊔ z' = v := by
      funext i; dsimp [z']
      rcases hvert i with h1 | h2
      · rw [if_pos h1, h1, max_eq_right (huv i)]
      · by_cases h1 : z i = u i
        · rw [if_pos h1, h1, max_eq_right (huv i)]
        · rw [if_neg h1, h2, max_eq_left (huv i)]
    have hle := hsm z (Set.mem_univ _) z' (Set.mem_univ _)
    rw [hinf, hsup] at hle
    intro htop
    rw [htop, EReal.top_add_of_ne_bot (hbot z')] at hle
    have huv_lt : g u + g v < ⊤ := by
      rw [← EReal.coe_toReal hu (hbot u), ← EReal.coe_toReal hv (hbot v), ← EReal.coe_add]
      exact EReal.coe_lt_top _
    exact not_lt_of_ge hle huv_lt
  | succ k ih =>
    intro z hz hcard
    set B := Finset.univ.filter (fun i : Fin n => z i ≠ u i ∧ z i ≠ v i)
    by_cases hB : B.Nonempty
    · obtain ⟨i, hi_mem⟩ := hB
      have hi_ne : z i ≠ u i ∧ z i ≠ v i := (Finset.mem_filter.mp hi_mem).2
      have hlt1 : u i < z i := lt_of_le_of_ne (hz.1 i) hi_ne.1.symm
      have hlt2 : z i < v i := lt_of_le_of_ne (hz.2 i) hi_ne.2
      let za := Function.update z i (u i)
      let zb := Function.update z i (v i)
      have hza_icc : za ∈ Set.Icc u v := by
        constructor <;> intro j <;> by_cases hj : j = i
        · subst hj; simp [za]
        · simp [za, Function.update_of_ne hj, hz.1 j]
        · subst hj; simp [za, huv j]
        · simp [za, Function.update_of_ne hj, hz.2 j]
      have hzb_icc : zb ∈ Set.Icc u v := by
        constructor <;> intro j <;> by_cases hj : j = i
        · subst hj; simp [zb, huv j]
        · simp [zb, Function.update_of_ne hj, hz.1 j]
        · subst hj; simp [zb]
        · simp [zb, Function.update_of_ne hj, hz.2 j]
      have hza_card : (Finset.univ.filter (fun j : Fin n => za j ≠ u j ∧ za j ≠ v j)).card ≤ k := by
        have hsub : Finset.univ.filter (fun j : Fin n => za j ≠ u j ∧ za j ≠ v j) ⊆ B.erase i := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hne : j ≠ i := fun heq => hj.1 (by subst heq; simp [za])
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, B]
          exact ⟨hne, by simpa [za, Function.update_of_ne hne] using hj⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hi_mem] at this
        omega
      have hzb_card : (Finset.univ.filter (fun j : Fin n => zb j ≠ u j ∧ zb j ≠ v j)).card ≤ k := by
        have hsub : Finset.univ.filter (fun j : Fin n => zb j ≠ u j ∧ zb j ≠ v j) ⊆ B.erase i := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hne : j ≠ i := fun heq => hj.2 (by subst heq; simp [zb])
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, B]
          exact ⟨hne, by simpa [zb, Function.update_of_ne hne] using hj⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hi_mem] at this
        omega
      have hza_fin := ih za hza_icc hza_card
      have hzb_fin := ih zb hzb_icc hzb_card
      set t := (v i - z i) / (v i - u i)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
      have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hcomb : t • za + (1 - t) • zb = z := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, za, zb, Function.update_self, t]
          have hne : v j - u j ≠ 0 := by linarith
          field_simp; ring
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, za, zb, Function.update_of_ne hj]
          ring
      have hconv := SupermodDRO.g_convex_in_z W U V v0 b x
      have hm1 : (za, (g za).toReal) ∈ {p : (Fin n → ℝ) × ℝ | g p.1 ≤ (p.2 : EReal)} := by
        simp [EReal.coe_toReal hza_fin (hbot za)]
      have hm2 : (zb, (g zb).toReal) ∈ {p : (Fin n → ℝ) × ℝ | g p.1 ≤ (p.2 : EReal)} := by
        simp [EReal.coe_toReal hzb_fin (hbot zb)]
      have hc := hconv hm1 hm2 ht0 (by linarith : 0 ≤ 1 - t) (by ring)
      simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hcomb] at hc
      intro htop
      change g z ≤ _ at hc
      rw [htop] at hc
      exact not_lt_of_ge hc (EReal.coe_lt_top _)
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      have hcard0 : B.card ≤ k := by rw [hB]; simp
      exact ih z hz hcard0

/-! ### Part 6: Monotone lattice projection onto a finite product grid -/

private noncomputable def proj1d {k : ℕ} (hk : 0 < k) (v : Fin k → ℝ) (t : ℝ) : Fin k :=
  open Classical in
  if h : (Finset.univ.filter (fun j : Fin k => v j ≤ t)).Nonempty then
    (Finset.univ.filter (fun j : Fin k => v j ≤ t)).max' h
  else ⟨0, hk⟩

private lemma proj1d_mono {k : ℕ} (hk : 0 < k) (v : Fin k → ℝ) :
    Monotone (proj1d hk v) := by
  intro t₁ t₂ hle
  unfold proj1d
  split_ifs with h1 h2
  · apply Finset.max'_le
    intro j hj
    apply Finset.le_max'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact le_trans hj hle
  · exfalso
    apply h2
    obtain ⟨j, hj⟩ := h1
    exact ⟨j, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact le_trans hj hle⟩
  · exact Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
  · exact le_rfl

private lemma proj1d_self {k : ℕ} (hk : 0 < k) {v : Fin k → ℝ} (hv : StrictMono v) (j : Fin k) :
    proj1d hk v (v j) = j := by
  unfold proj1d
  have hmem : j ∈ Finset.univ.filter (fun l : Fin k => v l ≤ v j) := by simp
  have hne : (Finset.univ.filter (fun l : Fin k => v l ≤ v j)).Nonempty := ⟨j, hmem⟩
  rw [dif_pos hne]
  apply le_antisymm
  · apply Finset.max'_le
    intro l hl
    exact hv.le_iff_le.mp (Finset.mem_filter.mp hl).2
  · exact Finset.le_max' _ j hmem

end SupermodDROProp3

theorem solution {l m r n : ℕ} (W : Matrix (Fin r) (Fin l) ℝ) (U : Matrix (Fin r) (Fin m) ℝ)
    (V : Matrix (Fin r) (Fin n) ℝ) (v0 : Fin r → ℝ) (b : Fin m → ℝ) (μ δ zl zu : Fin n → ℝ)
    (hsc : ScenarioAssumptions μ δ zl zu) (hn : 0 < n) (x : Fin l → ℝ)
    (hsm : MDPFinance.StructuredModels.SupermodularOn Set.univ (secondStageCost W U V v0 b x))
    (hbot : ∀ z, secondStageCost W U V v0 b x z ≠ ⊥) :
    scenarioWorstCase (secondStageCost W U V v0 b x) μ δ zl zu =
      ∑ i, ((algorithm1Weight μ δ zl zu i : ℝ) : EReal) *
        secondStageCost W U V v0 b x (algorithm1Point μ δ zl zu i) := by
  open SupermodDROProp3 in
  set g := secondStageCost W U V v0 b x
  apply le_antisymm _ (algMeasure_lower_bound W U V v0 b x hsc hn hbot)
  -- Step 1: Apply Proposition 1 to get a worst-case measure P* with the exact 3-point marginals
  obtain ⟨Pstar, hP_scen, hP_eq, hP_marg⟩ :=
    SupermodDRO.proposition_1 W U V v0 b μ δ zl zu hsc x hbot
  have : IsProbabilityMeasure Pstar := hP_scen.1
  rw [← hP_eq]
  -- Step 2: Build the active support grid G_act = ∏ i, Fin (mc i)
  classical
  let A : Fin n → Finset (Fin 3) := fun i =>
    Finset.univ.filter (fun j : Fin 3 => 0 < levelMass (μ i) (δ i) (zl i) (zu i) j)
  have hA_ne : ∀ i, (A i).Nonempty := by
    intro i
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsum0 : ∑ j : Fin 3, levelMass (μ i) (δ i) (zl i) (zu i) j = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      by_contra hnz
      have hp : 0 < levelMass (μ i) (δ i) (zl i) (zu i) j :=
        lt_of_le_of_ne (levelMass_nonneg hsc i j) (Ne.symm hnz)
      have : j ∈ A i := by simp [A, hp]
      rw [hempty] at this; simp at this
    linarith [levelMass_sum hsc i]
  let mc : Fin n → ℕ := fun i => (A i).card
  have hmc_pos : ∀ i, 0 < mc i := fun i => Finset.card_pos.mpr (hA_ne i)
  let emb : (i : Fin n) → Fin (mc i) ↪o Fin 3 := fun i => (A i).orderEmbOfFin rfl
  have hemb_mem : ∀ i j, emb i j ∈ A i := fun i j => Finset.orderEmbOfFin_mem (A i) rfl j
  let xs : (i : Fin n) → Fin (mc i) → ℝ := fun i j => levelValue (μ i) (zl i) (zu i) (emb i j)
  let pm : (i : Fin n) → Fin (mc i) → ℝ := fun i j => levelMass (μ i) (δ i) (zl i) (zu i) (emb i j)
  have hpm_pos : ∀ i j, 0 < pm i j := fun i j => (Finset.mem_filter.mp (hemb_mem i j)).2
  have hxs_strict : ∀ i, StrictMono (xs i) := by
    intro i a b hab
    by_cases hlt : zl i < zu i
    · obtain ⟨hl, hu, _⟩ := strict_of_lt hsc hlt
      have hlv : StrictMono (levelValue (μ i) (zl i) (zu i)) := by
        intro u v huv
        fin_cases u <;> fin_cases v <;> simp [levelValue] at huv ⊢ <;> linarith
      exact hlv ((emb i).strictMono hab)
    · have hA0 : A i = {0} := by
        ext j
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        unfold levelMass; rw [if_neg hlt]
        fin_cases j <;> simp
      have hmc1 : mc i = 1 := by simp [mc, hA0]
      have ha : (a : ℕ) < 1 := hmc1 ▸ a.isLt
      have hb : (b : ℕ) < 1 := hmc1 ▸ b.isLt
      have hlt_ab : (a : ℕ) < (b : ℕ) := hab
      omega
  have hpm_sum : ∀ i, ∑ j : Fin (mc i), pm i j = 1 := by
    intro i
    rw [← levelMass_sum hsc i]
    have hbij : ∑ j : Fin (mc i), pm i j = ∑ l ∈ A i, levelMass (μ i) (δ i) (zl i) (zu i) l := by
      apply Finset.sum_bij (fun j _ => emb i j)
      · intro j _; exact hemb_mem i j
      · intro j1 _ j2 _ heq; exact (emb i).injective heq
      · intro l hl
        have hrange := Finset.range_orderEmbOfFin (A i) rfl
        have : l ∈ Set.range (emb i) := by rw [hrange]; exact hl
        rcases this with ⟨j, rfl⟩
        exact ⟨j, Finset.mem_univ j, rfl⟩
      · intro _ _; rfl
    rw [hbij]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro l _ hnot
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    exact le_antisymm hnot (levelMass_nonneg hsc i l)
  -- Step 3: Lift Pstar to a mass function πstar on G_act
  let G := (i : Fin n) → Fin (mc i)
  let pt : G → (Fin n → ℝ) := fun w i => xs i (w i)
  have hpt_inj : Function.Injective pt := by
    intro w1 w2 heq
    funext i
    exact (hxs_strict i).injective (congr_fun heq i)
  -- Marginal of Pstar at coordinate i, value xs i j equals ENNReal.ofReal (pm i j)
  have hP_coord : ∀ i j, Pstar {z | z i = xs i j} = ENNReal.ofReal (pm i j) := by
    intro i j
    have hfin : Pstar {z | z i = xs i j} ≠ ∞ := measure_ne_top Pstar _
    rw [← ENNReal.ofReal_toReal hfin]
    congr 1
    by_cases hlt : zl i < zu i
    · obtain ⟨h0, h1, h2, _⟩ := (hP_marg i).1 hlt
      dsimp [xs, pm, levelValue, levelMass]
      rw [if_pos hlt]
      generalize emb i j = l
      fin_cases l
      · simpa using h0
      · simpa using h1
      · simpa using h2
    · obtain ⟨hzl_eq, hzu_eq⟩ := eq_of_not_lt hsc hlt
      have h1 := (hP_marg i).2 (by linarith)
      have hl0 : emb i j = 0 := by
        have hmem := hemb_mem i j
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, levelMass, if_neg hlt] at hmem
        generalize emb i j = l at hmem
        fin_cases l <;> simp at hmem ⊢
      have hxs_eq : xs i j = μ i := by simp [xs, hl0, levelValue, hzl_eq]
      have hpm_eq : pm i j = 1 := by simp [pm, hl0, levelMass, if_neg hlt]
      rw [hxs_eq, hpm_eq, h1]; simp
  have hP_coord_outside : ∀ i, Pstar {z | ∀ j : Fin (mc i), z i ≠ xs i j} = 0 := by
    intro i
    have hdisj : Pairwise (Function.onFun Disjoint fun j : Fin (mc i) => {z : Fin n → ℝ | z i = xs i j}) := by
      intro j1 j2 hne
      rw [Function.onFun, Set.disjoint_left]
      intro z hz1 hz2
      exact hne ((hxs_strict i).injective (hz1.symm.trans hz2))
    have hmeas_eq : ∀ j : Fin (mc i), MeasurableSet {z : Fin n → ℝ | z i = xs i j} := fun j =>
      isClosed_eq (continuous_apply i) continuous_const |>.measurableSet
    have hunion : Pstar (⋃ j : Fin (mc i), {z : Fin n → ℝ | z i = xs i j}) = 1 := by
      rw [measure_iUnion hdisj hmeas_eq]
      simp_rw [hP_coord i, tsum_fintype,
        ← ENNReal.ofReal_sum_of_nonneg (fun j _ => le_of_lt (hpm_pos i j)),
        hpm_sum i, ENNReal.ofReal_one]
    have hcompl : {z : Fin n → ℝ | ∀ j : Fin (mc i), z i ≠ xs i j} =
        (⋃ j : Fin (mc i), {z : Fin n → ℝ | z i = xs i j})ᶜ := by
      ext z; simp
    rw [hcompl, prob_compl_eq_zero_iff (MeasurableSet.iUnion hmeas_eq)]
    exact hunion
  have hP_range_compl : Pstar (Set.range pt)ᶜ = 0 := by
    have hsub : (Set.range pt)ᶜ ⊆ ⋃ i : Fin n, {z : Fin n → ℝ | ∀ j : Fin (mc i), z i ≠ xs i j} := by
      intro z hz
      simp only [Set.mem_compl_iff, Set.mem_range, not_exists] at hz
      by_contra hnot
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_forall, not_not] at hnot
      choose w hw using hnot
      exact hz w (funext fun i => (hw i).symm)
    exact measure_mono_null hsub (measure_iUnion_null fun i => hP_coord_outside i)
  let πstar : G → ℝ := fun w => (Pstar {pt w}).toReal
  have hπstar_nn : ∀ w, 0 ≤ πstar w := fun w => ENNReal.toReal_nonneg
  have hP_eq_dirac : ∀ {s : Set (Fin n → ℝ)}, MeasurableSet s →
      Pstar s = ∑ w : G, ENNReal.ofReal (πstar w) * s.indicator 1 (pt w) := by
    intro s hs
    have hsplit : Pstar s = Pstar (s ∩ Set.range pt) := by
      have h1 : s = (s ∩ Set.range pt) ∪ (s ∩ (Set.range pt)ᶜ) := (Set.inter_union_compl s _).symm
      have h2 : Pstar (s ∩ (Set.range pt)ᶜ) = 0 :=
        measure_mono_null Set.inter_subset_right hP_range_compl
      have hdisj : Disjoint (s ∩ Set.range pt) (s ∩ (Set.range pt)ᶜ) :=
        Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
      have hmr : MeasurableSet (Set.range pt) := (Set.finite_range pt).measurableSet
      conv_lhs => rw [h1, measure_union hdisj (hs.inter hmr.compl), h2, add_zero]
    rw [hsplit]
    have hdecomp : s ∩ Set.range pt = ⋃ w : G, s ∩ {pt w} := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_iUnion, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hzs, w, rfl⟩; exact ⟨w, hzs, rfl⟩
      · rintro ⟨w, hzs, rfl⟩; exact ⟨hzs, w, rfl⟩
    rw [hdecomp, measure_iUnion]
    · rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro w _
      by_cases hmem : pt w ∈ s
      · have hinter : s ∩ {pt w} = {pt w} := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hmem, h⟩⟩
        rw [hinter, Set.indicator_of_mem hmem, Pi.one_apply, mul_one,
          ENNReal.ofReal_toReal (measure_ne_top Pstar _)]
      · have hinter : s ∩ {pt w} = ∅ := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hzs, rfl⟩; exact hmem hzs
        rw [hinter, measure_empty, Set.indicator_of_notMem hmem, mul_zero]
    · intro w1 w2 hne
      rw [Function.onFun, Set.disjoint_left]
      intro z hz1 hz2
      exact hne (hpt_inj (hz1.2.symm.trans hz2.2))
    · intro w; exact hs.inter (measurableSet_singleton _)
  have hπstar_sum : ∑ w : G, πstar w = 1 := by
    have hu := hP_eq_dirac MeasurableSet.univ
    rw [measure_univ] at hu
    simp only [Set.indicator_univ, Pi.one_apply, mul_one] at hu
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => hπstar_nn w)] at hu
    have hnn : 0 ≤ ∑ w : G, πstar w := Finset.sum_nonneg fun w _ => hπstar_nn w
    exact (ENNReal.ofReal_eq_one.mp hu.symm)
  have hπstar_marg : ∀ i j, ∑ w ∈ Finset.univ.filter (fun w : G => w i = j), πstar w = pm i j := by
    intro i j
    have hmeas : MeasurableSet {z : Fin n → ℝ | z i = xs i j} :=
      isClosed_eq (continuous_apply i) continuous_const |>.measurableSet
    have h1 := hP_eq_dirac hmeas
    rw [hP_coord i j] at h1
    have hterm : ∀ w : G, ENNReal.ofReal (πstar w) *
        ({z : Fin n → ℝ | z i = xs i j}).indicator 1 (pt w) =
        if w i = j then ENNReal.ofReal (πstar w) else 0 := by
      intro w
      by_cases hw : w i = j
      · rw [if_pos hw, Set.indicator_of_mem (show pt w ∈ {z : Fin n → ℝ | z i = xs i j} from by simp [pt, hw]),
          Pi.one_apply, mul_one]
      · rw [if_neg hw,
          Set.indicator_of_notMem (show pt w ∉ {z : Fin n → ℝ | z i = xs i j} from fun h => hw ((hxs_strict i).injective h)),
          mul_zero]
    simp_rw [hterm, ← Finset.sum_filter,
      ← ENNReal.ofReal_sum_of_nonneg (fun w _ => hπstar_nn w)] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun w _ => hπstar_nn w)
      (le_of_lt (hpm_pos i j))).mp h1.symm
  have hPstar_eq_sum_meas : Pstar = ∑ w : G, ENNReal.ofReal (πstar w) • Measure.dirac (pt w) := by
    ext s hs
    rw [hP_eq_dirac hs, Measure.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro w _
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  have hPstar_expect : DupacovaWets.Consistency.expect Pstar g =
      ∑ w : G, (πstar w : EReal) * g (pt w) := by
    have hlint : ∀ h : (Fin n → ℝ) → ℝ≥0∞,
        ∫⁻ z, h z ∂Pstar = ∑ w : G, ENNReal.ofReal (πstar w) * h (pt w) := by
      intro h
      conv_lhs => rw [hPstar_eq_sum_meas]
      rw [lintegral_finsetSum_measure]
      apply Finset.sum_congr rfl
      intro w _
      rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    unfold DupacovaWets.Consistency.expect
    rw [hlint, hlint]
    by_cases hinf : ∃ w : G, 0 < πstar w ∧ g (pt w) = ⊤
    · rcases hinf with ⟨w0, hw0, hg0⟩
      have hsum_top : ∑ w : G, ENNReal.ofReal (πstar w) * (g (pt w)).toENNReal = ∞ := by
        rw [ENNReal.sum_eq_top]
        refine ⟨w0, Finset.mem_univ w0, ?_⟩
        rw [hg0, EReal.toENNReal_top, ENNReal.mul_top]
        exact (ENNReal.ofReal_pos.mpr hw0).ne'
      rw [if_pos hsum_top]
      symm
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun w : G => (πstar w : EReal) * g (pt w)) (Finset.mem_univ w0)
      rw [← hsplit, hg0, EReal.mul_top_of_pos (EReal.coe_pos.mpr hw0),
        EReal.top_add_of_ne_bot (ereal_sum_ne_bot _ _ fun w _ =>
          ereal_mul_ne_bot_of_nonneg (hπstar_nn w) (hbot _))]
    · push Not at hinf
      have hpos : ∀ w : G, ENNReal.ofReal (πstar w) * (g (pt w)).toENNReal =
          ENNReal.ofReal (πstar w * max (g (pt w)).toReal 0) := by
        intro w
        rcases eq_or_lt_of_le (hπstar_nn w) with h0 | hp
        · rw [← h0]; simp
        · set r := (g (pt w)).toReal
          have heq : (r : EReal) = g (pt w) := EReal.coe_toReal (hinf w hp) (hbot _)
          rw [← heq, ereal_coe_toENNReal, ← ENNReal.ofReal_mul (hπstar_nn w)]
          by_cases hr : 0 ≤ r
          · rw [max_eq_left hr]
          · rw [max_eq_right (le_of_not_ge hr), mul_zero,
              ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (hπstar_nn w) (le_of_not_ge hr)),
              ENNReal.ofReal_zero]
      have hneg : ∀ w : G, ENNReal.ofReal (πstar w) * (-g (pt w)).toENNReal =
          ENNReal.ofReal (πstar w * max (-(g (pt w)).toReal) 0) := by
        intro w
        rcases eq_or_lt_of_le (hπstar_nn w) with h0 | hp
        · rw [← h0]; simp
        · set r := (g (pt w)).toReal
          have heq : (r : EReal) = g (pt w) := EReal.coe_toReal (hinf w hp) (hbot _)
          rw [← heq, ← EReal.coe_neg, ereal_coe_toENNReal, ← ENNReal.ofReal_mul (hπstar_nn w)]
          by_cases hr : 0 ≤ -r
          · rw [max_eq_left hr]
          · rw [max_eq_right (le_of_not_ge hr), mul_zero,
              ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (hπstar_nn w) (le_of_not_ge hr)),
              ENNReal.ofReal_zero]
      simp_rw [hpos, hneg]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => mul_nonneg (hπstar_nn w) (le_max_right _ _)),
        ← ENNReal.ofReal_sum_of_nonneg (fun w _ => mul_nonneg (hπstar_nn w) (le_max_right _ _)),
        if_neg ENNReal.ofReal_ne_top, EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal]
      have hnn1 : 0 ≤ ∑ w : G, πstar w * max (g (pt w)).toReal 0 :=
        Finset.sum_nonneg fun w _ => mul_nonneg (hπstar_nn w) (le_max_right _ _)
      have hnn2 : 0 ≤ ∑ w : G, πstar w * max (-(g (pt w)).toReal) 0 :=
        Finset.sum_nonneg fun w _ => mul_nonneg (hπstar_nn w) (le_max_right _ _)
      rw [max_eq_left hnn1, max_eq_left hnn2, ← EReal.coe_sub]
      have hreal :
          (∑ w : G, πstar w * max (g (pt w)).toReal 0) -
            (∑ w : G, πstar w * max (-(g (pt w)).toReal) 0) =
          ∑ w : G, πstar w * (g (pt w)).toReal := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro w _
        rw [← mul_sub]; congr 1
        by_cases h0 : 0 ≤ (g (pt w)).toReal
        · rw [max_eq_left h0, max_eq_right (by linarith), sub_zero]
        · rw [max_eq_right (le_of_not_ge h0), max_eq_left (by linarith)]; ring
      rw [hreal, ereal_coe_sum]
      apply Finset.sum_congr rfl
      intro w _
      rcases eq_or_lt_of_le (hπstar_nn w) with h0 | hp
      · rw [← h0]; simp
      · rw [EReal.coe_mul, EReal.coe_toReal (hinf w hp) (hbot _)]
  -- Step 4: Lift Algorithm 1 to a chain-supported mass function πalg on G_act
  obtain ⟨hw_bounds, hw_sum⟩ := SupermodDRO.algorithm1_weights μ δ zl zu hsc hn
  have hw_nn : ∀ k, 0 ≤ algorithm1Weight μ δ zl zu k := fun k => (hw_bounds k).1
  let πalg : G → ℝ := fun w =>
    ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * n + 1) =>
      ∀ i, (algorithm1State μ δ zl zu k).1 i = emb i (w i)),
      algorithm1Weight μ δ zl zu k
  have hπalg_nn : ∀ w, 0 ≤ πalg w := fun w => Finset.sum_nonneg fun k _ => hw_nn k
  have hk_active : ∀ k : Fin (2 * n + 1), 0 < algorithm1Weight μ δ zl zu k →
      ∃ w : G, ∀ i, (algorithm1State μ δ zl zu k).1 i = emb i (w i) := by
    intro k hk_pos
    have hmem : ∀ i, (algorithm1State μ δ zl zu k).1 i ∈ A i := by
      intro i
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← algorithm1_level_marginals hsc hn i ((algorithm1State μ δ zl zu k).1 i)]
      exact lt_of_lt_of_le hk_pos
        (Finset.single_le_sum (fun k' _ => hw_nn k') (by simp))
    have hex : ∀ i, ∃ j : Fin (mc i), emb i j = (algorithm1State μ δ zl zu k).1 i := by
      intro i
      have hr := Finset.range_orderEmbOfFin (A i) rfl
      have : (algorithm1State μ δ zl zu k).1 i ∈ Set.range (emb i) := by rw [hr]; exact hmem i
      exact this
    choose w hw using hex
    exact ⟨w, fun i => (hw i).symm⟩
  have hπalg_marg : ∀ i j, ∑ w ∈ Finset.univ.filter (fun w : G => w i = j), πalg w = pm i j := by
    intro i j
    dsimp [πalg, pm]
    rw [← algorithm1_level_marginals hsc hn i (emb i j)]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter (fun w : G => w i = j)) : Set G)
        (fun w => Finset.univ.filter (fun k : Fin (2 * n + 1) =>
          ∀ a, (algorithm1State μ δ zl zu k).1 a = emb a (w a))) := by
      intro w1 _ w2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro k hk1 hk2
      apply hne
      funext a
      exact (emb a).injective ((Finset.mem_filter.mp hk1).2 a |>.symm.trans ((Finset.mem_filter.mp hk2).2 a))
    rw [← Finset.sum_biUnion hdisj]
    apply Finset.sum_subset
    · intro k hk
      rcases Finset.mem_biUnion.mp hk with ⟨w, hw, hk_w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw hk_w ⊢
      rw [hk_w i, hw]
    · intro k hk hnot
      by_contra hnz
      have hpos : 0 < algorithm1Weight μ δ zl zu k := lt_of_le_of_ne (hw_nn k) (Ne.symm hnz)
      obtain ⟨w, hw⟩ := hk_active k hpos
      apply hnot
      rw [Finset.mem_biUnion]
      refine ⟨w, ?_, by simp [hw]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact (emb i).injective ((hw i).symm.trans hk)
  have hπalg_sum : ∑ w : G, πalg w = 1 := by
    let i0 : Fin n := ⟨0, hn⟩
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin (mc i0))))
      (g := fun w : G => w i0) (fun _ _ => Finset.mem_univ _)]
    simp_rw [hπalg_marg i0]
    exact hpm_sum i0
  have hπalg_chain : ∀ w w' : G, 0 < πalg w → 0 < πalg w' → w ≤ w' ∨ w' ≤ w := by
    intro w w' hw hw'
    have hex_k : ∀ u : G, 0 < πalg u →
        ∃ k : Fin (2 * n + 1), ∀ i, (algorithm1State μ δ zl zu k).1 i = emb i (u i) := by
      intro u hu
      have hne : (Finset.univ.filter (fun k : Fin (2 * n + 1) =>
          ∀ i, (algorithm1State μ δ zl zu k).1 i = emb i (u i))).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        dsimp [πalg] at hu; rw [hempty] at hu; simp at hu
      obtain ⟨k, hk⟩ := hne
      exact ⟨k, (Finset.mem_filter.mp hk).2⟩
    obtain ⟨k1, hk1⟩ := hex_k w hw
    obtain ⟨k2, hk2⟩ := hex_k w' hw'
    rcases le_total k1.1 k2.1 with hle | hle
    · left
      intro i
      have hmono := algorithm1State_level_mono μ δ zl zu hle i
      dsimp only at hmono
      rw [hk1 i, hk2 i] at hmono
      exact (emb i).le_iff_le.mp hmono
    · right
      intro i
      have hmono := algorithm1State_level_mono μ δ zl zu hle i
      dsimp only at hmono
      rw [hk1 i, hk2 i] at hmono
      exact (emb i).le_iff_le.mp hmono
  have hπalg_expect : ∑ w : G, (πalg w : EReal) * g (pt w) =
      ∑ k : Fin (2 * n + 1), ((algorithm1Weight μ δ zl zu k : ℝ) : EReal) *
        g (algorithm1Point μ δ zl zu k) := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset G) : Set G)
        (fun w => Finset.univ.filter (fun k : Fin (2 * n + 1) =>
          ∀ a, (algorithm1State μ δ zl zu k).1 a = emb a (w a))) := by
      intro w1 _ w2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro k hk1 hk2
      apply hne
      funext a
      exact (emb a).injective ((Finset.mem_filter.mp hk1).2 a |>.symm.trans ((Finset.mem_filter.mp hk2).2 a))
    have hterm : ∀ w : G, (πalg w : EReal) * g (pt w) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * n + 1) =>
          ∀ a, (algorithm1State μ δ zl zu k).1 a = emb a (w a)),
          ((algorithm1Weight μ δ zl zu k : ℝ) : EReal) * g (algorithm1Point μ δ zl zu k) := by
      intro w
      dsimp [πalg]
      rw [ereal_sum_mul_of_nonneg _ _ (fun k _ => hw_nn k) (hbot _)]
      apply Finset.sum_congr rfl
      intro k hk
      have heq_pt : pt w = algorithm1Point μ δ zl zu k := by
        funext i
        dsimp [pt, xs, algorithm1Point]
        rw [(Finset.mem_filter.mp hk).2 i]
      rw [heq_pt]
    simp_rw [hterm]
    rw [← Finset.sum_biUnion hdisj]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hnot
    have hz : algorithm1Weight μ δ zl zu k = 0 := by
      by_contra hnz
      have hpos : 0 < algorithm1Weight μ δ zl zu k := lt_of_le_of_ne (hw_nn k) (Ne.symm hnz)
      obtain ⟨w, hw⟩ := hk_active k hpos
      exact hnot (Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ w, by simp [hw]⟩)
    rw [hz]; simp
  rw [hPstar_expect, ← hπalg_expect]
  -- Step 5: Split on whether g takes ⊤ somewhere on G_act
  by_cases htop : ∃ w0 : G, g (pt w0) = ⊤
  · rcases htop with ⟨w0, hw0_top⟩
    let S_alg := Finset.univ.filter (fun w : G => 0 < πalg w)
    have hS_ne : S_alg.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : ∑ w : G, πalg w = 0 := Finset.sum_eq_zero fun w _ => by
        by_contra hnz
        have hp : 0 < πalg w := lt_of_le_of_ne (hπalg_nn w) (Ne.symm hnz)
        have : w ∈ S_alg := by simp [S_alg, hp]
        rw [hempty] at this; simp at this
      linarith [hπalg_sum]
    obtain ⟨wmin, hwmin_mem, hwmin_le⟩ := exists_min_of_chain S_alg hS_ne fun a ha b hb =>
      hπalg_chain a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    obtain ⟨wmax, hwmax_mem, hwmax_ge⟩ := exists_max_of_chain S_alg hS_ne fun a ha b hb =>
      hπalg_chain a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    have hwmin_pos : 0 < πalg wmin := (Finset.mem_filter.mp hwmin_mem).2
    have hwmax_pos : 0 < πalg wmax := (Finset.mem_filter.mp hwmax_mem).2
    have hwmin_zero : ∀ i, wmin i = ⟨0, hmc_pos i⟩ := by
      intro i
      have hpos : 0 < ∑ w ∈ Finset.univ.filter (fun w : G => w i = ⟨0, hmc_pos i⟩), πalg w := by
        rw [hπalg_marg i ⟨0, hmc_pos i⟩]; exact hpm_pos i _
      have hex : ∃ w : G, w i = ⟨0, hmc_pos i⟩ ∧ 0 < πalg w := by
        by_contra hall; push Not at hall
        have hz : ∑ w ∈ Finset.univ.filter (fun w : G => w i = ⟨0, hmc_pos i⟩), πalg w = 0 :=
          Finset.sum_eq_zero fun w hw => le_antisymm (hall w (Finset.mem_filter.mp hw).2) (hπalg_nn w)
        linarith
      rcases hex with ⟨w, hwi, hwp⟩
      have hle := hwmin_le w (by simp [S_alg, hwp]) i
      rw [hwi] at hle
      exact le_antisymm hle (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
    have hwmax_top : ∀ i, wmax i = ⟨mc i - 1, by have := hmc_pos i; omega⟩ := by
      intro i
      let jmax : Fin (mc i) := ⟨mc i - 1, by have := hmc_pos i; omega⟩
      have hpos : 0 < ∑ w ∈ Finset.univ.filter (fun w : G => w i = jmax), πalg w := by
        rw [hπalg_marg i jmax]; exact hpm_pos i _
      have hex : ∃ w : G, w i = jmax ∧ 0 < πalg w := by
        by_contra hall; push Not at hall
        have hz : ∑ w ∈ Finset.univ.filter (fun w : G => w i = jmax), πalg w = 0 :=
          Finset.sum_eq_zero fun w hw => le_antisymm (hall w (Finset.mem_filter.mp hw).2) (hπalg_nn w)
        linarith
      rcases hex with ⟨w, hwi, hwp⟩
      have hge := hwmax_ge w (by simp [S_alg, hwp]) i
      rw [hwi] at hge
      exact le_antisymm (Fin.le_iff_val_le_val.mpr (by have := (wmax i).isLt; dsimp [jmax]; omega)) hge
    have hpt_le : pt wmin ≤ pt wmax := fun i =>
      (hxs_strict i).monotone (hwmin_le wmax hwmax_mem i)
    have hw0_icc : pt w0 ∈ Set.Icc (pt wmin) (pt wmax) := by
      refine ⟨fun i => (hxs_strict i).monotone ?_, fun i => (hxs_strict i).monotone ?_⟩
      · rw [hwmin_zero i]; exact Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
      · rw [hwmax_top i]; exact Fin.le_iff_val_le_val.mpr (by have := (w0 i).isLt; dsimp only; omega)
    have heither : g (pt wmin) = ⊤ ∨ g (pt wmax) = ⊤ := by
      by_contra hboth
      push Not at hboth
      exact supermod_convex_box_ne_top W U V v0 b x hsm hbot hpt_le hboth.1 hboth.2
        n (pt w0) hw0_icc (by exact le_trans (Finset.card_le_univ _) (by simp)) hw0_top
    have hrhs_top : ∑ w : G, (πalg w : EReal) * g (pt w) = ⊤ := by
      rcases heither with hmin_top | hmax_top
      · have hsplit := Finset.add_sum_erase Finset.univ
          (fun w : G => (πalg w : EReal) * g (pt w)) (Finset.mem_univ wmin)
        rw [← hsplit, hmin_top, EReal.mul_top_of_pos (EReal.coe_pos.mpr hwmin_pos),
          EReal.top_add_of_ne_bot (ereal_sum_ne_bot _ _ fun w _ =>
            ereal_mul_ne_bot_of_nonneg (hπalg_nn w) (hbot _))]
      · have hsplit := Finset.add_sum_erase Finset.univ
          (fun w : G => (πalg w : EReal) * g (pt w)) (Finset.mem_univ wmax)
        rw [← hsplit, hmax_top, EReal.mul_top_of_pos (EReal.coe_pos.mpr hwmax_pos),
          EReal.top_add_of_ne_bot (ereal_sum_ne_bot _ _ fun w _ =>
            ereal_mul_ne_bot_of_nonneg (hπalg_nn w) (hbot _))]
    rw [hrhs_top]; exact le_top
  · -- Finite case: g (pt w) ≠ ⊤ for all w ∈ G
    push Not at htop
    let proj : (Fin n → ℝ) → (Fin n → ℝ) := fun z i => xs i (proj1d (hmc_pos i) (xs i) (z i))
    have hproj_mem : ∀ z : Fin n → ℝ, ∃ w : G, proj z = pt w := fun z =>
      ⟨fun i => proj1d (hmc_pos i) (xs i) (z i), rfl⟩
    have hproj_self : ∀ w : G, proj (pt w) = pt w := fun w => by
      funext i; dsimp [proj, pt]; rw [proj1d_self (hmc_pos i) (hxs_strict i)]
    have hproj_inf : ∀ z1 z2 : Fin n → ℝ, proj (z1 ⊓ z2) = proj z1 ⊓ proj z2 := fun z1 z2 => by
      funext i
      exact ((hxs_strict i).monotone.comp (proj1d_mono (hmc_pos i) (xs i))).map_min
    have hproj_sup : ∀ z1 z2 : Fin n → ℝ, proj (z1 ⊔ z2) = proj z1 ⊔ proj z2 := fun z1 z2 => by
      funext i
      exact ((hxs_strict i).monotone.comp (proj1d_mono (hmc_pos i) (xs i))).map_max
    let f : (Fin n → ℝ) → ℝ := fun z => (g (proj z)).toReal
    have hf_eq : ∀ z : Fin n → ℝ, (f z : EReal) = g (proj z) := fun z => by
      obtain ⟨w, hw⟩ := hproj_mem z
      dsimp [f]; rw [hw]; exact EReal.coe_toReal (htop w) (hbot _)
    have hf_sm : MDPFinance.StructuredModels.SupermodularOn Set.univ (fun z => (f z : EReal)) := by
      intro z1 _ z2 _
      simp only [hf_eq, hproj_inf, hproj_sup]
      exact hsm (proj z1) (Set.mem_univ _) (proj z2) (Set.mem_univ _)
    obtain ⟨πopt, hπopt_nn, hπopt_sum, hπopt_marg, hπopt_max, hπopt_chain, _⟩ :=
      (SupermodDRO.proposition_2 f).mp hf_sm mc xs pm hmc_pos hxs_strict hpm_pos hpm_sum
    have hπopt_chain_idx : ∀ w w' : G, 0 < πopt w → 0 < πopt w' → w ≤ w' ∨ w' ≤ w := by
      intro w w' hw hw'
      rcases hπopt_chain w w' hw hw' with hle | hle
      · left; intro i; exact (hxs_strict i).le_iff_le.mp (hle i)
      · right; intro i; exact (hxs_strict i).le_iff_le.mp (hle i)
    have heq_alg_opt : πalg = πopt :=
      chain_coupling_unique hn mc _ πalg πopt le_rfl hπalg_nn hπopt_nn
        (fun i j => (hπalg_marg i j).trans (hπopt_marg i j).symm) hπalg_chain hπopt_chain_idx
    have hreal_le : ∑ w : G, πstar w * f (pt w) ≤ ∑ w : G, πalg w * f (pt w) := by
      rw [heq_alg_opt]
      exact hπopt_max πstar hπstar_nn hπstar_sum hπstar_marg
    have hconv_ereal : ∀ φ : G → ℝ,
        ∑ w : G, (φ w : EReal) * g (pt w) = ((∑ w : G, φ w * f (pt w) : ℝ) : EReal) := by
      intro φ
      rw [ereal_coe_sum]
      apply Finset.sum_congr rfl
      intro w _
      rw [EReal.coe_mul, hf_eq (pt w), hproj_self w]
    rw [hconv_ereal πstar, hconv_ereal πalg, EReal.coe_le_coe_iff]
    exact hreal_le
