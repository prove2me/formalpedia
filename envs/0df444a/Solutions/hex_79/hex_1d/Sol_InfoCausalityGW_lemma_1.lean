-- Prove2me | solution 1 for InfoCausalityGW.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:29:44.738544+00:00
-- url     : https://prove2.me/submissions/19e4f5d8-7a7d-4498-a158-52a859b27dfe

import Mathlib
import Definitions.hex_1c.hex_f7.Def_InfoCausalityGW_Boxworld

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

open InfoCausalityGW
open scoped BigOperators
open Classical

namespace T2

section Gam

variable {B : Type} [Fintype B]

/-- `Γ(u) = ∑_b u_b log₂ (Σu / u_b)` (unnormalized entropy). -/
noncomputable def Gam (u : B → ℝ) : ℝ := ∑ b, -(u b * Real.logb 2 (u b / ∑ b', u b'))

lemma gibbs (a w : B → ℝ) (ha : ∀ c, 0 ≤ a c) (hw : ∀ c, 0 ≤ w c)
    (hsupp : ∀ c, 0 < a c → 0 < w c) :
    ∑ c, a c * Real.logb 2 (w c / a c) ≤ ((∑ c, w c) - ∑ c, a c) / Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_le_sum
  intro c _
  rcases (ha c).eq_or_lt with h | h
  · rw [← h]; simp; exact div_nonneg (hw c) hl2.le
  · have hwc := hsupp c h
    rw [Real.logb, mul_div_assoc', div_le_div_iff_of_pos_right hl2]
    have := Real.log_le_sub_one_of_pos (div_pos hwc h)
    have e : a c * (w c / a c - 1) = w c - a c := by field_simp
    nlinarith

lemma Gam_nonneg_zero (u : B → ℝ) (hu : ∀ b, 0 ≤ u b) (h0 : ∑ b, u b = 0) : Gam u = 0 := by
  have : ∀ b, u b = 0 := fun b => (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hu b)).mp h0 b
    (Finset.mem_univ b)
  unfold Gam
  simp [this]

lemma Gam_smul (u : B → ℝ) (l : ℝ) (hl : 0 ≤ l) : Gam (fun b => l * u b) = l * Gam u := by
  rcases hl.eq_or_lt with h | h
  · rw [← h]; unfold Gam; simp
  · unfold Gam
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [← Finset.mul_sum, mul_div_mul_left _ _ h.ne']
    ring

lemma Gam_add (u v : B → ℝ) (hu : ∀ b, 0 ≤ u b) (hv : ∀ b, 0 ≤ v b) :
    Gam u + Gam v ≤ Gam (fun b => u b + v b) := by
  set S := ∑ b, u b with hS
  set T := ∑ b, v b with hT
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun b _ => hu b)
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun b _ => hv b)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hST : ∑ b, (u b + v b) = S + T := by rw [Finset.sum_add_distrib]
  -- key: ∑ u log(u/S) ≥ ∑ u log((u+v)/(S+T))
  have key : ∀ (u v : B → ℝ), (∀ b, 0 ≤ u b) → (∀ b, 0 ≤ v b) →
      ∑ b, u b * Real.logb 2 ((u b + v b) / ((∑ b, u b) + ∑ b, v b)) ≤
        ∑ b, u b * Real.logb 2 (u b / ∑ b, u b) := by
    intro u v hu hv
    set S := ∑ b, u b
    set T := ∑ b, v b
    have hS0 : 0 ≤ S := Finset.sum_nonneg (fun b _ => hu b)
    have hT0 : 0 ≤ T := Finset.sum_nonneg (fun b _ => hv b)
    rcases hS0.eq_or_lt with hS | hS
    · have : ∀ b, u b = 0 := fun b =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hu b)).mp hS.symm b (Finset.mem_univ b)
      simp [this]
    · have hg := gibbs u (fun b => S * (u b + v b) / (S + T)) hu
        (fun b => by have := hu b; have := hv b; positivity)
        (fun b hb => by have := hv b; positivity)
      have hsum : ∑ b, S * (u b + v b) / (S + T) = S := by
        rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib]
        rw [show (∑ b, u b) + ∑ b, v b = S + T from rfl]
        field_simp
      rw [hsum, sub_self, zero_div] at hg
      have : ∀ b, u b * Real.logb 2 ((u b + v b) / (S + T)) - u b * Real.logb 2 (u b / S) =
          u b * Real.logb 2 (S * (u b + v b) / (S + T) / u b) := by
        intro b
        rcases (hu b).eq_or_lt with h | h
        · rw [← h]; simp
        · have hv' := hv b
          rw [← mul_sub, ← Real.logb_div (by positivity) (by positivity)]
          congr 2
          field_simp
      have h2 : ∑ b, (u b * Real.logb 2 ((u b + v b) / (S + T)) - u b * Real.logb 2 (u b / S)) ≤ 0 := by
        rw [Finset.sum_congr rfl (fun b _ => this b)]
        exact hg
      rw [Finset.sum_sub_distrib] at h2
      linarith
  have k1 := key u v hu hv
  have k2 := key v u hv hu
  have e3 : ∀ b, (v b + u b) / ((∑ b, v b) + ∑ b, u b) = (u b + v b) / ((∑ b, u b) + ∑ b, v b) := by
    intro b
    rw [add_comm (v b), add_comm (∑ b, v b)]
  simp only [e3] at k2
  unfold Gam
  have hST' : ∑ b, (u b + v b) = (∑ b, u b) + ∑ b, v b := Finset.sum_add_distrib
  rw [hST']
  have : ∑ b, -((u b + v b) * Real.logb 2 ((u b + v b) / ((∑ b, u b) + ∑ b, v b))) =
      -(∑ b, u b * Real.logb 2 ((u b + v b) / ((∑ b, u b) + ∑ b, v b))) -
        ∑ b, v b * Real.logb 2 ((u b + v b) / ((∑ b, u b) + ∑ b, v b)) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    ring
  rw [this]
  simp only [Finset.sum_neg_distrib]
  linarith

lemma Gam_sum {ι : Type} (s : Finset ι) (u : ι → B → ℝ) (hu : ∀ i b, 0 ≤ u i b) :
    ∑ i ∈ s, Gam (u i) ≤ Gam (fun b => ∑ i ∈ s, u i b) := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold Gam; simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have h := Gam_add (u i) (fun b => ∑ j ∈ s, u j b) (hu i)
      (fun b => Finset.sum_nonneg (fun j _ => hu j b))
    have e : (fun b => ∑ j ∈ insert i s, u j b) = fun b => u i b + ∑ j ∈ s, u j b := by
      funext b; rw [Finset.sum_insert hi]
    rw [e]
    linarith

lemma Gam_eq_ent (u : B → ℝ) (hu : ∀ b, 0 ≤ u b) :
    Gam u = (∑ b, u b) * FuchsVdGraaf.entropy (fun b => u b / ∑ b', u b') := by
  rcases (Finset.sum_nonneg (fun b _ => hu b) : (0 : ℝ) ≤ ∑ b, u b).eq_or_lt with h | h
  · rw [Gam_nonneg_zero u hu h.symm, ← h, zero_mul]
  · unfold Gam FuchsVdGraaf.entropy
    rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    field_simp

end Gam

lemma Gam_alt {B : Type} [Fintype B] (u : B → ℝ) (hu : ∀ b, 0 ≤ u b) :
    Gam u = -(∑ b, u b * Real.logb 2 (u b)) + (∑ b, u b) * Real.logb 2 (∑ b, u b) := by
  rcases (Finset.sum_nonneg (fun b _ => hu b) : (0 : ℝ) ≤ ∑ b, u b).eq_or_lt with h | h
  · have h0 : ∀ b, u b = 0 := fun b =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hu b)).mp h.symm b (Finset.mem_univ b)
    unfold Gam; simp [h0]
  · unfold Gam
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rcases (hu b).eq_or_lt with hb | hb
    · rw [← hb]; simp
    · rw [Real.logb_div hb.ne' h.ne']
      ring


section Tool

variable {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

lemma law_marg (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (y : β) :
    law p Y y = ∑ x, law p (fun ω => (X ω, Y ω)) (x, y) := by
  unfold law
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases h : Y ω = y
  · rw [if_pos h, Finset.sum_eq_single (X ω)]
    · simp [h]
    · intro b _ hb
      rw [if_neg]
      intro h'
      apply hb
      exact (Prod.mk.inj h').1.symm
    · simp
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg]
    intro h'
    exact h (Prod.mk.inj h').2

lemma law_nonneg (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (a : α) : 0 ≤ law p X a := by
  unfold law
  exact Finset.sum_nonneg (fun ω _ => by split_ifs <;> simp [hp])

lemma condEnt_gam (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (Y : Ω → β) :
    condEnt p X Y = ∑ y, Gam (fun x => law p (fun ω => (X ω, Y ω)) (x, y)) := by
  unfold condEnt ent FuchsVdGraaf.entropy
  rw [Fintype.sum_prod_type_right]
  have hm : ∀ y, law p Y y = ∑ x, law p (fun ω => (X ω, Y ω)) (x, y) := law_marg p X Y
  simp only [hm]
  rw [show (-∑ y, ∑ x, law p (fun ω => (X ω, Y ω)) (x, y) * Real.logb 2 (law p (fun ω => (X ω, Y ω)) (x, y))) -
      -∑ y, (∑ x, law p (fun ω => (X ω, Y ω)) (x, y)) * Real.logb 2 (∑ x, law p (fun ω => (X ω, Y ω)) (x, y)) =
      ∑ y, (-(∑ x, law p (fun ω => (X ω, Y ω)) (x, y) * Real.logb 2 (law p (fun ω => (X ω, Y ω)) (x, y))) +
        (∑ x, law p (fun ω => (X ω, Y ω)) (x, y)) * Real.logb 2 (∑ x, law p (fun ω => (X ω, Y ω)) (x, y))) by
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]; ring]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Gam_alt _ (fun x => law_nonneg p hp _ _)]

lemma Gam_nonneg {B : Type} [Fintype B] (u : B → ℝ) (hu : ∀ b, 0 ≤ u b) : 0 ≤ Gam u := by
  unfold Gam
  apply Finset.sum_nonneg
  intro b _
  have hS : u b ≤ ∑ b', u b' := Finset.single_le_sum (fun b' _ => hu b') (Finset.mem_univ b)
  rcases (hu b).eq_or_lt with h | h
  · rw [← h]; simp
  · have : Real.logb 2 (u b / ∑ b', u b') ≤ 0 := by
      apply Real.logb_nonpos (by norm_num) (div_nonneg (hu b) (le_trans (hu b) hS))
      rw [div_le_one (lt_of_lt_of_le h hS)]
      exact hS
    nlinarith

lemma condEnt_nonneg (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (Y : Ω → β) :
    0 ≤ condEnt p X Y := by
  rw [condEnt_gam p hp]
  exact Finset.sum_nonneg (fun y _ => Gam_nonneg _ (fun x => law_nonneg p hp _ _))

lemma law_comp {δ : Type} [Fintype δ] [DecidableEq δ] (p : Ω → ℝ) (W : Ω → δ) (F : δ → α) (a : α) :
    law p (fun ω => F (W ω)) a = ∑ w, if F w = a then law p W w else 0 := by
  unfold law
  rw [show (∑ w, if F w = a then ∑ ω, (if W ω = w then p ω else 0) else 0) =
      ∑ w, ∑ ω, (if F w = a ∧ W ω = w then p ω else 0) by
    refine Finset.sum_congr rfl (fun w _ => ?_)
    by_cases h : F w = a
    · rw [if_pos h]
      refine Finset.sum_congr rfl (fun ω _ => ?_)
      simp [h]
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro ω _
      simp [h]]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  rw [Finset.sum_eq_single (W ω)]
  · by_cases h : F (W ω) = a
    · simp [h]
    · simp [h]
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb h.2.symm
  · simp

lemma condEnt_coarsen (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (Y : Ω → β) (g : β → γ) :
    condEnt p X Y ≤ condEnt p X (fun ω => g (Y ω)) := by
  classical
  rw [condEnt_gam p hp, condEnt_gam p hp]
  have hlaw : ∀ x z, law p (fun ω => (X ω, g (Y ω))) (x, z) =
      ∑ y ∈ Finset.univ.filter (fun y => g y = z), law p (fun ω => (X ω, Y ω)) (x, y) := by
    intro x z
    have := law_comp p (fun ω => (X ω, Y ω)) (fun w => (w.1, g w.2)) (x, z)
    simp only at this
    rw [this, Finset.sum_filter, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases h : g y = z
      · simp [h]
      · simp [h]
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro y _
      rw [if_neg]
      intro h
      exact hb (Prod.mk.inj h).1
    · simp
  simp only [hlaw]
  calc ∑ y, Gam (fun x => law p (fun ω => (X ω, Y ω)) (x, y))
      = ∑ z, ∑ y ∈ Finset.univ.filter (fun y => g y = z), Gam (fun x => law p (fun ω => (X ω, Y ω)) (x, y)) := by
        rw [Finset.sum_fiberwise]
    _ ≤ ∑ z, Gam (fun x => ∑ y ∈ Finset.univ.filter (fun y => g y = z), law p (fun ω => (X ω, Y ω)) (x, y)) := by
        apply Finset.sum_le_sum
        intro z _
        exact Gam_sum _ (fun y x => law p (fun ω => (X ω, Y ω)) (x, y)) (fun y x => law_nonneg p hp _ _)

lemma ent_eq_sum (p : Ω → ℝ) (X : Ω → α) :
    ent p X = -∑ ω, p ω * Real.logb 2 (law p X (X ω)) := by
  unfold ent FuchsVdGraaf.entropy
  congr 1
  conv_lhs => arg 2; ext a; rw [show law p X a = ∑ ω, if X ω = a then p ω else 0 from rfl]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  rw [Finset.sum_eq_single (X ω)]
  · rw [if_pos rfl]
    rfl
  · intro b _ hb; rw [if_neg (Ne.symm hb), zero_mul]
  · simp

lemma ent_equiv {α' : Type} [Fintype α'] [DecidableEq α'] (p : Ω → ℝ) (X : Ω → α) (X' : Ω → α')
    (h : ∀ ω ω', X ω = X ω' ↔ X' ω = X' ω') : ent p X = ent p X' := by
  rw [ent_eq_sum, ent_eq_sum]
  congr 1
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  congr 2
  unfold law
  refine Finset.sum_congr rfl (fun ω' _ => ?_)
  by_cases h1 : X ω' = X ω
  · rw [if_pos h1, if_pos ((h ω' ω).mp h1)]
  · rw [if_neg h1, if_neg (fun h2 => h1 ((h ω' ω).mpr h2))]

lemma condEnt_congr {Ω' : Type} [Fintype Ω'] (p : Ω → ℝ) (q : Ω' → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hq : ∀ ω, 0 ≤ q ω) (X : Ω → α) (Y : Ω → β) (X' : Ω' → α) (Y' : Ω' → β)
    (h : law p (fun ω => (X ω, Y ω)) = law q (fun ω => (X' ω, Y' ω))) :
    condEnt p X Y = condEnt q X' Y' := by
  rw [condEnt_gam p hp, condEnt_gam q hq, h]

end Tool

section Chain

variable {Ω γ : Type} [Fintype Ω] [Fintype γ] [DecidableEq γ]

def pre {m k : ℕ} (j : ℕ) (r : Fin m → Fin k) : Fin m → Option (Fin k) :=
  fun l => if l.val < j then some (r l) else none

lemma prefixOf_eq {m k : ℕ} (r : Fin m → Fin k) (s : Fin m) : prefixOf r s = pre s.val r := by
  funext l
  simp only [prefixOf, pre, Fin.lt_iff_val_lt_val]

lemma pre_step {m k : ℕ} (r r' : Fin m → Fin k) (i : Fin m) :
    (r i = r' i ∧ pre i.val r = pre i.val r') ↔ pre (i.val + 1) r = pre (i.val + 1) r' := by
  constructor
  · rintro ⟨h1, h2⟩
    funext l
    simp only [pre]
    by_cases hl : l.val < i.val
    · have := congrFun h2 l
      simp only [pre, if_pos hl] at this
      rw [if_pos (by omega), if_pos (by omega)]
      exact this
    · by_cases hli : l.val = i.val
      · have : l = i := Fin.ext hli
        subst this
        rw [if_pos (by omega), if_pos (by omega), h1]
      · rw [if_neg (by omega), if_neg (by omega)]
  · intro h
    constructor
    · have := congrFun h i
      simp only [pre, if_pos (Nat.lt_succ_self _)] at this
      exact Option.some_injective _ this
    · funext l
      have := congrFun h l
      simp only [pre] at this ⊢
      by_cases hl : l.val < i.val
      · rw [if_pos hl, if_pos hl]
        rw [if_pos (by omega), if_pos (by omega)] at this
        exact this
      · rw [if_neg hl, if_neg hl]

theorem chain (p : Ω → ℝ) {m k : ℕ} (R : Ω → (Fin m → Fin k)) (Z : Ω → γ) :
    condEnt p R Z = ∑ i : Fin m, condEnt p (fun ω => R ω i) (fun ω => (prefixOf (R ω) i, Z ω)) := by
  set E : ℕ → ℝ := fun j => ent p (fun ω => (pre j (R ω), Z ω)) with hE
  have hA : ∀ i : Fin m, ent p (fun ω => (R ω i, (prefixOf (R ω) i, Z ω))) = E (i.val + 1) := by
    intro i
    apply ent_equiv
    intro ω ω'
    simp only [prefixOf_eq, Prod.mk.injEq]
    rw [← pre_step]
    tauto
  have hB : ∀ i : Fin m, ent p (fun ω => (prefixOf (R ω) i, Z ω)) = E i.val := by
    intro i
    simp only [prefixOf_eq, hE]
  have hterm : ∀ i : Fin m, condEnt p (fun ω => R ω i) (fun ω => (prefixOf (R ω) i, Z ω)) =
      E (i.val + 1) - E i.val := by
    intro i
    unfold condEnt
    rw [hA i, hB i]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [Fin.sum_univ_eq_sum_range (fun j => E (j + 1) - E j) m, Finset.sum_range_sub]
  have hEm : E m = ent p (fun ω => (R ω, Z ω)) := by
    apply ent_equiv
    intro ω ω'
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨funext fun l => ?_, h2⟩
      have := congrFun h1 l
      simp only [pre, if_pos l.isLt] at this
      exact Option.some_injective _ this
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1], h2⟩
  have hE0 : E 0 = ent p Z := by
    apply ent_equiv
    intro ω ω'
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨-, h2⟩; exact h2
    · intro h2
      refine ⟨funext fun l => ?_, h2⟩
      simp [pre]
  rw [hEm, hE0]
  rfl

end Chain

section L1

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
  [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB]

variable {n k d' : ℕ}

lemma sum_inst {α : Type} (i1 i2 : Fintype α) (f : α → ℝ) :
    (@Finset.univ α i1).sum f = (@Finset.univ α i2).sum f := by
  have : i1 = i2 := Subsingleton.elim _ _
  subst this
  rfl

/-- The conditional (unnormalized) ghost state for Alice's output `a` at input `x`. -/
def ωA (QB : ExtBehavior n IB IA OB OA) (a : OA) (x : IA) : (Fin (n + 1) → OB) × (Fin (n + 1) → IB) → ℝ :=
  fun t => QB t.1 a t.2 x

/-- A nonnegative table with input-independent mass `c` and multi-no-signalling marginals is
`c` times a multi-state; effects of a measurement are nonnegative on it and sum to `c`. -/
lemma meas_scaled {N : ℕ} (f : Fin N → (Fin (n + 1) → OB) × (Fin (n + 1) → IB) → ℝ)
    (hf : IsMeasurement (MultiStates (Fin (n + 1)) IB OB) f)
    (ω : (Fin (n + 1) → OB) × (Fin (n + 1) → IB) → ℝ) (c : ℝ)
    (h0 : ∀ t, 0 ≤ ω t) (h1 : ∀ x, ∑ a, ω (a, x) = c)
    (h2 : ∀ (S : Finset (Fin (n + 1))) (x x' : Fin (n + 1) → IB), (∀ i ∈ S, x i = x' i) →
      ∀ a₀ : Fin (n + 1) → OB,
        ∑ a, (if ∀ i ∈ S, a i = a₀ i then ω (a, x) else 0) =
          ∑ a, (if ∀ i ∈ S, a i = a₀ i then ω (a, x') else 0)) :
    (∀ kk, 0 ≤ pairing (f kk) ω) ∧ ∑ kk, pairing (f kk) ω = c := by
  have hc0 : 0 ≤ c := by
    rw [← h1 (fun _ => Classical.arbitrary IB)]
    exact Finset.sum_nonneg (fun a _ => h0 _)
  rcases hc0.eq_or_lt with hc | hc
  · -- ω = 0
    have hz : ∀ t, ω t = 0 := by
      intro t
      have := h1 t.2
      rw [← hc] at this
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => h0 _)).mp this t.1 (Finset.mem_univ _)
    have hp : ∀ kk, pairing (f kk) ω = 0 := by
      intro kk; unfold pairing; simp [hz]
    exact ⟨fun kk => by rw [hp kk], by simp [hp, ← hc]⟩
  · set ω' := fun t => ω t / c with hω'
    have hmem : ω' ∈ MultiStates (Fin (n + 1)) IB OB := by
      refine ⟨fun t => div_nonneg (h0 t) hc.le, fun x => ?_, fun S x x' hS a₀ => ?_⟩
      · rw [hω']; simp only; rw [← Finset.sum_div]
        rw [sum_inst _ _ (fun a => ω (a, x)), h1 x, div_self hc.ne']
      · rw [hω']
        simp only
        have e : ∀ x, ∑ a, (if ∀ i ∈ S, a i = a₀ i then ω (a, x) / c else 0) =
            (∑ a, (if ∀ i ∈ S, a i = a₀ i then ω (a, x) else 0)) / c := by
          intro x; rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun a _ => ?_); split_ifs <;> simp
        rw [sum_inst _ _ (fun a => if ∀ i ∈ S, a i = a₀ i then ω (a, x) / c else 0),
          sum_inst _ _ (fun a => if ∀ i ∈ S, a i = a₀ i then ω (a, x') / c else 0)]
        rw [e, e, h2 S x x' hS a₀]
    have hlin : ∀ kk, pairing (f kk) ω = c * pairing (f kk) ω' := by
      intro kk
      unfold pairing
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [hω']; simp only; field_simp
    refine ⟨fun kk => ?_, ?_⟩
    · rw [hlin]; exact mul_nonneg hc.le ((hf.1 kk) ω' hmem).1
    · simp only [hlin, ← Finset.mul_sum, hf.2 ω' hmem, mul_one]

/-- Alice's conditional mass `c(a|x) = ∑_b QB(b, a | y, x)` (independent of `y`). -/
noncomputable def cA (QB : ExtBehavior n IB IA OB OA) (a : OA) (x : IA) : ℝ :=
  ∑ b, QB b a (fun _ => Classical.arbitrary IB) x

lemma ωA_props (QB : ExtBehavior n IB IA OB OA) (hQB : IsMultiNS QB) (a : OA) (x : IA) :
    (∀ t, 0 ≤ ωA QB a x t) ∧ (∀ y, ∑ b, ωA QB a x (b, y) = cA QB a x) ∧
    (∀ (S : Finset (Fin (n + 1))) (y y' : Fin (n + 1) → IB), (∀ i ∈ S, y i = y' i) →
      ∀ b₀ : Fin (n + 1) → OB,
        ∑ b, (if ∀ i ∈ S, b i = b₀ i then ωA QB a x (b, y) else 0) =
          ∑ b, (if ∀ i ∈ S, b i = b₀ i then ωA QB a x (b, y') else 0)) := by
  refine ⟨fun t => hQB.1 _ _ _ _, fun y => ?_, fun S y y' hS b₀ => ?_⟩
  · unfold ωA cA
    have := hQB.2.2.1 ∅ y (fun _ => Classical.arbitrary IB) (by simp) (fun _ => Classical.arbitrary OB) a x
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, if_true] at this
    convert this using 1 <;> first | exact sum_inst _ _ _ | rfl
  · unfold ωA
    have := hQB.2.2.1 S y y' hS b₀ a x
    convert this using 1 <;> first | exact sum_inst _ _ _ | rfl

/-- Bob's ghost marginal `∑_a QB(b, a | y, x)` does not depend on `x`. -/
lemma ghost_marg_indep (QB : ExtBehavior n IB IA OB OA) (hQB : IsMultiNS QB) (b : Fin (n + 1) → OB)
    (y : Fin (n + 1) → IB) (x x' : IA) : ∑ a, QB b a y x = ∑ a, QB b a y x' := by
  have := hQB.2.2.2 Finset.univ y y (fun _ _ => rfl) b x x'
  have e : ∀ x'', ∑ b', (if ∀ i ∈ Finset.univ, b' i = b i then ∑ a, QB b' a y x'' else 0) =
      ∑ a, QB b a y x'' := by
    intro x''
    rw [sum_inst _ (inferInstance) (fun b' => if ∀ i ∈ Finset.univ, b' i = b i then ∑ a, QB b' a y x'' else 0)]
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'
      rw [if_neg]
      intro h
      apply hb'
      funext i
      exact h i (Finset.mem_univ i)
    · simp
  rw [← e x, ← e x']
  convert this using 1 <;> first | exact sum_inst _ _ _ | rfl

lemma ωB_props (QB : ExtBehavior n IB IA OB OA) (hQB : IsMultiNS QB) (x : IA) :
    (∀ t : (Fin (n + 1) → OB) × (Fin (n + 1) → IB), 0 ≤ ∑ a, QB t.1 a t.2 x) ∧
    (∀ y, ∑ b, (fun t : (Fin (n + 1) → OB) × (Fin (n + 1) → IB) => ∑ a, QB t.1 a t.2 x) (b, y) = 1) ∧
    (∀ (S : Finset (Fin (n + 1))) (y y' : Fin (n + 1) → IB), (∀ i ∈ S, y i = y' i) →
      ∀ b₀ : Fin (n + 1) → OB,
        ∑ b, (if ∀ i ∈ S, b i = b₀ i then
          (fun t : (Fin (n + 1) → OB) × (Fin (n + 1) → IB) => ∑ a, QB t.1 a t.2 x) (b, y) else 0) =
          ∑ b, (if ∀ i ∈ S, b i = b₀ i then
          (fun t : (Fin (n + 1) → OB) × (Fin (n + 1) → IB) => ∑ a, QB t.1 a t.2 x) (b, y') else 0)) := by
  refine ⟨fun t => Finset.sum_nonneg (fun a _ => hQB.1 _ _ _ _), fun y => ?_, fun S y y' hS b₀ => ?_⟩
  · have := hQB.2.1 y x
    simp only
    convert this using 1 <;> first | exact sum_inst _ _ _ | rfl
  · have := hQB.2.2.2 S y y' hS b₀ x x
    simp only
    convert this using 1 <;> first | exact sum_inst _ _ _ | rfl

lemma margA_eq_cA (P : Behavior IA IB OA OB) (QB : ExtBehavior n IB IA OB OA) (hQB : IsMultiNS QB)
    (hext : IsExtensionOf QB P.swap) (a : OA) (x : IA) : margA P a x = cA QB a x := by
  have h1 : ∀ y, ∑ b, P a b x y = cA QB a x := by
    intro y
    have e : ∀ b₀, P a b₀ x y = ∑ b, (if b 0 = b₀ then QB b a (fun _ => y) x else 0) := by
      intro b₀
      have := hext b₀ a (fun _ => y) x
      simp only [Behavior.swap] at this
      rw [← this]
      try exact sum_inst _ _ _
    simp only [e]
    rw [Finset.sum_comm]
    have : ∀ b : Fin (n + 1) → OB, ∑ b₀, (if b 0 = b₀ then QB b a (fun _ => y) x else 0) = QB b a (fun _ => y) x := by
      intro b; rw [Finset.sum_ite_eq]; simp
    simp only [this]
    exact (ωA_props QB hQB a x).2.1 (fun _ => y)
  unfold margA
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card IB : ℝ) ≠ 0 := by
    have := Fintype.card_pos (α := IB); exact_mod_cast this.ne'
  field_simp

end L1

section Core

variable {C A M K : Type} [Fintype C] [Fintype A] [Fintype M] [Fintype K]
  [DecidableEq C] [DecidableEq A] [DecidableEq M] [DecidableEq K]

theorem core_ineq (pR : C → ℝ) (mA : C → A → ℝ) (ch : C → A → M → ℝ) (e : C → A → M → K → ℝ)
    (g : M → K → ℝ)
    (hpR : ∀ r, 0 ≤ pR r) (hpR1 : ∑ r, pR r = 1)
    (hmA1 : ∀ r, ∑ a, mA r a = 1) (hch0 : ∀ r a m, 0 ≤ ch r a m) (hch1 : ∀ r a, ∑ m, ch r a m = 1)
    (he0 : ∀ r a m kk, 0 ≤ e r a m kk) (he1 : ∀ r a m, ∑ kk, e r a m kk = mA r a)
    (hg : ∀ r m kk, ∑ a, e r a m kk = g m kk) (hg1 : ∀ m, ∑ kk, g m kk = 1) :
    let Pj : C × A × M × K → ℝ := fun ω => pR ω.1 * ch ω.1 ω.2.1 ω.2.2.1 * e ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
    ent Pj (fun ω => ω.1) - mi Pj (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2.1) ≤
      condEnt Pj (fun ω => ω.1) (fun ω => (ω.2.2.1, ω.2.2.2)) := by
  intro Pj
  obtain ⟨r0⟩ : Nonempty C := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hpR1
    exact zero_ne_one hpR1
  have hmA0 : ∀ r a, 0 ≤ mA r a := by
    intro r a
    obtain ⟨m0⟩ : Nonempty M := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := hch1 r a
      rw [Finset.univ_eq_empty, Finset.sum_empty] at this
      exact zero_ne_one this
    rw [← he1 r a m0]
    exact Finset.sum_nonneg (fun kk _ => he0 _ _ _ _)
  have hP0 : ∀ ω, 0 ≤ Pj ω := fun ω => mul_nonneg (mul_nonneg (hpR _) (hch0 _ _ _)) (he0 _ _ _ _)
  -- the (R, A, M') marginal
  have hRAM : ∀ r a m, ∑ kk, Pj (r, a, m, kk) = pR r * mA r a * ch r a m := by
    intro r a m
    simp only [Pj]
    rw [← Finset.mul_sum, he1]
    ring
  have hP1 : ∑ ω, Pj ω = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    have : ∀ r, ∑ a, ∑ m, ∑ kk, Pj (r, a, m, kk) = pR r := by
      intro r
      simp only [hRAM]
      have : ∀ a, ∑ m, pR r * mA r a * ch r a m = pR r * mA r a := by
        intro a; rw [← Finset.mul_sum, hch1, mul_one]
      simp only [this]
      rw [← Finset.mul_sum, hmA1, mul_one]
    simp only [this, hpR1]
  -- laws
  set L1 := law Pj (fun ω => (ω.1, (ω.2.2.1, ω.2.2.2))) with hL1
  set L2 := law Pj (fun ω => (ω.2.2.1, ω.2.2.2)) with hL2
  set L3 := law Pj (fun ω => ω.1) with hL3
  set L4 := law Pj (fun ω => (ω.1, ω.2.1)) with hL4
  set L5 := law Pj (fun ω => ω.2.2.1) with hL5
  set L6 := law Pj (fun ω => ((ω.1, ω.2.1), ω.2.2.1)) with hL6
  have hl6 : ∀ r a m, L6 ((r, a), m) = pR r * mA r a * ch r a m := by
    intro r a m
    rw [hL6]
    unfold law
    rw [← hRAM]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single m]
        · simp
        · intro m' _ hm; apply Finset.sum_eq_zero; intro kk _; rw [if_neg]; intro h; exact hm (Prod.mk.inj h).2
        · simp
      · intro a' _ ha; apply Finset.sum_eq_zero; intro x _; rw [if_neg]; intro h
        exact ha (Prod.mk.inj (Prod.mk.inj h).1).2
      · simp
    · intro r' _ hr; apply Finset.sum_eq_zero; intro x _; rw [if_neg]; intro h
      exact hr (Prod.mk.inj (Prod.mk.inj h).1).1
    · simp
  have hl4 : ∀ r a, L4 (r, a) = pR r * mA r a := by
    intro r a
    have := law_marg Pj (fun ω => ω.2.2.1) (fun ω => (ω.1, ω.2.1)) (r, a)
    rw [hL4, law_marg Pj (fun ω => ω.2.2.1) (fun ω => (ω.1, ω.2.1)) (r, a)]
    have e6 : ∀ m, law Pj (fun ω => (ω.2.2.1, (ω.1, ω.2.1))) (m, (r, a)) = L6 ((r, a), m) := by
      intro m
      rw [hL6]
      unfold law
      refine Finset.sum_congr rfl (fun ω _ => ?_)
      congr 1
      apply propext
      constructor
      · intro h; rw [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
      · intro h; rw [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
    simp only [e6, hl6]
    rw [← Finset.mul_sum, hch1, mul_one]
  have hl3 : ∀ r, L3 r = pR r := by
    intro r
    rw [hL3, law_marg Pj (fun ω => ω.2.1) (fun ω => ω.1) r]
    have e4 : ∀ a, law Pj (fun ω => (ω.2.1, ω.1)) (a, r) = L4 (r, a) := by
      intro a
      rw [hL4]
      unfold law
      refine Finset.sum_congr rfl (fun ω _ => ?_)
      congr 1
      apply propext
      constructor
      · intro h; rw [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
      · intro h; rw [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
    simp only [e4, hl4]
    rw [← Finset.mul_sum, hmA1, mul_one]
  have hl12 : ∀ m kk, ∑ r, L1 (r, (m, kk)) = L2 (m, kk) := by
    intro m kk
    rw [hL2, law_marg Pj (fun ω => ω.1) (fun ω => (ω.2.2.1, ω.2.2.2)) (m, kk)]
  have hl5 : ∑ m, L5 m = 1 := by
    rw [hL5]
    unfold law
    rw [Finset.sum_comm, ← hP1]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    rw [Finset.sum_ite_eq]
    simp
  -- every law value at the sample point dominates the point mass
  have hge : ∀ {β : Type} [Fintype β] [DecidableEq β] (W : C × A × M × K → β) ω,
      Pj ω ≤ law Pj W (W ω) := by
    intro β _ _ W ω
    unfold law
    exact Finset.single_le_sum (f := fun ω' => if W ω' = W ω then Pj ω' else 0)
      (fun ω' _ => by split_ifs <;> simp [hP0]) (Finset.mem_univ ω) |>.trans_eq' (by simp)
  set w : C × A × M × K → ℝ := fun ω => Pj ω * L1 (ω.1, (ω.2.2.1, ω.2.2.2)) * L4 (ω.1, ω.2.1) *
    L5 ω.2.2.1 / (L2 (ω.2.2.1, ω.2.2.2) * L3 ω.1 * L6 ((ω.1, ω.2.1), ω.2.2.1)) with hw
  have hw0 : ∀ ω, 0 ≤ w ω := by
    intro ω
    rw [hw]
    simp only
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg (mul_nonneg (hP0 ω) (law_nonneg _ hP0 _ _)) (law_nonneg _ hP0 _ _))
        (law_nonneg _ hP0 _ _)
    · exact mul_nonneg (mul_nonneg (law_nonneg _ hP0 _ _) (law_nonneg _ hP0 _ _)) (law_nonneg _ hP0 _ _)
  have hpos : ∀ ω, 0 < Pj ω → 0 < L1 (ω.1, (ω.2.2.1, ω.2.2.2)) ∧ 0 < L2 (ω.2.2.1, ω.2.2.2) ∧
      0 < L3 ω.1 ∧ 0 < L4 (ω.1, ω.2.1) ∧ 0 < L5 ω.2.2.1 ∧ 0 < L6 ((ω.1, ω.2.1), ω.2.2.1) := by
    intro ω h
    exact ⟨lt_of_lt_of_le h (hge _ ω), lt_of_lt_of_le h (hge _ ω), lt_of_lt_of_le h (hge _ ω),
      lt_of_lt_of_le h (hge _ ω), lt_of_lt_of_le h (hge _ ω), lt_of_lt_of_le h (hge _ ω)⟩
  have hsupp : ∀ ω, 0 < Pj ω → 0 < w ω := by
    intro ω h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpos ω h
    rw [hw]
    simp only
    positivity
  -- the termwise identity
  have hterm : ∀ ω, Pj ω * (Real.logb 2 (L1 (ω.1, (ω.2.2.1, ω.2.2.2))) - Real.logb 2 (L2 (ω.2.2.1, ω.2.2.2)) -
      Real.logb 2 (L3 ω.1) + Real.logb 2 (L4 (ω.1, ω.2.1)) + Real.logb 2 (L5 ω.2.2.1) -
      Real.logb 2 (L6 ((ω.1, ω.2.1), ω.2.2.1))) = Pj ω * Real.logb 2 (w ω / Pj ω) := by
    intro ω
    rcases (hP0 ω).eq_or_lt with h | h
    · rw [← h]; ring
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpos ω h
      congr 1
      have : w ω / Pj ω = L1 (ω.1, (ω.2.2.1, ω.2.2.2)) * L4 (ω.1, ω.2.1) * L5 ω.2.2.1 /
          (L2 (ω.2.2.1, ω.2.2.2) * L3 ω.1 * L6 ((ω.1, ω.2.1), ω.2.2.1)) := by
        rw [hw]; simp only; field_simp
      rw [this, Real.logb_div (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity)]
      ring
  -- the bound on the total mass of w
  have hwV : ∀ ω, w ω ≤ e ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 * L1 (ω.1, (ω.2.2.1, ω.2.2.2)) * L5 ω.2.2.1 /
      L2 (ω.2.2.1, ω.2.2.2) := by
    intro ω
    rcases (hP0 ω).eq_or_lt with h | h
    · have : w ω = 0 := by rw [hw]; simp only; rw [← h]; simp
      rw [this]
      exact div_nonneg (mul_nonneg (mul_nonneg (he0 _ _ _ _) (law_nonneg _ hP0 _ _)) (law_nonneg _ hP0 _ _))
        (law_nonneg _ hP0 _ _)
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpos ω h
      have hpr : 0 < pR ω.1 := by have := h3; rw [hl3] at this; exact this
      have hma : 0 < mA ω.1 ω.2.1 := by
        have := h4; rw [hl4] at this; exact pos_of_mul_pos_right this (hpR _)
      have hc : 0 < ch ω.1 ω.2.1 ω.2.2.1 := by
        have := h6; rw [hl6] at this; exact pos_of_mul_pos_right this (mul_nonneg (hpR _) (hmA0 _ _))
      apply le_of_eq
      rw [hw]
      simp only
      rw [hl3, hl4, hl6]
      simp only [Pj]
      field_simp
  have hsumV : ∑ ω : C × A × M × K, e ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 * L1 (ω.1, (ω.2.2.1, ω.2.2.2)) * L5 ω.2.2.1 /
      L2 (ω.2.2.1, ω.2.2.2) ≤ 1 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    have step1 : ∀ r, ∑ a, ∑ m, ∑ kk, e r a m kk * L1 (r, (m, kk)) * L5 m / L2 (m, kk) =
        ∑ m, ∑ kk, g m kk * L1 (r, (m, kk)) * L5 m / L2 (m, kk) := by
      intro r
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun kk _ => ?_)
      rw [← hg r m kk]
      simp only [Finset.sum_div, Finset.sum_mul]
    simp only [step1]
    rw [Finset.sum_comm]
    have step2 : ∀ m, ∑ r, ∑ kk, g m kk * L1 (r, (m, kk)) * L5 m / L2 (m, kk) ≤ L5 m := by
      intro m
      rw [Finset.sum_comm]
      calc ∑ kk, ∑ r, g m kk * L1 (r, (m, kk)) * L5 m / L2 (m, kk)
          = ∑ kk, g m kk * L5 m * ((∑ r, L1 (r, (m, kk))) / L2 (m, kk)) := by
            refine Finset.sum_congr rfl (fun kk _ => ?_)
            rw [Finset.sum_div, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun r _ => ?_)
            ring
        _ ≤ ∑ kk, g m kk * L5 m * 1 := by
            apply Finset.sum_le_sum
            intro kk _
            apply mul_le_mul_of_nonneg_left
            · rw [hl12]
              rcases (law_nonneg Pj hP0 (fun ω => (ω.2.2.1, ω.2.2.2)) (m, kk)).eq_or_lt with h0 | h0
              · rw [hL2] at *; rw [← h0]; simp
              · rw [div_self h0.ne']
            · have hg0 : 0 ≤ g m kk := by
                rw [← hg r0 m kk]
                exact Finset.sum_nonneg (fun a _ => he0 _ _ _ _)
              exact mul_nonneg hg0 (law_nonneg _ hP0 _ _)
        _ = L5 m := by rw [← Finset.sum_mul, ← Finset.sum_mul, hg1, one_mul, mul_one]
    calc ∑ m, ∑ r, ∑ kk, g m kk * L1 (r, (m, kk)) * L5 m / L2 (m, kk) ≤ ∑ m, L5 m :=
          Finset.sum_le_sum (fun m _ => step2 m)
      _ = 1 := hl5
  have hsumw : ∑ ω, w ω ≤ 1 := le_trans (Finset.sum_le_sum (fun ω _ => hwV ω)) hsumV
  -- Gibbs
  have hgibbs := gibbs Pj w hP0 hw0 hsupp
  have hl2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hneg : ∑ ω, Pj ω * Real.logb 2 (w ω / Pj ω) ≤ 0 := by
    refine le_trans hgibbs ?_
    apply div_nonpos_of_nonpos_of_nonneg _ hl2pos.le
    rw [hP1]; linarith
  -- assemble
  have hsum : ∑ ω, Pj ω * (Real.logb 2 (L1 (ω.1, (ω.2.2.1, ω.2.2.2))) - Real.logb 2 (L2 (ω.2.2.1, ω.2.2.2)) -
      Real.logb 2 (L3 ω.1) + Real.logb 2 (L4 (ω.1, ω.2.1)) + Real.logb 2 (L5 ω.2.2.1) -
      Real.logb 2 (L6 ((ω.1, ω.2.1), ω.2.2.1))) ≤ 0 := by
    rw [Finset.sum_congr rfl (fun ω _ => hterm ω)]
    exact hneg
  unfold mi condEnt
  rw [ent_eq_sum Pj (fun ω => ω.1), ent_eq_sum Pj (fun ω => (ω.1, ω.2.1)), ent_eq_sum Pj (fun ω => ω.2.2.1),
    ent_eq_sum Pj (fun ω => ((ω.1, ω.2.1), ω.2.2.1)), ent_eq_sum Pj (fun ω => (ω.1, (ω.2.2.1, ω.2.2.2))),
    ent_eq_sum Pj (fun ω => (ω.2.2.1, ω.2.2.2))]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  rw [← hL1, ← hL2, ← hL3, ← hL4, ← hL5, ← hL6]
  linarith

end Core

section Final

variable {C A M K : Type} [Fintype C] [Fintype A] [Fintype M] [Fintype K]
  [DecidableEq C] [DecidableEq A] [DecidableEq M] [DecidableEq K]

lemma law_push {Ω Ω' β : Type} [Fintype Ω] [Fintype Ω'] [DecidableEq Ω'] [Fintype β] [DecidableEq β]
    (p : Ω → ℝ) (φ : Ω → Ω') (F : Ω' → β) :
    law p (fun ω => F (φ ω)) = law (law p φ) F := by
  funext z
  rw [law_comp p φ F z]
  rfl

lemma law_fst3 (Pj : C × A × M × K → ℝ) (r : C) (a : A) (m : M) :
    law Pj (fun ω => (ω.1, ω.2.1, ω.2.2.1)) (r, a, m) = ∑ kk, Pj (r, a, m, kk) := by
  unfold law
  rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single m]
      · simp
      · intro m' _ hm; apply Finset.sum_eq_zero; intro kk _; rw [if_neg]; intro h
        exact hm (Prod.mk.inj (Prod.mk.inj h).2).2
      · simp
    · intro a' _ ha; apply Finset.sum_eq_zero; intro x _; rw [if_neg]; intro h
      exact ha (Prod.mk.inj (Prod.mk.inj h).2).1
    · simp
  · intro r' _ hr; apply Finset.sum_eq_zero; intro x _; rw [if_neg]; intro h
    exact hr (Prod.mk.inj h).1
  · simp

lemma law_drop2 (Pj : C × A × M × K → ℝ) (r : C) (m : M) (kk : K) :
    law Pj (fun ω => (ω.1, ω.2.2.1, ω.2.2.2)) (r, m, kk) = ∑ a, Pj (r, a, m, kk) := by
  unfold law
  rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Fintype.sum_prod_type, Finset.sum_eq_single m]
    · rw [Finset.sum_eq_single kk]
      · simp
      · intro kk' _ hk; rw [if_neg]; intro h; exact hk (Prod.mk.inj (Prod.mk.inj h).2).2
      · simp
    · intro m' _ hm; apply Finset.sum_eq_zero; intro kk' _; rw [if_neg]; intro h
      exact hm (Prod.mk.inj (Prod.mk.inj h).2).1
    · simp
  · intro r' _ hr; apply Finset.sum_eq_zero; intro x _; rw [if_neg]; intro h
    exact hr (Prod.mk.inj h).1
  · simp

end Final

section Final2

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
  [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB]

variable {n k d' : ℕ}

theorem lemma1_core (P : Behavior IA IB OA OB) (QB : ExtBehavior n IB IA OB OA)
    (hQB : IsMultiNS QB) (hext : IsExtensionOf QB P.swap)
    (pR : (Fin (n + 1) → Fin k) → ℝ) (hpR : IsProbVec pR)
    (π : SingleProtocol (n + 1) k d' IA IB OA OB) (hπ : π.IsValid)
    (N : ℕ) (f : Fin d' → Fin N → (Fin (n + 1) → OB) × (Fin (n + 1) → IB) → ℝ)
    (hf : ∀ m, IsMeasurement (MultiStates (Fin (n + 1)) IB OB) (f m)) :
    FuchsVdGraaf.entropy pR - mi (singleAliceLaw P pR π) (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2) ≤
      condEnt (fun t : (Fin (n + 1) → Fin k) × Fin d' × Fin N =>
        pairing (f t.2.1 t.2.2) (ghostState pR π QB t.1 t.2.1)) (fun t => t.1) (fun t => (t.2.1, t.2.2)) := by
  classical
  set x0 := Classical.arbitrary IA
  set e : (Fin (n + 1) → Fin k) → OA → Fin d' → Fin N → ℝ :=
    fun r a m kk => pairing (f m kk) (ωA QB a (π.fX r)) with he
  set g : Fin d' → Fin N → ℝ :=
    fun m kk => pairing (f m kk) (fun t => ∑ a, QB t.1 a t.2 x0) with hg
  have hmeasA : ∀ r a m, (∀ kk, 0 ≤ e r a m kk) ∧ ∑ kk, e r a m kk = cA QB a (π.fX r) := by
    intro r a m
    obtain ⟨h0, h1, h2⟩ := ωA_props QB hQB a (π.fX r)
    exact meas_scaled (f m) (hf m) _ _ h0 h1 h2
  have hmeasB : ∀ m, ∑ kk, g m kk = 1 := by
    intro m
    obtain ⟨h0, h1, h2⟩ := ωB_props QB hQB x0
    exact (meas_scaled (f m) (hf m) _ 1 h0 h1 h2).2
  have hlin : ∀ r m kk, ∑ a, e r a m kk = g m kk := by
    intro r m kk
    simp only [he, hg]
    unfold pairing ωA
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [← Finset.mul_sum, ghost_marg_indep QB hQB t.1 t.2 (π.fX r) x0]
  have hmA1 : ∀ r, ∑ a, margA P a (π.fX r) = 1 := by
    intro r
    simp only [margA_eq_cA P QB hQB hext]
    unfold cA
    rw [Finset.sum_comm]
    have := hQB.2.1 (fun _ => Classical.arbitrary IB) (π.fX r)
    convert this using 1
  have hcore := core_ineq pR (fun r a => margA P a (π.fX r)) (fun r a m => π.chan r a m) e g
    hpR.1 hpR.2 hmA1 hπ.1 hπ.2 (fun r a m kk => (hmeasA r a m).1 kk)
    (fun r a m => by rw [(hmeasA r a m).2, margA_eq_cA P QB hQB hext]) hlin hmeasB
  simp only at hcore
  set Pj : (Fin (n + 1) → Fin k) × OA × Fin d' × Fin N → ℝ :=
    fun ω => pR ω.1 * π.chan ω.1 ω.2.1 ω.2.2.1 * e ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 with hPj
  -- marginal laws
  have hJA : law Pj (fun ω => (ω.1, ω.2.1, ω.2.2.1)) = singleAliceLaw P pR π := by
    funext w
    obtain ⟨r, a, m⟩ := w
    rw [law_fst3]
    simp only [hPj]
    rw [← Finset.mul_sum, (hmeasA r a m).2, ← margA_eq_cA P QB hQB hext]
    unfold singleAliceLaw
    ring
  have hJB : law Pj (fun ω => (ω.1, ω.2.2.1, ω.2.2.2)) = fun t : (Fin (n + 1) → Fin k) × Fin d' × Fin N =>
      pairing (f t.2.1 t.2.2) (ghostState pR π QB t.1 t.2.1) := by
    funext t
    obtain ⟨r, m, kk⟩ := t
    rw [law_drop2]
    simp only [hPj, he]
    unfold pairing ghostState ωA
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    refine Finset.sum_congr rfl (fun a _ => ?_)
    ring
  have hRq : law (singleAliceLaw P pR π) (fun ω => ω.1) = pR := by
    funext r
    have := law_push Pj (fun ω => (ω.1, ω.2.1, ω.2.2.1)) (fun w => w.1)
    rw [hJA] at this
    rw [← this]
    unfold law
    rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
    · simp only [if_true]
      have : ∀ a, ∑ x : Fin d' × Fin N, Pj (r, a, x) = pR r * margA P a (π.fX r) := by
        intro a
        rw [Fintype.sum_prod_type]
        simp only [hPj]
        have : ∀ m, ∑ kk, pR r * π.chan r a m * e r a m kk = pR r * π.chan r a m * margA P a (π.fX r) := by
          intro m; rw [← Finset.mul_sum, (hmeasA r a m).2, ← margA_eq_cA P QB hQB hext]
        simp only [this]
        rw [← Finset.sum_mul, ← Finset.mul_sum, hπ.2 r a]
        ring
      rw [Fintype.sum_prod_type]
      simp only [this]
      rw [← Finset.mul_sum, hmA1, mul_one]
    · intro r' _ hr; apply Finset.sum_eq_zero; intro x _; rw [if_neg hr]
    · simp
  -- transport the three information quantities
  have hE1 : ent Pj (fun ω => ω.1) = FuchsVdGraaf.entropy pR := by
    unfold ent
    rw [law_push Pj (fun ω => (ω.1, ω.2.1, ω.2.2.1)) (fun w => w.1), hJA, hRq]
  have hE2 : mi Pj (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2.1) =
      mi (singleAliceLaw P pR π) (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2) := by
    unfold mi ent
    rw [law_push Pj (fun ω => (ω.1, ω.2.1, ω.2.2.1)) (fun w => (w.1, w.2.1)),
      law_push Pj (fun ω => (ω.1, ω.2.1, ω.2.2.1)) (fun w => w.2.2),
      law_push Pj (fun ω => (ω.1, ω.2.1, ω.2.2.1)) (fun w => ((w.1, w.2.1), w.2.2)), hJA]
  have hE3 : condEnt Pj (fun ω => ω.1) (fun ω => (ω.2.2.1, ω.2.2.2)) =
      condEnt (fun t : (Fin (n + 1) → Fin k) × Fin d' × Fin N =>
        pairing (f t.2.1 t.2.2) (ghostState pR π QB t.1 t.2.1)) (fun t => t.1) (fun t => (t.2.1, t.2.2)) := by
    unfold condEnt ent
    rw [law_push Pj (fun ω => (ω.1, ω.2.2.1, ω.2.2.2)) (fun w => (w.1, (w.2.1, w.2.2))),
      law_push Pj (fun ω => (ω.1, ω.2.2.1, ω.2.2.2)) (fun w => (w.2.1, w.2.2)), hJB]
  rw [← hE1, ← hE2, ← hE3]
  exact hcore

end Final2

section Final3

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]

noncomputable def eB (n : ℕ) : Fin (Fintype.card (Fin (n + 1) → OB)) ≃ (Fin (n + 1) → OB) :=
  (Fintype.equivFin _).symm

noncomputable def gmeas {n d' : ℕ} (Y : Fin d' → Fin (n + 1) → IB) (m' : Fin d')
    (kk : Fin (Fintype.card (Fin (n + 1) → OB))) :
    (Fin (n + 1) → OB) × (Fin (n + 1) → IB) → ℝ :=
  fun t => if t = (eB n kk, Y m') then 1 else 0

lemma pairing_gmeas {n d' : ℕ} (Y : Fin d' → Fin (n + 1) → IB) (m' : Fin d')
    (kk : Fin (Fintype.card (Fin (n + 1) → OB))) (ω : (Fin (n + 1) → OB) × (Fin (n + 1) → IB) → ℝ) :
    pairing (gmeas Y m' kk) ω = ω (eB n kk, Y m') := by
  unfold pairing gmeas
  rw [Finset.sum_eq_single (eB n kk, Y m')]
  · simp
  · intro b _ hb; rw [if_neg hb, zero_mul]
  · simp

lemma gmeas_valid {n d' : ℕ} (Y : Fin d' → Fin (n + 1) → IB) (m' : Fin d') :
    IsMeasurement (MultiStates (Fin (n + 1)) IB OB) (gmeas Y m') := by
  refine ⟨fun kk ω hω => ?_, fun ω hω => ?_⟩
  · rw [pairing_gmeas]
    refine ⟨hω.1 _, ?_⟩
    rw [← hω.2.1 (Y m')]
    convert Finset.single_le_sum (f := fun a => ω (a, Y m')) (fun a _ => hω.1 _) (Finset.mem_univ (eB n kk)) using 1
    all_goals first | rfl | exact sum_inst _ _ _
  · simp only [pairing_gmeas]
    rw [← hω.2.1 (Y m')]
    convert Equiv.sum_comp (eB n) (fun a => ω (a, Y m')) using 1
    exact sum_inst _ _ _


variable [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB]

variable {n k d' : ℕ}

lemma sub_le_of_le_sInf (S : Set ℝ) (a b : ℝ) (hne : S.Nonempty) (hlb : ∀ h ∈ S, a - b ≤ h) :
    a - sInf S ≤ b := by
  have := le_csInf hne hlb
  linarith

theorem lemma1 (P : Behavior IA IB OA OB) (QB : ExtBehavior n IB IA OB OA)
    (hQB : IsMultiNS QB) (hext : IsExtensionOf QB P.swap)
    (pR : (Fin (n + 1) → Fin k) → ℝ) (hpR : IsProbVec pR)
    (π : SingleProtocol (n + 1) k d' IA IB OA OB) (hπ : π.IsValid) :
    IplusGhost pR π QB ≤ mi (singleAliceLaw P pR π) (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2) := by
  unfold IplusGhost HplusGhost HplusCond
  apply sub_le_of_le_sInf
  · exact ⟨_, _, gmeas (fun _ _ => Classical.arbitrary IB), fun m => gmeas_valid _ m, rfl⟩
  · rintro h ⟨N, f, hf, rfl⟩
    convert lemma1_core P QB hQB hext pR hpR π hπ N f hf using 2

end Final3

end T2

theorem solution {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
    [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB]
    (n k d' : ℕ) (P : Behavior IA IB OA OB) (QB : ExtBehavior n IB IA OB OA)
    (hQB : IsMultiNS QB) (hext : IsExtensionOf QB P.swap)
    (pR : (Fin (n + 1) → Fin k) → ℝ) (hpR : IsProbVec pR)
    (π : SingleProtocol (n + 1) k d' IA IB OA OB) (hπ : π.IsValid) :
    IplusGhost pR π QB ≤
      mi (singleAliceLaw P pR π) (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2) :=
  T2.lemma1 P QB hQB hext pR hpR π hπ
