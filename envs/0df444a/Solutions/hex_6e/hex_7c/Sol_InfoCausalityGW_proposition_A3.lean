-- Prove2me | solution 1 for InfoCausalityGW.proposition_A3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:22:07.749584+00:00
-- url     : https://prove2.me/submissions/949644b4-a48e-445f-855f-6e8e30dea94e

import Mathlib
import Definitions.hex_1c.hex_f7.Def_InfoCausalityGW_Boxworld
import Theorems.hex_8a.hex_28.Thm_InfoCausalityGW_lemma_A1

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open InfoCausalityGW
open scoped BigOperators
open Classical

namespace PA3

variable {I O : Type} [Fintype I] [Fintype O]

/-- Deterministic states. -/
noncomputable def detSt (g : I → O) : O × I → ℝ := fun t => if g t.2 = t.1 then 1 else 0

lemma detSt_mem (g : I → O) : detSt g ∈ ElemStates I O := by
  refine ⟨fun t => by unfold detSt; split_ifs <;> norm_num, fun x => ?_⟩
  unfold detSt
  simp

lemma pairing_detSt (e : O × I → ℝ) (g : I → O) : pairing e (detSt g) = ∑ x, e (g x, x) := by
  unfold pairing detSt
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_eq_single (g x)]
  · simp
  · intro b _ hb
    rw [if_neg (Ne.symm hb), mul_zero]
  · simp

/-- The local effect `e_{a|x}`. -/
noncomputable def locE (a : O) (x : I) : O × I → ℝ := fun t => if t = (a, x) then 1 else 0

lemma pairing_locE (a : O) (x : I) (ω : O × I → ℝ) : pairing (locE a x) ω = ω (a, x) := by
  unfold pairing locE
  rw [Finset.sum_eq_single (a, x)]
  · simp
  · intro b _ hb
    rw [if_neg hb, zero_mul]
  · simp

lemma locE_indec (a : O) (x : I) : IsIndecomposable (ElemStates I O) (locE a x) := by
  intro e' e'' he' he'' hsum
  by_cases hO : ∃ o0 : O, o0 ≠ a
  · obtain ⟨o0, ho0⟩ := hO
    -- functions with g x ≠ a give zero
    have hzero : ∀ g : I → O, g x ≠ a → pairing e' (detSt g) = 0 := by
      intro g hg
      have h1 := hsum (detSt g) (detSt_mem g)
      rw [pairing_locE] at h1
      have h2 : detSt g (a, x) = 0 := by unfold detSt; simp [hg]
      rw [h2] at h1
      have h3 := he' (detSt g) (detSt_mem g)
      have h4 := he'' (detSt g) (detSt_mem g)
      linarith
    -- e'(o, x') = e'(o0, x') unless (o, x') = (a, x)
    have hconst : ∀ o x', (o, x') ≠ (a, x) → e' (o, x') = e' (o0, x') := by
      intro o x' hne
      by_cases hx : x' = x
      · subst hx
        have hoa : o ≠ a := fun h => hne (by rw [h])
        have h1 := hzero (Function.update (fun _ => o0) x' o) (by simp [hoa])
        have h2 := hzero (fun _ => o0) ho0
        rw [pairing_detSt] at h1 h2
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x')] at h1 h2
        have e3 : ∑ y ∈ Finset.univ.erase x', e' (Function.update (fun _ => o0) x' o y, y) =
            ∑ y ∈ Finset.univ.erase x', e' (o0, y) := by
          refine Finset.sum_congr rfl (fun y hy => ?_)
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
        rw [e3, Function.update_self] at h1
        linarith
      · have h1 := hzero (Function.update (fun _ => o0) x' o) (by
          rw [Function.update_of_ne (Ne.symm hx)]; exact ho0)
        have h2 := hzero (fun _ => o0) ho0
        rw [pairing_detSt] at h1 h2
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x')] at h1 h2
        have e3 : ∑ y ∈ Finset.univ.erase x', e' (Function.update (fun _ => o0) x' o y, y) =
            ∑ y ∈ Finset.univ.erase x', e' (o0, y) := by
          refine Finset.sum_congr rfl (fun y hy => ?_)
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
        rw [e3, Function.update_self] at h1
        linarith
    have htot : ∑ x', e' (o0, x') = 0 := by
      have := hzero (fun _ => o0) ho0
      rwa [pairing_detSt] at this
    refine ⟨e' (a, x) - e' (o0, x), fun ω hω => ?_⟩
    rw [pairing_locE]
    unfold pairing
    rw [Fintype.sum_prod_type_right]
    have hrow : ∀ x', ∑ o, e' (o, x') * ω (o, x') =
        e' (o0, x') + (if x' = x then (e' (a, x) - e' (o0, x)) * ω (a, x) else 0) := by
      intro x'
      have hn := hω.2 x'
      have : ∀ o, e' (o, x') * ω (o, x') = e' (o0, x') * ω (o, x') +
          (if x' = x ∧ o = a then (e' (a, x) - e' (o0, x)) * ω (a, x) else 0) := by
        intro o
        by_cases h : x' = x ∧ o = a
        · obtain ⟨rfl, rfl⟩ := h
          simp
          ring
        · rw [if_neg h, add_zero, hconst o x' (by
            intro he
            apply h
            simp only [Prod.mk.injEq] at he
            exact ⟨he.2, he.1⟩)]
      rw [Finset.sum_congr rfl (fun o _ => this o), Finset.sum_add_distrib, ← Finset.mul_sum, hn,
        mul_one]
      congr 1
      by_cases hx : x' = x
      · rw [if_pos hx, Finset.sum_eq_single a]
        · simp [hx]
        · intro b _ hb
          rw [if_neg (fun h => hb h.2)]
        · simp
      · rw [if_neg hx]
        apply Finset.sum_eq_zero
        intro o _
        rw [if_neg (fun h => hx h.1)]
    rw [Finset.sum_congr rfl (fun x' _ => hrow x'), Finset.sum_add_distrib, htot, zero_add,
      Finset.sum_ite_eq' Finset.univ x, if_pos (Finset.mem_univ _)]
  · -- `O` has the single element `a`
    push_neg at hO
    refine ⟨pairing e' (detSt (fun _ => a)), fun ω hω => ?_⟩
    have hω1 : ∀ t, ω t = detSt (fun _ => a) t := by
      intro t
      obtain ⟨o, x'⟩ := t
      have := hω.2 x'
      have ho : o = a := hO o
      subst ho
      unfold detSt
      simp only [if_true]
      rw [Finset.sum_eq_single o] at this
      · exact this
      · intro b _ hb; exact absurd (hO b) hb
      · simp
    have hωeq : ω = detSt (fun _ => a) := funext hω1
    rw [hωeq, pairing_locE]
    unfold detSt
    simp

section Part1

variable {I O : Type} [Fintype I] [Fintype O]

lemma negmul_mono (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (w : ℝ) (hw : 0 ≤ w) :
    -(w * Real.logb 2 v) ≤ -(w * Real.logb 2 u) ∨ w = 0 ∨ u = 0 := by
  rcases hu.eq_or_lt with h | h
  · right; right; exact h.symm
  · left
    have : Real.logb 2 u ≤ Real.logb 2 v := Real.logb_le_logb_of_le (by norm_num) h huv
    nlinarith

lemma ent_lower {N : ℕ} (f : Fin N → O × I → ℝ) (hf : IsFineGrained (ElemStates I O) f)
    [Nonempty I] [Nonempty O] (ω : O × I → ℝ) (hω : ω ∈ ElemStates I O) :
    (⨅ x, FuchsVdGraaf.entropy fun a => ω (a, x)) ≤
      FuchsVdGraaf.entropy fun k => pairing (f k) ω := by
  obtain ⟨c, lab, t, hc0, hc1, ht0, hft, hsum⟩ := InfoCausalityGW.lemma_A1 f hf
  have hω0 := hω.1
  have hc_le : ∀ x, c x ≤ 1 := by
    intro x
    rw [← hc1]
    exact Finset.single_le_sum (fun y _ => hc0 y) (Finset.mem_univ x)
  have ht_le : ∀ k, t k ≤ c (lab k).2 := by
    intro k
    have := hsum (lab k).1 (lab k).2
    rw [← this]
    have : t k = (if lab k = ((lab k).1, (lab k).2) then t k else 0) := by simp
    rw [this]
    exact Finset.single_le_sum (f := fun j => if lab j = ((lab k).1, (lab k).2) then t j else 0)
      (fun j _ => by split_ifs <;> simp [ht0]) (Finset.mem_univ k)
  set m := ⨅ x, FuchsVdGraaf.entropy fun a => ω (a, x)
  -- step 1: pointwise bound
  have step1 : ∀ k, -(t k * ω (lab k)) * Real.logb 2 (c (lab k).2 * ω (lab k)) ≤
      -(t k * ω (lab k) * Real.logb 2 (t k * ω (lab k))) := by
    intro k
    have h1 : 0 ≤ t k * ω (lab k) := mul_nonneg (ht0 k) (hω0 _)
    have h2 : t k * ω (lab k) ≤ c (lab k).2 * ω (lab k) :=
      mul_le_mul_of_nonneg_right (ht_le k) (hω0 _)
    rcases h1.eq_or_lt with h | h
    · rw [← h]; simp
    · have : Real.logb 2 (t k * ω (lab k)) ≤ Real.logb 2 (c (lab k).2 * ω (lab k)) :=
        Real.logb_le_logb_of_le (by norm_num) h h2
      nlinarith
  -- step 2: regroup by labels
  have step2 : ∑ k, -(t k * ω (lab k)) * Real.logb 2 (c (lab k).2 * ω (lab k)) =
      ∑ p : O × I, c p.2 * (-(ω p) * Real.logb 2 (c p.2 * ω p)) := by
    have : ∀ k, -(t k * ω (lab k)) * Real.logb 2 (c (lab k).2 * ω (lab k)) =
        ∑ p : O × I, (if lab k = p then t k else 0) * (-(ω p) * Real.logb 2 (c p.2 * ω p)) := by
      intro k
      rw [Finset.sum_eq_single (lab k)]
      · simp; ring
      · intro b _ hb; rw [if_neg (Ne.symm hb), zero_mul]
      · simp
    rw [Finset.sum_congr rfl (fun k _ => this k), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [← Finset.sum_mul]
    congr 1
    exact hsum p.1 p.2
  -- step 3: drop the weights inside the logarithm
  have step3 : ∀ p : O × I, c p.2 * (-(ω p) * Real.logb 2 (ω p)) ≤
      c p.2 * (-(ω p) * Real.logb 2 (c p.2 * ω p)) := by
    intro p
    rcases (hc0 p.2).eq_or_lt with hc | hc
    · rw [← hc]; simp
    · apply mul_le_mul_of_nonneg_left _ (hc0 _)
      rcases (hω0 p).eq_or_lt with h | h
      · rw [← h]; simp
      · have : Real.logb 2 (c p.2 * ω p) ≤ Real.logb 2 (ω p) := by
          apply Real.logb_le_logb_of_le (by norm_num) (mul_pos hc h)
          nlinarith [hc_le p.2]
        nlinarith
  have step4 : ∑ p : O × I, c p.2 * (-(ω p) * Real.logb 2 (ω p)) =
      ∑ x, c x * FuchsVdGraaf.entropy fun a => ω (a, x) := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    unfold FuchsVdGraaf.entropy
    rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    ring
  have step5 : m ≤ ∑ x, c x * FuchsVdGraaf.entropy fun a => ω (a, x) := by
    calc m = ∑ x, c x * m := by rw [← Finset.sum_mul, hc1, one_mul]
      _ ≤ ∑ x, c x * FuchsVdGraaf.entropy fun a => ω (a, x) := by
          apply Finset.sum_le_sum
          intro x _
          apply mul_le_mul_of_nonneg_left _ (hc0 x)
          exact ciInf_le (Finite.bddBelow_range _) x
  have hent : FuchsVdGraaf.entropy (fun k => pairing (f k) ω) =
      ∑ k, -(t k * ω (lab k) * Real.logb 2 (t k * ω (lab k))) := by
    unfold FuchsVdGraaf.entropy
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    show -(pairing (f k) ω * Real.logb 2 (pairing (f k) ω)) = _
    rw [hft k ω hω]
  rw [hent]
  calc m ≤ ∑ x, c x * FuchsVdGraaf.entropy fun a => ω (a, x) := step5
    _ = ∑ p : O × I, c p.2 * (-(ω p) * Real.logb 2 (ω p)) := step4.symm
    _ ≤ ∑ p : O × I, c p.2 * (-(ω p) * Real.logb 2 (c p.2 * ω p)) :=
        Finset.sum_le_sum (fun p _ => step3 p)
    _ = ∑ k, -(t k * ω (lab k)) * Real.logb 2 (c (lab k).2 * ω (lab k)) := step2.symm
    _ ≤ ∑ k, -(t k * ω (lab k) * Real.logb 2 (t k * ω (lab k))) :=
        Finset.sum_le_sum (fun k _ => step1 k)

/-- The local measurement at input `x`, indexed by `Fin (card O)`. -/
noncomputable def locMeas (x : I) : Fin (Fintype.card O) → O × I → ℝ :=
  fun k => locE ((Fintype.equivFin O).symm k) x

lemma locMeas_fine (x : I) : IsFineGrained (ElemStates I O) (locMeas x) := by
  refine ⟨⟨fun k ω hω => ?_, fun ω hω => ?_⟩, fun k _ => locE_indec _ _⟩
  · unfold locMeas
    rw [pairing_locE]
    refine ⟨hω.1 _, ?_⟩
    rw [← hω.2 x]
    exact Finset.single_le_sum (f := fun a => ω (a, x)) (fun a _ => hω.1 _) (Finset.mem_univ _)
  · unfold locMeas
    simp only [pairing_locE]
    rw [← hω.2 x]
    exact Equiv.sum_comp (Fintype.equivFin O).symm (fun a => ω (a, x))

lemma locMeas_ent (x : I) (ω : O × I → ℝ) :
    FuchsVdGraaf.entropy (fun k => pairing (locMeas x k) ω) =
      FuchsVdGraaf.entropy fun a => ω (a, x) := by
  unfold FuchsVdGraaf.entropy locMeas
  simp only [pairing_locE]
  congr 1
  exact Equiv.sum_comp (Fintype.equivFin O).symm (fun a => ω (a, x) * Real.logb 2 (ω (a, x)))

theorem part1 [Nonempty I] [Nonempty O] (ω : O × I → ℝ) (hω : ω ∈ ElemStates I O) :
    Hplus (ElemStates I O) ω = ⨅ x : I, FuchsVdGraaf.entropy fun a => ω (a, x) := by
  unfold Hplus
  set S := {h | ∃ (N : ℕ) (f : Fin N → O × I → ℝ), IsFineGrained (ElemStates I O) f ∧
    h = FuchsVdGraaf.entropy fun k => pairing (f k) ω} with hS
  have hmem : ∀ x, FuchsVdGraaf.entropy (fun a => ω (a, x)) ∈ S := by
    intro x
    exact ⟨_, locMeas x, locMeas_fine x, (locMeas_ent x ω).symm⟩
  have hlow : ∀ h ∈ S, (⨅ x, FuchsVdGraaf.entropy fun a => ω (a, x)) ≤ h := by
    rintro h ⟨N, f, hf, rfl⟩
    exact ent_lower f hf ω hω
  have hne : S.Nonempty := ⟨_, hmem (Classical.arbitrary I)⟩
  have hbdd : BddBelow S := ⟨_, hlow⟩
  apply le_antisymm
  · apply le_ciInf
    intro x
    exact csInf_le hbdd (hmem x)
  · exact le_csInf hne hlow

end Part1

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

section Decomp

variable {I O : Type} [Fintype I] [Fintype O]

lemma decomp [Nonempty I] [Nonempty O] (e : O × I → ℝ)
    (he : ∀ ω ∈ ElemStates I O, 0 ≤ pairing e ω) :
    ∃ d : O × I → ℝ, (∀ t, 0 ≤ d t) ∧
      ∀ v : O × I → ℝ, ∀ s : ℝ, (∀ x, ∑ a, v (a, x) = s) → pairing e v = pairing d v := by
  classical
  -- row minima
  have hmin : ∀ x : I, ∃ a0 : O, ∀ a, e (a0, x) ≤ e (a, x) := by
    intro x
    obtain ⟨a0, -, ha0⟩ := Finset.exists_min_image Finset.univ (fun a => e (a, x)) Finset.univ_nonempty
    exact ⟨a0, fun a => ha0 a (Finset.mem_univ a)⟩
  choose g hg using hmin
  set M := ∑ x, e (g x, x) with hM
  have hM0 : 0 ≤ M := by
    have := he (detSt g) (detSt_mem g)
    rwa [pairing_detSt] at this
  set x0 := Classical.arbitrary I
  refine ⟨fun t => e t - e (g t.2, t.2) + (if t.2 = x0 then M else 0), fun t => ?_, fun v s hv => ?_⟩
  · have := hg t.2 t.1
    show 0 ≤ e t - e (g t.2, t.2) + (if t.2 = x0 then M else 0)
    split_ifs <;> linarith
  · unfold pairing
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    have : ∀ x, ∑ a, (e (a, x) - e (g x, x) + (if x = x0 then M else 0)) * v (a, x) =
        ∑ a, e (a, x) * v (a, x) - e (g x, x) * s + (if x = x0 then M * s else 0) := by
      intro x
      have hs := hv x
      simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [← Finset.mul_sum, hs]
      split_ifs
      · rw [← Finset.mul_sum, hs]
      · simp
    rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq' Finset.univ x0, if_pos (Finset.mem_univ _), ← Finset.sum_mul, ← hM]
    ring

lemma Dconst [Nonempty O] {K : Type} [Fintype K] (d : K → O × I → ℝ)
    (hd : ∀ ω ∈ ElemStates I O, ∑ k, pairing (d k) ω = 1) :
    ∃ c : I → ℝ, (∀ a x, ∑ k, d k (a, x) = c x) ∧ ∑ x, c x = 1 := by
  classical
  set a0 := Classical.arbitrary O
  set D : O × I → ℝ := fun t => ∑ k, d k t with hD
  have hDp : ∀ ω ∈ ElemStates I O, pairing D ω = 1 := by
    intro ω hω
    rw [← hd ω hω]
    unfold pairing
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [hD, Finset.sum_mul]
  refine ⟨fun x => D (a0, x), fun a x => ?_, ?_⟩
  · have h1 := hDp _ (detSt_mem (Function.update (fun _ => a0) x a))
    have h2 := hDp _ (detSt_mem (fun _ : I => a0))
    rw [pairing_detSt] at h1 h2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at h1 h2
    have e3 : ∑ y ∈ Finset.univ.erase x, D (Function.update (fun _ => a0) x a y, y) =
        ∑ y ∈ Finset.univ.erase x, D (a0, y) := by
      refine Finset.sum_congr rfl (fun y hy => ?_)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
    rw [e3, Function.update_self] at h1
    show D (a, x) = D (a0, x)
    linarith
  · have := hDp _ (detSt_mem (fun _ : I => a0))
    rwa [pairing_detSt] at this

end Decomp

section Part2

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]

noncomputable def Psi (v : OB × IB → ℝ) : ℝ := ⨅ y : IB, Gam (fun b => v (b, y))

lemma Psi_term [Nonempty IB] [Nonempty OB] (V : OB × IB → ℝ) (w : ℝ) (hV : ∀ u, 0 ≤ V u)
    (hw : ∀ y, ∑ b, V (b, y) = w) :
    w * Hplus (ElemStates IB OB) (fun u => V u / w) = Psi V := by
  have hw0 : 0 ≤ w := by rw [← hw (Classical.arbitrary IB)]; exact Finset.sum_nonneg (fun b _ => hV _)
  rcases hw0.eq_or_lt with h | h
  · rw [← h, zero_mul]
    unfold Psi
    have : ∀ y, Gam (fun b => V (b, y)) = 0 := fun y =>
      Gam_nonneg_zero _ (fun b => hV _) (by rw [hw y, ← h])
    simp [this]
  · have hmem : (fun u => V u / w) ∈ ElemStates IB OB := by
      refine ⟨fun u => div_nonneg (hV u) h.le, fun y => ?_⟩
      rw [← Finset.sum_div, hw y, div_self h.ne']
    rw [part1 _ hmem, Real.mul_iInf_of_nonneg h.le]
    unfold Psi
    congr 1
    funext y
    rw [Gam_eq_ent _ (fun b => hV _), hw y]

lemma Psi_lin {ι : Type} (s : Finset ι) [Nonempty IB] (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (u : ι → OB × IB → ℝ) (hu : ∀ i t, 0 ≤ u i t) :
    ∑ i ∈ s, c i * Psi (u i) ≤ Psi (fun t => ∑ i ∈ s, c i * u i t) := by
  unfold Psi
  apply le_ciInf
  intro y
  have h1 := Gam_sum s (fun i b => c i * u i (b, y)) (fun i b => mul_nonneg (hc i) (hu i _))
  simp only [Gam_smul _ _ (hc _)] at h1
  refine le_trans ?_ h1
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hc i)
  exact ciInf_le (Finite.bddBelow_range _) y

end Part2

section Part2b

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]

lemma sumB_eq_margA [Nonempty IB] (P : Behavior IA IB OA OB) (hP : IsNonSignaling P) (a : OA) (x : IA)
    (y : IB) : ∑ b, P a b x y = margA P a x := by
  unfold margA
  have : ∀ y', ∑ b, P a b x y' = ∑ b, P a b x y := fun y' => hP.2.2.2 a x y' y
  rw [Finset.sum_congr rfl (fun y' _ => this y'), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card IB : ℝ) ≠ 0 := by
    have := Fintype.card_pos (α := IB)
    exact_mod_cast this.ne'
  field_simp

lemma margA_rows [Nonempty IB] (P : Behavior IA IB OA OB) (hP : IsNonSignaling P) (x : IA) :
    ∑ a, margA P a x = 1 := by
  set y := Classical.arbitrary IB
  rw [← hP.2.1 x y]
  exact Finset.sum_congr rfl (fun a _ => (sumB_eq_margA P hP a x y).symm)

/-- The value of a measurement `f` on Alice's side in the definition of `H₊(B|A)`. -/
noncomputable def val (P : Behavior IA IB OA OB) {N : ℕ} (f : Fin N → OA × IA → ℝ) : ℝ :=
  ∑ k, pairing (f k) (fun t => margA P t.1 t.2) *
    Hplus (ElemStates IB OB) (fun u : OB × IB =>
      (∑ t : OA × IA, f k t * P t.1 u.1 t.2 u.2) / pairing (f k) (fun t => margA P t.1 t.2))

lemma val_eq [Nonempty IB] [Nonempty OB] (P : Behavior IA IB OA OB) (hP : IsNonSignaling P)
    {N : ℕ} (f : Fin N → OA × IA → ℝ)
    (hV : ∀ k (u : OB × IB), 0 ≤ ∑ t : OA × IA, f k t * P t.1 u.1 t.2 u.2) :
    val P f = ∑ k, Psi (fun u : OB × IB => ∑ t : OA × IA, f k t * P t.1 u.1 t.2 u.2) := by
  unfold val
  refine Finset.sum_congr rfl (fun k _ => ?_)
  apply Psi_term _ _ (hV k)
  intro y
  rw [Finset.sum_comm]
  unfold pairing
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [← Finset.mul_sum, sumB_eq_margA P hP t.1 t.2 y]

noncomputable def Phi (P : Behavior IA IB OA OB) (x : IA) : ℝ :=
  ∑ a, Psi (fun u : OB × IB => P a u.1 x u.2)

lemma target_eq (P : Behavior IA IB OA OB) (hP : IsNonSignaling P) (x : IA) :
    (∑ a, ⨅ y : IB, (∑ b, P a b x y) *
      FuchsVdGraaf.entropy fun b => P a b x y / ∑ b', P a b' x y) = Phi P x := by
  unfold Phi Psi
  refine Finset.sum_congr rfl (fun a _ => ?_)
  congr 1
  funext y
  rw [Gam_eq_ent _ (fun b => hP.1 a b x y)]

theorem part2 [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB]
    (P : Behavior IA IB OA OB) (hP : IsNonSignaling P) :
    HplusBgivenA P = ⨅ x : IA, ∑ a, ⨅ y : IB, (∑ b, P a b x y) *
      FuchsVdGraaf.entropy fun b => P a b x y / ∑ b', P a b' x y := by
  simp only [target_eq P hP]
  unfold HplusBgivenA
  set S := {h | ∃ (N : ℕ) (f : Fin N → OA × IA → ℝ), IsMeasurement (ElemStates IA OA) f ∧
    h = ∑ k, pairing (f k) (fun t => margA P t.1 t.2) *
      Hplus (ElemStates IB OB) (fun u : OB × IB =>
        (∑ t : OA × IA, f k t * P t.1 u.1 t.2 u.2) / pairing (f k) (fun t => margA P t.1 t.2))}
    with hS
  -- local measurements achieve `Phi x`
  have hmem : ∀ x, Phi P x ∈ S := by
    intro x
    refine ⟨_, locMeas x, (locMeas_fine x).1, ?_⟩
    have hloc : ∀ k (u : OB × IB), ∑ t : OA × IA, locMeas x k t * P t.1 u.1 t.2 u.2 =
        P ((Fintype.equivFin OA).symm k) u.1 x u.2 := by
      intro k u
      unfold locMeas locE
      rw [Finset.sum_eq_single ((Fintype.equivFin OA).symm k, x)]
      · simp
      · intro b _ hb; rw [if_neg hb, zero_mul]
      · simp
    have := val_eq P hP (locMeas x) (fun k u => by rw [hloc]; exact hP.1 _ _ _ _)
    unfold val at this
    rw [this]
    simp only [hloc]
    unfold Phi
    exact (Equiv.sum_comp (Fintype.equivFin OA).symm
      (fun a => Psi (fun u : OB × IB => P a u.1 x u.2))).symm
  -- lower bound for every measurement
  have hlow : ∀ h ∈ S, (⨅ x, Phi P x) ≤ h := by
    rintro h ⟨N, f, hf, rfl⟩
    have hd : ∀ k, ∃ d : OA × IA → ℝ, (∀ t, 0 ≤ d t) ∧
        ∀ v : OA × IA → ℝ, ∀ s : ℝ, (∀ x, ∑ a, v (a, x) = s) → pairing (f k) v = pairing d v :=
      fun k => decomp (f k) (fun ω hω => (hf.1 k ω hω).1)
    choose d hd0 hdv using hd
    -- the Bob tables
    have hVk : ∀ k (u : OB × IB), ∑ t : OA × IA, f k t * P t.1 u.1 t.2 u.2 =
        ∑ t : OA × IA, d k t * P t.1 u.1 t.2 u.2 := by
      intro k u
      have := hdv k (fun t => P t.1 u.1 t.2 u.2) (∑ a, P a u.1 (Classical.arbitrary IA) u.2)
        (fun x => hP.2.2.1 u.1 x _ u.2)
      exact this
    have hval := val_eq P hP f (fun k u => by
      rw [hVk]; exact Finset.sum_nonneg (fun t _ => mul_nonneg (hd0 k t) (hP.1 _ _ _ _)))
    unfold val at hval
    rw [hval]
    simp only [hVk]
    -- superadditivity
    have h1 : ∀ k, ∑ t : OA × IA, d k t * Psi (fun u : OB × IB => P t.1 u.1 t.2 u.2) ≤
        Psi (fun u : OB × IB => ∑ t : OA × IA, d k t * P t.1 u.1 t.2 u.2) :=
      fun k => Psi_lin Finset.univ (d k) (hd0 k) (fun t u => P t.1 u.1 t.2 u.2)
        (fun t u => hP.1 _ _ _ _)
    -- weights
    obtain ⟨c, hc, hc1⟩ := Dconst d (fun ω hω => by
      rw [← hf.2 ω hω]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      exact (hdv k ω 1 (fun x => hω.2 x)).symm)
    have hc0 : ∀ x, 0 ≤ c x := by
      intro x
      rw [← hc (Classical.arbitrary OA) x]
      exact Finset.sum_nonneg (fun k _ => hd0 k _)
    have h2 : ∑ k, ∑ t : OA × IA, d k t * Psi (fun u : OB × IB => P t.1 u.1 t.2 u.2) =
        ∑ x, c x * Phi P x := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul]
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      unfold Phi
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [hc a x]
    have h3 : (⨅ x, Phi P x) ≤ ∑ x, c x * Phi P x := by
      calc (⨅ x, Phi P x) = ∑ x, c x * (⨅ x, Phi P x) := by rw [← Finset.sum_mul, hc1, one_mul]
        _ ≤ ∑ x, c x * Phi P x := by
            apply Finset.sum_le_sum
            intro x _
            exact mul_le_mul_of_nonneg_left (ciInf_le (Finite.bddBelow_range _) x) (hc0 x)
    calc (⨅ x, Phi P x) ≤ ∑ x, c x * Phi P x := h3
      _ = ∑ k, ∑ t : OA × IA, d k t * Psi (fun u : OB × IB => P t.1 u.1 t.2 u.2) := h2.symm
      _ ≤ ∑ k, Psi (fun u : OB × IB => ∑ t : OA × IA, d k t * P t.1 u.1 t.2 u.2) :=
          Finset.sum_le_sum (fun k _ => h1 k)
  have hne : S.Nonempty := ⟨_, hmem (Classical.arbitrary IA)⟩
  have hbdd : BddBelow S := ⟨_, hlow⟩
  apply le_antisymm
  · apply le_ciInf
    intro x
    exact csInf_le hbdd (hmem x)
  · exact le_csInf hne hlow

end Part2b

section Part3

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

lemma condEnt_prod {C Z : Type} [Fintype C] [Fintype Z] [DecidableEq C] [DecidableEq Z]
    (p : C × Z → ℝ) (hp : ∀ t, 0 ≤ p t) :
    condEnt p (fun t => t.1) (fun t => t.2) = ∑ z, Gam (fun c => p (c, z)) := by
  have hlaw1 : law p (fun t => (t.1, t.2)) = p := by
    funext w
    unfold law
    rw [Finset.sum_eq_single w]
    · simp
    · intro b _ hb
      rw [if_neg (by simpa using hb)]
    · simp
  have hlaw2 : law p (fun t => t.2) = fun z => ∑ c, p (c, z) := by
    funext z
    unfold law
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single z]
    · simp
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro c _
      rw [if_neg hb]
    · simp
  unfold condEnt ent
  rw [hlaw1, hlaw2]
  unfold FuchsVdGraaf.entropy
  rw [Fintype.sum_prod_type_right]
  rw [show (-∑ z, ∑ c, p (c, z) * Real.logb 2 (p (c, z))) - -∑ z, (∑ c, p (c, z)) * Real.logb 2 (∑ c, p (c, z)) =
      ∑ z, (-(∑ c, p (c, z) * Real.logb 2 (p (c, z))) + (∑ c, p (c, z)) * Real.logb 2 (∑ c, p (c, z))) by
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]; ring]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Gam_alt _ (fun c => hp _)]

end Part3

section Part3b

variable {IB OB : Type} [Fintype IB] [Fintype OB]

theorem part3 [Nonempty IB] [Nonempty OB] (C M : Type) [Fintype C] [Fintype M]
    (ω : C → M → OB × IB → ℝ) (hω : IsClassicalElemState ω) :
    HplusCond (ElemStates IB OB) ω = ∑ m, ⨅ y : IB, (∑ c, ∑ b, ω c m (b, y)) *
      condEnt (fun t : C × OB => ω t.1 m (t.2, y) / ∑ c', ∑ b', ω c' m (b', y))
        (fun t => t.1) (fun t => t.2) := by
  classical
  obtain ⟨hω0, hωrow, hωtot⟩ := hω
  set Ξ : M → IB → ℝ := fun m y => ∑ b, Gam (fun c => ω c m (b, y)) with hΞ
  -- target in terms of Ξ
  have htarget : ∀ m y, (∑ c, ∑ b, ω c m (b, y)) *
      condEnt (fun t : C × OB => ω t.1 m (t.2, y) / ∑ c', ∑ b', ω c' m (b', y))
        (fun t => t.1) (fun t => t.2) = Ξ m y := by
    intro m y
    set μ := ∑ c, ∑ b, ω c m (b, y) with hμ
    have hμ0 : 0 ≤ μ := Finset.sum_nonneg (fun c _ => Finset.sum_nonneg (fun b _ => hω0 _ _ _))
    rw [condEnt_prod _ (fun t => div_nonneg (hω0 _ _ _) hμ0)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rcases hμ0.eq_or_lt with h | h
    · have h0 : ∀ c b, ω c m (b, y) = 0 := by
        intro c b
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => Finset.sum_nonneg
          (fun b _ => hω0 c m (b, y)))).mp h.symm c (Finset.mem_univ c)
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hω0 c m (b, y))).mp h1 b
          (Finset.mem_univ b)
      rw [← h, zero_mul]
      symm
      apply Gam_nonneg_zero _ (fun c => hω0 _ _ _)
      simp [h0]
    · have := Gam_smul (fun c => ω c m (b, y) / μ) μ hμ0
      rw [← this]
      congr 1
      funext c
      field_simp
  simp only [htarget]
  unfold HplusCond
  set S := {h | ∃ (N : ℕ) (f : M → Fin N → OB × IB → ℝ),
    (∀ m, IsMeasurement (ElemStates IB OB) (f m)) ∧
    h = condEnt (fun t : C × M × Fin N => pairing (f t.2.1 t.2.2) (ω t.1 t.2.1))
      (fun t => t.1) (fun t => (t.2.1, t.2.2))} with hS
  -- value of a measurement family
  have hvalue : ∀ (N : ℕ) (f : M → Fin N → OB × IB → ℝ),
      (∀ m k c, 0 ≤ pairing (f m k) (ω c m)) →
      condEnt (fun t : C × M × Fin N => pairing (f t.2.1 t.2.2) (ω t.1 t.2.1))
        (fun t => t.1) (fun t => (t.2.1, t.2.2)) =
      ∑ m, ∑ k, Gam (fun c => pairing (f m k) (ω c m)) := by
    intro N f hf
    have := condEnt_prod (C := C) (Z := M × Fin N) (fun t => pairing (f t.2.1 t.2.2) (ω t.1 t.2.1))
      (fun t => hf _ _ _)
    rw [Fintype.sum_prod_type] at this
    convert this using 1
  -- the argmin choice
  have hargmin : ∀ m, ∃ y0, ∀ y, Ξ m y0 ≤ Ξ m y := by
    intro m
    obtain ⟨y0, -, hy0⟩ := Finset.exists_min_image Finset.univ (Ξ m) Finset.univ_nonempty
    exact ⟨y0, fun y => hy0 y (Finset.mem_univ y)⟩
  choose ym hym using hargmin
  have hinf : ∀ m, (⨅ y, Ξ m y) = Ξ m (ym m) := by
    intro m
    apply le_antisymm (ciInf_le (Finite.bddBelow_range _) _)
    exact le_ciInf (hym m)
  have hmem : (∑ m, ⨅ y, Ξ m y) ∈ S := by
    refine ⟨_, fun m => locMeas (ym m), fun m => (locMeas_fine (ym m)).1, ?_⟩
    have hp : ∀ m k c, pairing (locMeas (ym m) k) (ω c m) = ω c m ((Fintype.equivFin OB).symm k, ym m) := by
      intro m k c
      unfold locMeas
      rw [pairing_locE]
    rw [hvalue _ (fun m => locMeas (ym m)) (fun m k c => by
      show 0 ≤ pairing (locMeas (ym m) k) (ω c m)
      rw [hp]; exact hω0 _ _ _)]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [hinf m]
    simp only [hp]
    exact (Equiv.sum_comp (Fintype.equivFin OB).symm (fun b => Gam (fun c => ω c m (b, ym m)))).symm
  have hlow : ∀ h ∈ S, (∑ m, ⨅ y, Ξ m y) ≤ h := by
    rintro h ⟨N, f, hf, rfl⟩
    have hd : ∀ m k, ∃ d : OB × IB → ℝ, (∀ t, 0 ≤ d t) ∧
        ∀ v : OB × IB → ℝ, ∀ s : ℝ, (∀ x, ∑ a, v (a, x) = s) → pairing (f m k) v = pairing d v :=
      fun m k => decomp (f m k) (fun ω' hω' => ((hf m).1 k ω' hω').1)
    choose d hd0 hdv using hd
    have hpd : ∀ m k c, pairing (f m k) (ω c m) = pairing (d m k) (ω c m) := by
      intro m k c
      exact hdv m k (ω c m) (∑ b, ω c m (b, Classical.arbitrary IB))
        (fun y => hωrow c m y _)
    have hpos : ∀ m k c, 0 ≤ pairing (f m k) (ω c m) := by
      intro m k c
      rw [hpd]
      exact Finset.sum_nonneg (fun t _ => mul_nonneg (hd0 m k t) (hω0 c m t))
    rw [hvalue N f hpos]
    apply Finset.sum_le_sum
    intro m _
    obtain ⟨cm, hcm, hcm1⟩ := Dconst (d m) (fun ω' hω' => by
      rw [← (hf m).2 ω' hω']
      refine Finset.sum_congr rfl (fun k _ => ?_)
      exact (hdv m k ω' 1 (fun x => hω'.2 x)).symm)
    have hcm0 : ∀ y, 0 ≤ cm y := by
      intro y
      rw [← hcm (Classical.arbitrary OB) y]
      exact Finset.sum_nonneg (fun k _ => hd0 m k _)
    have h1 : ∀ k, ∑ t : OB × IB, d m k t * Gam (fun c => ω c m t) ≤
        Gam (fun c => pairing (f m k) (ω c m)) := by
      intro k
      have := Gam_sum Finset.univ (fun t c => d m k t * ω c m t)
        (fun t c => mul_nonneg (hd0 m k t) (hω0 c m t))
      simp only [Gam_smul _ _ (hd0 m k _)] at this
      refine this.trans (le_of_eq ?_)
      congr 1
      funext c
      rw [hpd]
      rfl
    have h2 : ∑ k, ∑ t : OB × IB, d m k t * Gam (fun c => ω c m t) = ∑ y, cm y * Ξ m y := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul]
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [hΞ, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [hcm b y]
    have h3 : (⨅ y, Ξ m y) ≤ ∑ y, cm y * Ξ m y := by
      calc (⨅ y, Ξ m y) = ∑ y, cm y * (⨅ y, Ξ m y) := by rw [← Finset.sum_mul, hcm1, one_mul]
        _ ≤ ∑ y, cm y * Ξ m y := by
            apply Finset.sum_le_sum
            intro y _
            exact mul_le_mul_of_nonneg_left (ciInf_le (Finite.bddBelow_range _) y) (hcm0 y)
    calc (⨅ y, Ξ m y) ≤ ∑ y, cm y * Ξ m y := h3
      _ = ∑ k, ∑ t : OB × IB, d m k t * Gam (fun c => ω c m t) := h2.symm
      _ ≤ ∑ k, Gam (fun c => pairing (f m k) (ω c m)) := Finset.sum_le_sum (fun k _ => h1 k)
  have hne : S.Nonempty := ⟨_, hmem⟩
  have hbdd : BddBelow S := ⟨_, hlow⟩
  apply le_antisymm
  · exact csInf_le hbdd hmem
  · exact le_csInf hne hlow

end Part3b

end PA3

theorem solution {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
    [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB] :
    (∀ ω ∈ ElemStates IA OA,
      Hplus (ElemStates IA OA) ω = ⨅ x : IA, FuchsVdGraaf.entropy fun a => ω (a, x)) ∧
    (∀ P : Behavior IA IB OA OB, IsNonSignaling P →
      HplusBgivenA P = ⨅ x : IA, ∑ a, ⨅ y : IB, (∑ b, P a b x y) *
        FuchsVdGraaf.entropy fun b => P a b x y / ∑ b', P a b' x y) ∧
    (∀ (C M : Type) [Fintype C] [Fintype M] (ω : C → M → OB × IB → ℝ),
      IsClassicalElemState ω →
      HplusCond (ElemStates IB OB) ω = ∑ m, ⨅ y : IB, (∑ c, ∑ b, ω c m (b, y)) *
        condEnt (fun t : C × OB => ω t.1 m (t.2, y) / ∑ c', ∑ b', ω c' m (b', y))
          (fun t => t.1) (fun t => t.2)) := by
  refine ⟨fun ω hω => PA3.part1 ω hω, fun P hP => PA3.part2 P hP, ?_⟩
  intro C M _ _ ω hω
  exact PA3.part3 C M ω hω
