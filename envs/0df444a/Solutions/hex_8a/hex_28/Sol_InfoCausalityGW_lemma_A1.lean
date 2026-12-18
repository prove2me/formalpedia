-- Prove2me | solution 1 for InfoCausalityGW.lemma_A1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:07:59.066477+00:00
-- url     : https://prove2.me/submissions/9fa90aa4-42dc-4d3a-b3e5-78ee97549cf0

import Mathlib
import Definitions.hex_1c.hex_f7.Def_InfoCausalityGW_Boxworld

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open InfoCausalityGW
open scoped BigOperators
open Classical

namespace InfoCausalityGW.LA1

variable {I O : Type} [Fintype I] [Fintype O]

/-- The deterministic state `ω(a, x) = [a = α x]`. -/
noncomputable def detState (α : I → O) : O × I → ℝ := fun p => if p.1 = α p.2 then 1 else 0

lemma detState_mem (α : I → O) : detState α ∈ ElemStates I O := by
  refine ⟨fun p => ?_, fun x => ?_⟩
  · unfold detState; split_ifs <;> norm_num
  · simp [detState, Finset.sum_ite_eq']

lemma pairing_det (e : O × I → ℝ) (α : I → O) :
    pairing e (detState α) = ∑ x, e (α x, x) := by
  unfold pairing detState
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Finset.sum_ite_eq']

lemma pos_of_nonneg (e : O × I → ℝ) (he : ∀ p, 0 ≤ e p) :
    IsPositiveFunctional (ElemStates I O) e := by
  intro ω hω
  exact Finset.sum_nonneg fun p _ => mul_nonneg (he p) (hω.1 p)

lemma pairing_single (w : ℝ) (p0 : O × I) (ω : O × I → ℝ) :
    pairing (fun p => if p = p0 then w else 0) ω = w * ω p0 := by
  unfold pairing
  simp [ite_mul, Finset.sum_ite_eq']

/-- Every effect on an elementary boxworld system that is nonzero on states and indecomposable is,
on states, a nonnegative multiple of a single entry. -/
lemma effect_form [Nonempty I] [Nonempty O] (e : O × I → ℝ) (he : IsEffect (ElemStates I O) e)
    (hind : (∃ ω ∈ ElemStates I O, pairing e ω ≠ 0) → IsIndecomposable (ElemStates I O) e) :
    ∃ (l : O × I) (τ : ℝ), 0 ≤ τ ∧ ∀ ω ∈ ElemStates I O, pairing e ω = τ * ω l := by
  by_cases hz : ∃ ω ∈ ElemStates I O, pairing e ω ≠ 0
  swap
  · push Not at hz
    exact ⟨(Classical.arbitrary O, Classical.arbitrary I), 0, le_rfl, fun ω hω => by
      rw [hz ω hω, zero_mul]⟩
  have hindk := hind hz
  obtain ⟨ω0, hω0, hne⟩ := hz
  -- column minima
  have hmin : ∀ x : I, ∃ a : O, ∀ a' : O, e (a, x) ≤ e (a', x) := by
    intro x
    obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ (fun a => e (a, x))
      Finset.univ_nonempty
    exact ⟨a, fun a' => ha a' (Finset.mem_univ _)⟩
  choose αmin hαmin using hmin
  set m : I → ℝ := fun x => e (αmin x, x) with hmdef
  set M : ℝ := ∑ x, m x with hMdef
  have hM : 0 ≤ M := by
    have := (he (detState αmin) (detState_mem αmin)).1
    rw [pairing_det] at this
    exact this
  set x1 : I := Classical.arbitrary I
  set w : O × I → ℝ := fun p => e p - m p.2 + (if p.2 = x1 then M else 0) with hwdef
  have hw0 : ∀ p, 0 ≤ w p := by
    intro p
    have h1 : m p.2 ≤ e p := hαmin p.2 p.1
    simp only [hwdef]
    split_ifs <;> linarith
  have hwpair : ∀ ω ∈ ElemStates I O, pairing w ω = pairing e ω := by
    intro ω hω
    unfold pairing
    simp only [hwdef, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ p : O × I, m p.2 * ω p = M := by
      rw [Fintype.sum_prod_type, Finset.sum_comm, hMdef]
      refine Finset.sum_congr rfl fun x _ => ?_
      show ∑ a, m x * ω (a, x) = m x
      rw [← Finset.mul_sum, hω.2 x, mul_one]
    have h2 : ∑ p : O × I, (if p.2 = x1 then M else 0) * ω p = M := by
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single x1]
      · show ∑ a, (if x1 = x1 then M else 0) * ω (a, x1) = M
        rw [if_pos rfl, ← Finset.mul_sum, hω.2 x1, mul_one]
      · intro x _ hx
        refine Finset.sum_eq_zero fun a _ => ?_
        show (if x = x1 then M else 0) * ω (a, x) = 0
        rw [if_neg hx, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ x1) h
    rw [h1, h2]
    ring
  -- a positive entry of `w`
  obtain ⟨p0, hp0⟩ : ∃ p0, 0 < w p0 := by
    by_contra hcon
    push Not at hcon
    apply hne
    rw [← hwpair ω0 hω0]
    unfold pairing
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [le_antisymm (hcon p) (hw0 p), zero_mul]
  set e' : O × I → ℝ := fun p => if p = p0 then w p0 else 0 with he'def
  set e'' : O × I → ℝ := fun p => w p - e' p with he''def
  have he'pos : IsPositiveFunctional (ElemStates I O) e' :=
    pos_of_nonneg e' (fun p => by simp only [he'def]; split_ifs <;> linarith)
  have he''pos : IsPositiveFunctional (ElemStates I O) e'' :=
    pos_of_nonneg e'' (fun p => by
      simp only [he''def, he'def]
      split_ifs with h
      · rw [h]; linarith
      · linarith [hw0 p])
  have hdecomp : ∀ ω ∈ ElemStates I O, pairing e ω = pairing e' ω + pairing e'' ω := by
    intro ω hω
    rw [← hwpair ω hω]
    unfold pairing
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [he''def]
    ring
  obtain ⟨s, hs⟩ := hindk e' e'' he'pos he''pos hdecomp
  -- evaluate at a state with `ω(p0) = 1`
  set α' : I → O := fun x => if x = p0.2 then p0.1 else Classical.arbitrary O with hα'
  have hω' := detState_mem α'
  have hval : detState α' p0 = 1 := by simp [detState, hα']
  have h1 := hs (detState α') hω'
  rw [he'def, pairing_single, hval, mul_one] at h1
  have hpe : 0 ≤ pairing e (detState α') := (he _ hω').1
  have hspos : 0 < s := by
    by_contra hcon
    push Not at hcon
    have : s * pairing e (detState α') ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcon hpe
    linarith
  refine ⟨p0, w p0 / s, div_nonneg hp0.le hspos.le, fun ω hω => ?_⟩
  have h2 := hs ω hω
  rw [he'def, pairing_single] at h2
  field_simp
  linarith

end InfoCausalityGW.LA1

open InfoCausalityGW.LA1

/-- **Lemma A1** (Elementary fine-grained measurements; arXiv:2610.06604v1, p. 14). Up to
splitting proportional outcomes, every fine-grained measurement on an elementary boxworld system
has the form `{c_x δ_{a|x}}_{x,a}` with `c_x ≥ 0`, `∑_x c_x = 1` (A6): each outcome `k` is
`t_k δ_{a_k|x_k}` (as a functional on states, `t_k ≥ 0`), and the weights of the outcomes carrying
the label `(a, x)` add up to `c_x`. -/
theorem solution {I O : Type} [Fintype I] [Fintype O] [Nonempty I] [Nonempty O]
    {K : Type} [Fintype K] (f : K → O × I → ℝ) (hf : IsFineGrained (ElemStates I O) f) :
    ∃ (c : I → ℝ) (lab : K → O × I) (t : K → ℝ),
      (∀ x, 0 ≤ c x) ∧ ∑ x, c x = 1 ∧ (∀ j, 0 ≤ t j) ∧
      (∀ j, ∀ ω ∈ ElemStates I O, pairing (f j) ω = t j * ω (lab j)) ∧
      ∀ a x, ∑ j, (if lab j = (a, x) then t j else 0) = c x := by
  obtain ⟨⟨heff, hsum⟩, hind⟩ := hf
  have hform : ∀ k, ∃ (l : O × I) (τ : ℝ), 0 ≤ τ ∧
      ∀ ω ∈ ElemStates I O, pairing (f k) ω = τ * ω l :=
    fun k => effect_form (f k) (heff k) (hind k)
  choose lab t ht hlt using hform
  set g : O × I → ℝ := fun p => ∑ j, (if lab j = p then t j else 0) with hgdef
  have hg : ∀ ω ∈ ElemStates I O, ∑ p, g p * ω p = 1 := by
    intro ω hω
    rw [← hsum ω hω]
    simp only [hgdef, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), hlt j ω hω]
  have hgdet : ∀ α : I → O, ∑ x, g (α x, x) = 1 := by
    intro α
    rw [← hg (detState α) (detState_mem α), ← pairing_det]
    rfl
  have hconst : ∀ a a' x, g (a, x) = g (a', x) := by
    intro a a' x
    set o0 := Classical.arbitrary O
    have h1 := hgdet (fun x' => if x' = x then a else o0)
    have h2 := hgdet (fun x' => if x' = x then a' else o0)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at h1 h2
    have h3 : ∑ x' ∈ Finset.univ.erase x, g ((if x' = x then a else o0), x') =
        ∑ x' ∈ Finset.univ.erase x, g ((if x' = x then a' else o0), x') := by
      refine Finset.sum_congr rfl fun x' hx' => ?_
      rw [if_neg (Finset.ne_of_mem_erase hx'), if_neg (Finset.ne_of_mem_erase hx')]
    simp only [if_true] at h1 h2
    linarith
  set o0 := Classical.arbitrary O
  refine ⟨fun x => g (o0, x), lab, t, fun x => ?_, ?_, ht, hlt, fun a x => ?_⟩
  · exact Finset.sum_nonneg fun j _ => by split_ifs <;> simp [ht j]
  · exact hgdet (fun _ => o0)
  · exact hconst a o0 x
