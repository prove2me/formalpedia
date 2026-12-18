-- Prove2me | solution 1 for InterdepComplexity.conflict_pair_formulas
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T00:39:04.028289+00:00
-- url     : https://prove2.me/submissions/178d858b-dde6-445e-97db-fae8598f1566

import Mathlib
import Definitions.hex_7c.hex_0c.Def_InterdepComplexity_TwoAgents
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios

-- ===== Solutions/L415/Num.lean =====
section
set_option autoImplicit false

namespace InterdepComplexity.L415

/-! ### Value setting numerics (`β = 1/α`) -/

/-- lower bound on `x_1` forced by agent 2's ratio `u` -/
noncomputable def lowV (β u : ℝ) : ℝ := if u < β then (β - u) / (1 - u) else 0
/-- upper bound on `x_1` forced by agent 1's ratio `v` -/
noncomputable def upV (β v : ℝ) : ℝ := if v < β then (1 - β) / (1 - v) else 1

section
variable {β u v : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)

include hβ hβ1

theorem lowV_bounds (hu : 0 < u) : 0 ≤ lowV β u ∧ lowV β u ≤ 1 := by
  unfold lowV; split_ifs with h
  · have h1 : 0 < 1 - u := by linarith
    refine ⟨div_nonneg (by linarith) h1.le, ?_⟩
    rw [div_le_one h1]; linarith
  · exact ⟨le_rfl, zero_le_one⟩

theorem upV_bounds (hv : 0 < v) : 0 ≤ upV β v ∧ upV β v ≤ 1 := by
  unfold upV; split_ifs with h
  · have h1 : 0 < 1 - v := by linarith
    refine ⟨div_nonneg (by linarith) h1.le, ?_⟩
    rw [div_le_one h1]; linarith
  · exact ⟨zero_le_one, le_rfl⟩

/-- the constraint `β ≤ y v + (1-y) u` is the interval `[lowV u, upV v]` -/
theorem val_iff (hu : 0 < u) (hu1 : u ≤ 1) (hv : 0 < v) (hv1 : v ≤ 1) (h1 : u = 1 ∨ v = 1)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    β ≤ y * v + (1 - y) * u ↔ lowV β u ≤ y ∧ y ≤ upV β v := by
  unfold lowV upV
  split_ifs with hu' hv' hv'
  · rcases h1 with h | h <;> linarith
  · have hv1' : v = 1 := h1.resolve_left (by intro h; linarith)
    subst hv1'
    have h1u : 0 < 1 - u := by linarith
    rw [div_le_iff₀ h1u]
    constructor
    · intro h; exact ⟨by nlinarith, hy1⟩
    · rintro ⟨h, -⟩; nlinarith
  · have hu1' : u = 1 := h1.resolve_right (by intro h; linarith)
    subst hu1'
    have h1v : 0 < 1 - v := by linarith
    rw [le_div_iff₀ h1v]
    constructor
    · intro h; exact ⟨hy0, by nlinarith⟩
    · rintro ⟨-, h⟩; nlinarith
  · push Not at hu' hv'
    constructor
    · intro _; exact ⟨hy0, hy1⟩
    · intro _; nlinarith

theorem conflictF_ge (hu : 0 < u) (hu1 : u ≤ 1) (hv : 0 < v) (hv1 : v ≤ 1) :
    u ≤ conflictF u v ∧ v ≤ conflictF u v := by
  unfold conflictF
  split_ifs with h
  · exact ⟨hu1, hv1⟩
  · have hne : u + v - 2 < 0 := by
      by_contra hc; push Not at hc
      exact h ⟨by linarith, by linarith⟩
    constructor
    · rw [le_div_iff_of_neg hne]; nlinarith [sq_nonneg (1 - u)]
    · rw [le_div_iff_of_neg hne]; nlinarith [sq_nonneg (1 - v)]

/-- conflict pairs: `1/β < 1/f(u, v)` iff the forced interval is empty -/
theorem val_conf (hu : 0 < u) (hu1 : u ≤ 1) (hv : 0 < v) (hv1 : v ≤ 1) :
    1 / β < 1 / conflictF u v ↔ upV β v < lowV β u := by
  obtain ⟨hfu, hfv⟩ := conflictF_ge hβ hβ1 hu hu1 hv hv1
  have hf : 0 < conflictF u v := lt_of_lt_of_le hu hfu
  rw [one_div_lt_one_div hβ hf]
  unfold lowV upV
  constructor
  · intro hlt
    have hu' : u < β := lt_of_le_of_lt hfu hlt
    have hv' : v < β := lt_of_le_of_lt hfv hlt
    rw [if_pos hu', if_pos hv']
    have hne : ¬ (u = 1 ∧ v = 1) := fun h => by linarith [h.1]
    unfold conflictF at hlt
    rw [if_neg hne] at hlt
    have h2 : u + v - 2 < 0 := by linarith
    rw [div_lt_iff_of_neg h2] at hlt
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · intro h
    change upV β v < lowV β u at h
    have hL := lowV_bounds hβ hβ1 hu
    have hU := upV_bounds hβ hβ1 hv
    have hu' : u < β := by
      by_contra hc
      have : lowV β u = 0 := by unfold lowV; rw [if_neg hc]
      linarith
    have hv' : v < β := by
      by_contra hc
      have : upV β v = 1 := by unfold upV; rw [if_neg hc]
      linarith
    unfold lowV upV at h
    rw [if_pos hu', if_pos hv'] at h
    have hne : ¬ (u = 1 ∧ v = 1) := fun h => by linarith [h.1]
    unfold conflictF
    rw [if_neg hne]
    have h2 : u + v - 2 < 0 := by linarith
    rw [div_lt_iff_of_neg h2]
    rw [div_lt_div_iff₀ (by linarith) (by linarith)] at h
    nlinarith

end

/-! ### Cost setting numerics (`P = 1/ρ ≥ 1`) -/

/-- lower bound on `x_1` forced by agent 2's inverse ratio `P` -/
noncomputable def lowC (α P : ℝ) : ℝ := if α < P then (P - α) / (P - 1) else 0
/-- upper bound on `x_1` forced by agent 1's inverse ratio `Q` -/
noncomputable def upC (α Q : ℝ) : ℝ := if α < Q then (α - 1) / (Q - 1) else 1

section
variable {α P Q : ℝ} (hα : 1 ≤ α)
include hα

theorem lowC_bounds (hP : 1 ≤ P) : 0 ≤ lowC α P ∧ lowC α P ≤ 1 := by
  unfold lowC; split_ifs with h
  · have h1 : 0 < P - 1 := by linarith
    refine ⟨div_nonneg (by linarith) h1.le, ?_⟩
    rw [div_le_one h1]; linarith
  · exact ⟨le_rfl, zero_le_one⟩

theorem upC_bounds (hQ : 1 ≤ Q) : 0 ≤ upC α Q ∧ upC α Q ≤ 1 := by
  unfold upC; split_ifs with h
  · have h1 : 0 < Q - 1 := by linarith
    refine ⟨div_nonneg (by linarith) h1.le, ?_⟩
    rw [div_le_one h1]; linarith
  · exact ⟨zero_le_one, le_rfl⟩

/-- the constraint `y Q + (1-y) P ≤ α` is the interval `[lowC P, upC Q]` -/
theorem cost_iff (hP : 1 ≤ P) (hQ : 1 ≤ Q) (h1 : P = 1 ∨ Q = 1)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    y * Q + (1 - y) * P ≤ α ↔ lowC α P ≤ y ∧ y ≤ upC α Q := by
  unfold lowC upC
  split_ifs with hP' hQ' hQ'
  · rcases h1 with h | h <;> linarith
  · have hQ1 : Q = 1 := h1.resolve_left (by intro h; linarith)
    subst hQ1
    have h1P : 0 < P - 1 := by linarith
    rw [div_le_iff₀ h1P]
    constructor
    · intro h; exact ⟨by nlinarith, hy1⟩
    · rintro ⟨h, -⟩; nlinarith
  · have hP1 : P = 1 := h1.resolve_right (by intro h; linarith)
    subst hP1
    have h1Q : 0 < Q - 1 := by linarith
    rw [le_div_iff₀ h1Q]
    constructor
    · intro h; exact ⟨hy0, by nlinarith⟩
    · rintro ⟨-, h⟩; nlinarith
  · push Not at hP' hQ'
    constructor
    · intro _; exact ⟨hy0, hy1⟩
    · intro _; nlinarith

theorem conflictF_le (hP : 1 ≤ P) (hQ : 1 ≤ Q) :
    conflictF P Q ≤ P ∧ conflictF P Q ≤ Q := by
  unfold conflictF
  split_ifs with h
  · exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · have hne : 0 < P + Q - 2 := by
      by_contra hc; push Not at hc
      exact h ⟨by linarith, by linarith⟩
    constructor
    · rw [div_le_iff₀ hne]; nlinarith [sq_nonneg (P - 1)]
    · rw [div_le_iff₀ hne]; nlinarith [sq_nonneg (Q - 1)]

theorem cost_conf (hP : 1 ≤ P) (hQ : 1 ≤ Q) :
    α < conflictF P Q ↔ upC α Q < lowC α P := by
  obtain ⟨hfP, hfQ⟩ := conflictF_le hα hP hQ
  unfold lowC upC
  constructor
  · intro hlt
    have hP' : α < P := lt_of_lt_of_le hlt hfP
    have hQ' : α < Q := lt_of_lt_of_le hlt hfQ
    rw [if_pos hP', if_pos hQ']
    have hne : ¬ (P = 1 ∧ Q = 1) := fun h => by linarith [h.1]
    unfold conflictF at hlt
    rw [if_neg hne] at hlt
    have h2 : 0 < P + Q - 2 := by linarith
    rw [lt_div_iff₀ h2] at hlt
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · intro h
    change upC α Q < lowC α P at h
    have hL := lowC_bounds hα hP
    have hU := upC_bounds hα hQ
    have hP' : α < P := by
      by_contra hc
      have : lowC α P = 0 := by unfold lowC; rw [if_neg hc]
      linarith
    have hQ' : α < Q := by
      by_contra hc
      have : upC α Q = 1 := by unfold upC; rw [if_neg hc]
      linarith
    unfold lowC upC at h
    rw [if_pos hP', if_pos hQ'] at h
    have hne : ¬ (P = 1 ∧ Q = 1) := fun h => by linarith [h.1]
    unfold conflictF
    rw [if_neg hne]
    have h2 : 0 < P + Q - 2 := by linarith
    rw [lt_div_iff₀ h2]
    rw [div_lt_div_iff₀ (by linarith) (by linarith)] at h
    nlinarith

end

end InterdepComplexity.L415
end

-- ===== Solutions/L415/Frame.lean =====
section
set_option autoImplicit false

namespace InterdepComplexity.L415
open Classical

variable {k : ℕ} (σ : SignalOrders 2 k)

/-- reflexive-transitive reachability in the constraint graph -/
def reach (a b : Profile 2 k) : Prop := Relation.ReflTransGen (arc σ) a b

/-- `x_1(s) = max_{a ⪯ s} L(a)` (and `0`) -/
noncomputable def xup (L : Profile 2 k → ℝ) (s : Profile 2 k) : ℝ :=
  ⨆ a : Profile 2 k, if reach σ a s then L a else 0

/-- the two-agent allocation rule with `x_1 = y` -/
def xOf (y : Profile 2 k → ℝ) : AllocRule 2 k := fun i s => if i = 0 then y s else 1 - y s

variable {σ}

section xup
variable (L : Profile 2 k → ℝ) (hL0 : ∀ s, 0 ≤ L s)
include hL0

theorem xup_ge {a s : Profile 2 k} (h : reach σ a s) : L a ≤ xup σ L s := by
  unfold xup
  exact le_ciSup_of_le (Set.finite_range _).bddAbove a (by simp [h])

theorem xup_nonneg (s : Profile 2 k) : 0 ≤ xup σ L s := by
  unfold xup
  apply Real.iSup_nonneg; intro a; split_ifs
  · exact hL0 a
  · exact le_rfl

theorem xup_le (s : Profile 2 k) (c : ℝ) (hc0 : 0 ≤ c) (h : ∀ a, reach σ a s → L a ≤ c) :
    xup σ L s ≤ c := by
  unfold xup
  apply Real.iSup_le _ hc0
  intro a; split_ifs with ha
  · exact h a ha
  · exact hc0

theorem xup_mono {s s' : Profile 2 k} (h : reach σ s s') : xup σ L s ≤ xup σ L s' :=
  xup_le L hL0 s _ (xup_nonneg L hL0 s') fun a ha => xup_ge L hL0 (ha.trans h)

end xup

theorem xOf_mem (y : Profile 2 k → ℝ) (h0 : ∀ s, 0 ≤ y s) (h1 : ∀ s, y s ≤ 1)
    (hm : ∀ a b, arc σ a b → y a ≤ y b) : xOf y ∈ truthfulPolytope σ := by
  refine ⟨fun i s => ?_, fun s => ?_, ?_⟩
  · by_cases hi : i = 0
    · simp [xOf, hi, h0 s]
    · simp [xOf, hi, h1 s]
  · simp [xOf, Fin.sum_univ_two]
  · intro i r t t' h
    obtain rfl | rfl : i = 0 ∨ i = 1 := by
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with h | h <;> simp [h]
    · simp only [xOf, if_true]
      exact hm _ _ (Or.inl ⟨r, t, t', h, rfl, rfl⟩)
    · simp only [xOf, one_ne_zero, if_false]
      have := hm _ _ (Or.inr ⟨r, t, t', h, rfl, rfl⟩)
      linarith

theorem x1_eq {x : AllocRule 2 k} (hx : x ∈ truthfulPolytope σ) (s : Profile 2 k) :
    x 1 s = 1 - x 0 s := by
  have := hx.2.1 s; rw [Fin.sum_univ_two] at this; linarith

theorem arc_mono {x : AllocRule 2 k} (hx : x ∈ truthfulPolytope σ) {a b : Profile 2 k}
    (h : arc σ a b) : x 0 a ≤ x 0 b := by
  rcases h with ⟨r, t, t', hσ, rfl, rfl⟩ | ⟨r, t, t', hσ, rfl, rfl⟩
  · exact hx.2.2 0 r t t' hσ
  · have := hx.2.2 1 r t t' hσ
    rw [x1_eq hx, x1_eq hx] at this
    linarith

theorem reach_mono {x : AllocRule 2 k} (hx : x ∈ truthfulPolytope σ) {a b : Profile 2 k}
    (h : reach σ a b) : x 0 a ≤ x 0 b := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact ih.trans (arc_mono hx hbc)

/-- sufficiency: compatible bounds give a truthful rule inside them -/
theorem frame (L U : Profile 2 k → ℝ) (hL0 : ∀ s, 0 ≤ L s) (hU1 : ∀ s, U s ≤ 1)
    (hU0 : ∀ s, 0 ≤ U s) (hLU : ∀ s, L s ≤ U s) (hP : ∀ a b, Prec σ a b → L a ≤ U b) :
    xOf (xup σ L) ∈ truthfulPolytope σ ∧ ∀ s, L s ≤ xup σ L s ∧ xup σ L s ≤ U s := by
  have hle : ∀ s, xup σ L s ≤ U s := by
    intro s
    apply xup_le L hL0 s _ (hU0 s)
    intro a ha
    by_cases has : a = s
    · subst has; exact hLU a
    · rcases Relation.reflTransGen_iff_eq_or_transGen.1 ha with e | ht
      · exact absurd e.symm has
      · exact hP a s ⟨ht, has⟩
  refine ⟨xOf_mem _ (xup_nonneg L hL0) (fun s => (hle s).trans (hU1 s)) ?_, fun s =>
    ⟨xup_ge L hL0 Relation.ReflTransGen.refl, hle s⟩⟩
  intro a b h
  exact xup_mono L hL0 (Relation.ReflTransGen.single h)

/-- necessity -/
theorem frame_nec {x : AllocRule 2 k} (hx : x ∈ truthfulPolytope σ) (L U : Profile 2 k → ℝ)
    (hb : ∀ s, L s ≤ x 0 s ∧ x 0 s ≤ U s) : ∀ a b, Prec σ a b → L a ≤ U b :=
  fun a b h => (hb a).1.trans ((reach_mono hx h.1.to_reflTransGen).trans (hb b).2)

/-- `x_1` of a deterministic `0/1` lower bound is `0/1` -/
theorem xup_det (L : Profile 2 k → ℝ) (hL : ∀ s, L s = 0 ∨ L s = 1) (s : Profile 2 k) :
    xup σ L s = 0 ∨ xup σ L s = 1 := by
  have hL0 : ∀ s, 0 ≤ L s := fun s => by rcases hL s with h | h <;> simp [h]
  by_cases h : ∃ a, reach σ a s ∧ L a = 1
  · obtain ⟨a, ha, h1⟩ := h
    right
    apply le_antisymm
    · apply xup_le L hL0 s 1 zero_le_one
      intro b _; rcases hL b with h | h <;> simp [h]
    · rw [← h1]; exact xup_ge L hL0 ha
  · left
    push Not at h
    apply le_antisymm
    · apply xup_le L hL0 s 0 le_rfl
      intro b hb
      rcases hL b with h' | h'
      · exact h'.le
      · exact absurd h' (h b hb)
    · exact xup_nonneg L hL0 s

theorem sum_xOf (y : Profile 2 k → ℝ) (ρ : Fin 2 → Profile 2 k → ℝ) (s : Profile 2 k) :
    ∑ i, xOf y i s * ρ i s = y s * ρ 0 s + (1 - y s) * ρ 1 s := by
  simp [xOf, Fin.sum_univ_two]

theorem sumC_xOf (y : Profile 2 k → ℝ) (ρ : Fin 2 → Profile 2 k → ℝ) (s : Profile 2 k) :
    ∑ i, xOf y i s / ρ i s = y s * (1 / ρ 0 s) + (1 - y s) * (1 / ρ 1 s) := by
  simp [xOf, Fin.sum_univ_two, div_eq_mul_inv]

end InterdepComplexity.L415
end

-- ===== Solutions/L415/Main.lean =====
section
set_option autoImplicit false

namespace InterdepComplexity.L415
open Classical

variable {k : ℕ}

/-- deterministic bounds -/
noncomputable def lowD (β u : ℝ) : ℝ := if u < β then 1 else 0
noncomputable def upD (β v : ℝ) : ℝ := if v < β then 0 else 1

theorem det_iff {β u v : ℝ} (hβ1 : β ≤ 1) (h1 : u = 1 ∨ v = 1) {y : ℝ} (hy : y = 0 ∨ y = 1) :
    β ≤ y * v + (1 - y) * u ↔ lowD β u ≤ y ∧ y ≤ upD β v := by
  unfold lowD upD
  rcases hy with rfl | rfl
  · simp only [zero_mul, sub_zero, one_mul, zero_add]
    split_ifs with hu hv <;> constructor <;> intro h <;> first | (exact absurd h (by push Not; linarith)) | simp_all | linarith | skip
    all_goals (first | (constructor <;> norm_num) | (push Not at *; linarith) | (norm_num at h))
  · simp only [one_mul, sub_self, zero_mul, add_zero]
    split_ifs with hu hv <;> constructor <;> intro h <;> first | (exact absurd h (by push Not; linarith)) | simp_all | linarith | skip
    all_goals (first | (constructor <;> norm_num) | (push Not at *; linarith) | (norm_num at h))

theorem det_conf {β u v α : ℝ} (hα : 0 < α) (hβ : β = 1 / α) (hu : 0 < u) (hv : 0 < v) :
    α < min (1 / u) (1 / v) ↔ upD β v < lowD β u := by
  have e1 : α < 1 / u ↔ u < β := by
    rw [hβ, lt_div_iff₀ hu, lt_div_iff₀ hα, mul_comm]
  have e2 : α < 1 / v ↔ v < β := by
    rw [hβ, lt_div_iff₀ hv, lt_div_iff₀ hα, mul_comm]
  rw [lt_min_iff, e1, e2]
  unfold lowD upD
  by_cases h1 : v < β <;> by_cases h2 : u < β <;> simp [h1, h2]

/-- the ratio collection at a profile -/
theorem rc_facts {ρ : Fin 2 → Profile 2 k → ℝ} (hρ : IsRatioCollection ρ) (s : Profile 2 k) :
    0 < ρ 0 s ∧ ρ 0 s ≤ 1 ∧ 0 < ρ 1 s ∧ ρ 1 s ≤ 1 ∧ (ρ 1 s = 1 ∨ ρ 0 s = 1) := by
  refine ⟨(hρ.1 0 s).1, (hρ.1 0 s).2, (hρ.1 1 s).1, (hρ.1 1 s).2, ?_⟩
  obtain ⟨i, hi⟩ := hρ.2 s
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with h | h
  · subst h; exact Or.inr hi
  · subst h; exact Or.inl hi

theorem le_ratioV (ρ : Fin 2 → Profile 2 k → ℝ) (x : AllocRule 2 k) (s : Profile 2 k) :
    1 / ∑ i, x i s * ρ i s ≤ ratioV ρ x := by
  unfold ratioV
  exact le_ciSup (f := fun s => 1 / ∑ i, x i s * ρ i s) (Set.finite_range _).bddAbove s

theorem le_ratioC (ρ : Fin 2 → Profile 2 k → ℝ) (x : AllocRule 2 k) (s : Profile 2 k) :
    ∑ i, x i s / ρ i s ≤ ratioC ρ x := by
  unfold ratioC
  exact le_ciSup (f := fun s => ∑ i, x i s / ρ i s) (Set.finite_range _).bddAbove s

section main
variable (ρ : Fin 2 → Profile 2 k → ℝ) (hρ : IsRatioCollection ρ) (σ : SignalOrders 2 k)
  (α : ℝ) (hα : 1 ≤ α)
include hρ hα

/-- the value constraint at a profile, for `x ∈ T(σ)` -/
theorem valc {x : AllocRule 2 k} (hx : x ∈ truthfulPolytope σ) (s : Profile 2 k) :
    1 / ∑ i, x i s * ρ i s ≤ α ↔ 1 / α ≤ x 0 s * ρ 0 s + (1 - x 0 s) * ρ 1 s := by
  obtain ⟨h0, h01, h1, h11, -⟩ := rc_facts hρ s
  have hx0 := hx.1 0 s
  have hx1 : x 0 s ≤ 1 := by have := hx.1 1 s; rw [x1_eq hx] at this; linarith
  have hS : ∑ i, x i s * ρ i s = x 0 s * ρ 0 s + (1 - x 0 s) * ρ 1 s := by
    rw [Fin.sum_univ_two, x1_eq hx]
  rw [hS]
  have hpos : 0 < x 0 s * ρ 0 s + (1 - x 0 s) * ρ 1 s := by
    rcases eq_or_lt_of_le hx1 with e | lt
    · rw [e]; simp; exact h0
    · have := mul_pos (sub_pos.2 lt) h1; nlinarith [mul_nonneg hx0 h0.le]
  rw [div_le_iff₀ hpos, div_le_iff₀ (by linarith : (0:ℝ) < α)]
  constructor <;> intro h <;> linarith [mul_comm α (x 0 s * ρ 0 s + (1 - x 0 s) * ρ 1 s)]

/-- the cost constraint at a profile, for `x ∈ T(σ)` -/
theorem costc {x : AllocRule 2 k} (hx : x ∈ truthfulPolytope σ) (s : Profile 2 k) :
    ∑ i, x i s / ρ i s ≤ α ↔ x 0 s * (1 / ρ 0 s) + (1 - x 0 s) * (1 / ρ 1 s) ≤ α := by
  rw [Fin.sum_univ_two, x1_eq hx]
  simp only [div_eq_mul_one_div (x 0 s), div_eq_mul_one_div (1 - x 0 s)]

theorem part_det :
    (∃ x ∈ detTruthful σ, ratioD ρ x ≤ α) ↔ ¬ ∃ a b, IsDetConflictPair ρ σ α a b := by
  have hα0 : 0 < α := by linarith
  set β := 1 / α with hβ
  have hβ1 : β ≤ 1 := by rw [hβ, div_le_one hα0]; exact hα
  let L : Profile 2 k → ℝ := fun s => lowD β (ρ 1 s)
  let U : Profile 2 k → ℝ := fun s => upD β (ρ 0 s)
  have hconf : ∀ a b, IsDetConflictPair ρ σ α a b ↔ Prec σ a b ∧ U b < L a := by
    intro a b
    unfold IsDetConflictPair
    rw [det_conf hα0 hβ (rc_facts hρ a).2.2.1 (rc_facts hρ b).1]
  constructor
  · rintro ⟨x, ⟨hx, hdet⟩, hr⟩ ⟨a, b, hab⟩
    have hb : ∀ s, L s ≤ x 0 s ∧ x 0 s ≤ U s := by
      intro s
      have := (valc ρ hρ σ α hα hx s).1 ((le_ratioV ρ x s).trans hr)
      exact (det_iff hβ1 (rc_facts hρ s).2.2.2.2 (hdet 0 s)).1 this
    obtain ⟨hp, hlt⟩ := (hconf a b).1 hab
    exact absurd (frame_nec hx L U hb a b hp) (not_le.2 hlt)
  · intro hno
    have hP : ∀ a b, Prec σ a b → L a ≤ U b := by
      intro a b hp
      by_contra hc
      exact hno ⟨a, b, (hconf a b).2 ⟨hp, not_le.1 hc⟩⟩
    have hL01 : ∀ s, L s = 0 ∨ L s = 1 := fun s => by
      simp only [L, lowD]; split_ifs <;> simp
    have hL0 : ∀ s, 0 ≤ L s := fun s => by rcases hL01 s with h | h <;> simp [h]
    have hU0 : ∀ s, 0 ≤ U s := fun s => by simp only [U, upD]; split_ifs <;> norm_num
    have hU1 : ∀ s, U s ≤ 1 := fun s => by simp only [U, upD]; split_ifs <;> norm_num
    have hLU : ∀ s, L s ≤ U s := by
      intro s
      obtain ⟨h0, h01, h1, h11, hone⟩ := rc_facts hρ s
      simp only [L, U, lowD, upD]
      split_ifs with h2 h3 <;> try norm_num
      rcases hone with h | h <;> linarith
    obtain ⟨hmem, hb⟩ := frame L U hL0 hU1 hU0 hLU hP
    refine ⟨xOf (xup σ L), ⟨hmem, fun i s => ?_⟩, ?_⟩
    · rcases xup_det (σ := σ) L hL01 s with h | h <;> by_cases hi : i = 0 <;>
        simp only [xOf, hi, if_true, if_false, h] <;> norm_num
    · unfold ratioD ratioV
      apply Real.iSup_le _ hα0.le
      intro s
      apply (valc ρ hρ σ α hα hmem s).2
      have e : xOf (xup σ L) 0 s = xup σ L s := by simp [xOf]
      rw [e]
      exact (det_iff hβ1 (rc_facts hρ s).2.2.2.2 (xup_det (σ := σ) L hL01 s)).2 (hb s)

theorem part_val :
    (∃ x ∈ truthfulPolytope σ, ratioV ρ x ≤ α) ↔ ¬ ∃ a b, IsValueConflictPair ρ σ α a b := by
  have hα0 : 0 < α := by linarith
  set β := 1 / α with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 := by rw [hβ, div_le_one hα0]; exact hα
  have hαβ : 1 / β = α := by rw [hβ, one_div_one_div]
  let L : Profile 2 k → ℝ := fun s => lowV β (ρ 1 s)
  let U : Profile 2 k → ℝ := fun s => upV β (ρ 0 s)
  have hconf : ∀ a b, IsValueConflictPair ρ σ α a b ↔ Prec σ a b ∧ U b < L a := by
    intro a b
    unfold IsValueConflictPair
    rw [← hαβ, val_conf hβ0 hβ1 (rc_facts hρ a).2.2.1 (rc_facts hρ a).2.2.2.1
      (rc_facts hρ b).1 (rc_facts hρ b).2.1]
  have hcons : ∀ s y, 0 ≤ y → y ≤ 1 →
      (β ≤ y * ρ 0 s + (1 - y) * ρ 1 s ↔ L s ≤ y ∧ y ≤ U s) := by
    intro s y hy0 hy1
    obtain ⟨h0, h01, h1, h11, hone⟩ := rc_facts hρ s
    exact val_iff hβ0 hβ1 h1 h11 h0 h01 hone hy0 hy1
  constructor
  · rintro ⟨x, hx, hr⟩ ⟨a, b, hab⟩
    have hb : ∀ s, L s ≤ x 0 s ∧ x 0 s ≤ U s := by
      intro s
      have hx1 : x 0 s ≤ 1 := by have := hx.1 1 s; rw [x1_eq hx] at this; linarith
      exact (hcons s _ (hx.1 0 s) hx1).1 ((valc ρ hρ σ α hα hx s).1 ((le_ratioV ρ x s).trans hr))
    obtain ⟨hp, hlt⟩ := (hconf a b).1 hab
    exact absurd (frame_nec hx L U hb a b hp) (not_le.2 hlt)
  · intro hno
    have hP : ∀ a b, Prec σ a b → L a ≤ U b := by
      intro a b hp
      by_contra hc
      exact hno ⟨a, b, (hconf a b).2 ⟨hp, not_le.1 hc⟩⟩
    have hL0 : ∀ s, 0 ≤ L s := fun s => (lowV_bounds hβ0 hβ1 (rc_facts hρ s).2.2.1).1
    have hU0 : ∀ s, 0 ≤ U s := fun s => (upV_bounds hβ0 hβ1 (rc_facts hρ s).1).1
    have hU1 : ∀ s, U s ≤ 1 := fun s => (upV_bounds hβ0 hβ1 (rc_facts hρ s).1).2
    have hLU : ∀ s, L s ≤ U s := by
      intro s
      have hL1 := (lowV_bounds hβ0 hβ1 (rc_facts hρ s).2.2.1).2
      obtain ⟨h0, h01, h1, h11, hone⟩ := rc_facts hρ s
      simp only [L, U, lowV, upV]
      split_ifs with h2 h3
      · rcases hone with h | h <;> linarith
      · exact (by simpa [lowV, h2] using hL1)
      · exact div_nonneg (by linarith) (by linarith)
      · norm_num
    obtain ⟨hmem, hb⟩ := frame L U hL0 hU1 hU0 hLU hP
    refine ⟨xOf (xup σ L), hmem, ?_⟩
    unfold ratioV
    apply Real.iSup_le _ hα0.le
    intro s
    apply (valc ρ hρ σ α hα hmem s).2
    have e : xOf (xup σ L) 0 s = xup σ L s := by simp [xOf]
    rw [e]
    exact (hcons s _ (xup_nonneg L hL0 s) ((hb s).2.trans (hU1 s))).2 (hb s)

theorem part_cost :
    (∃ x ∈ truthfulPolytope σ, ratioC ρ x ≤ α) ↔ ¬ ∃ a b, IsCostConflictPair ρ σ α a b := by
  have hα0 : 0 < α := by linarith
  let L : Profile 2 k → ℝ := fun s => lowC α (1 / ρ 1 s)
  let U : Profile 2 k → ℝ := fun s => upC α (1 / ρ 0 s)
  have hinv : ∀ i s, 1 ≤ 1 / ρ i s := fun i s => by
    rw [le_div_iff₀ (hρ.1 i s).1, one_mul]; exact (hρ.1 i s).2
  have hconf : ∀ a b, IsCostConflictPair ρ σ α a b ↔ Prec σ a b ∧ U b < L a := by
    intro a b
    unfold IsCostConflictPair
    rw [cost_conf hα (hinv 1 a) (hinv 0 b)]
  have hcons : ∀ s y, 0 ≤ y → y ≤ 1 →
      (y * (1 / ρ 0 s) + (1 - y) * (1 / ρ 1 s) ≤ α ↔ L s ≤ y ∧ y ≤ U s) := by
    intro s y hy0 hy1
    obtain ⟨h0, h01, h1, h11, hone⟩ := rc_facts hρ s
    have hone' : 1 / ρ 1 s = 1 ∨ 1 / ρ 0 s = 1 := by
      rcases hone with h | h
      · left; rw [h]; norm_num
      · right; rw [h]; norm_num
    exact cost_iff hα (hinv 1 s) (hinv 0 s) hone' hy0 hy1
  constructor
  · rintro ⟨x, hx, hr⟩ ⟨a, b, hab⟩
    have hb : ∀ s, L s ≤ x 0 s ∧ x 0 s ≤ U s := by
      intro s
      have hx1 : x 0 s ≤ 1 := by have := hx.1 1 s; rw [x1_eq hx] at this; linarith
      exact (hcons s _ (hx.1 0 s) hx1).1 ((costc ρ hρ σ α hα hx s).1 ((le_ratioC ρ x s).trans hr))
    obtain ⟨hp, hlt⟩ := (hconf a b).1 hab
    exact absurd (frame_nec hx L U hb a b hp) (not_le.2 hlt)
  · intro hno
    have hP : ∀ a b, Prec σ a b → L a ≤ U b := by
      intro a b hp
      by_contra hc
      exact hno ⟨a, b, (hconf a b).2 ⟨hp, not_le.1 hc⟩⟩
    have hL0 : ∀ s, 0 ≤ L s := fun s => (lowC_bounds hα (hinv 1 s)).1
    have hU0 : ∀ s, 0 ≤ U s := fun s => (upC_bounds hα (hinv 0 s)).1
    have hU1 : ∀ s, U s ≤ 1 := fun s => (upC_bounds hα (hinv 0 s)).2
    have hLU : ∀ s, L s ≤ U s := by
      intro s
      have hL1 := (lowC_bounds hα (hinv 1 s)).2
      have hU0' := hU0 s
      obtain ⟨h0, h01, h1, h11, hone⟩ := rc_facts hρ s
      have hP1 := hinv 1 s
      have hQ1 := hinv 0 s
      simp only [L, U, lowC, upC] at hL1 hU0' ⊢
      split_ifs at hL1 hU0' ⊢ with h2 h3
      · rcases hone with h | h
        · rw [h] at h2; norm_num at h2; linarith
        · rw [h] at h3; norm_num at h3; linarith
      · exact hL1
      · exact hU0'
      · norm_num
    obtain ⟨hmem, hb⟩ := frame L U hL0 hU1 hU0 hLU hP
    refine ⟨xOf (xup σ L), hmem, ?_⟩
    unfold ratioC
    apply Real.iSup_le _ hα0.le
    intro s
    apply (costc ρ hρ σ α hα hmem s).2
    have e : xOf (xup σ L) 0 s = xup σ L s := by simp [xOf]
    rw [e]
    exact (hcons s _ (xup_nonneg L hL0 s) ((hb s).2.trans (hU1 s))).2 (hb s)

end main

end InterdepComplexity.L415
end

-- ===== Solutions/L415/CPF.lean =====
section
set_option autoImplicit false

namespace InterdepComplexity.L415

variable {k : ℕ}

/-- the max-formula is the least ratio, given the conflict-pair characterization -/
theorem isLeast_of (σ : SignalOrders 2 k) (Rf : AllocRule 2 k → ℝ) (Sx : Set (AllocRule 2 k))
    (P : Profile 2 k → Profile 2 k → ℝ) (Conf : ℝ → Profile 2 k → Profile 2 k → Prop)
    (hconf : ∀ α a b, Conf α a b ↔ Prec σ a b ∧ α < P a b)
    (hpart : ∀ α, 1 ≤ α → ((∃ x ∈ Sx, Rf x ≤ α) ↔ ¬ ∃ a b, Conf α a b))
    (hge1 : ∀ x ∈ Sx, 1 ≤ Rf x) :
    IsLeast (Rf '' Sx) (sSup ({1} ∪ {r | ∃ a b, Prec σ a b ∧ r = P a b})) := by
  set S := ({1} ∪ {r | ∃ a b, Prec σ a b ∧ r = P a b} : Set ℝ) with hS
  have hbdd : BddAbove S := by
    refine BddAbove.mono (t := ({1} : Set ℝ) ∪ Set.range fun p : Profile 2 k × Profile 2 k =>
      P p.1 p.2) ?_ ((bddAbove_singleton (a := (1 : ℝ))).union (Set.finite_range fun p : Profile 2 k × Profile 2 k =>
      P p.1 p.2).bddAbove)
    rintro r (hr | ⟨a, b, -, rfl⟩)
    · exact Or.inl hr
    · exact Or.inr ⟨(a, b), rfl⟩
  have hne : S.Nonempty := ⟨1, Or.inl rfl⟩
  have hF1 : 1 ≤ sSup S := le_csSup hbdd (Or.inl rfl)
  have hFP : ∀ a b, Prec σ a b → P a b ≤ sSup S := fun a b h =>
    le_csSup hbdd (Or.inr ⟨a, b, h, rfl⟩)
  -- lower bound
  have hlow : ∀ x ∈ Sx, sSup S ≤ Rf x := by
    intro x hx
    have hR := hge1 x hx
    have hno := (hpart (Rf x) hR).1 ⟨x, hx, le_rfl⟩
    apply csSup_le hne
    rintro r (hr | ⟨a, b, hab, rfl⟩)
    · rw [Set.mem_singleton_iff.1 hr]; exact hR
    · by_contra hc
      exact hno ⟨a, b, (hconf _ a b).2 ⟨hab, not_le.1 hc⟩⟩
  -- attained
  obtain ⟨x, hx, hxr⟩ := (hpart (sSup S) hF1).2 (by
    rintro ⟨a, b, h⟩
    obtain ⟨hab, hlt⟩ := (hconf _ a b).1 h
    exact absurd (hFP a b hab) (not_le.2 hlt))
  exact ⟨⟨x, hx, le_antisymm hxr (hlow x hx)⟩, by rintro _ ⟨y, hy, rfl⟩; exact hlow y hy⟩

theorem one_le_ratioV {ρ : Fin 2 → Profile 2 k → ℝ} (hρ : IsRatioCollection ρ) (hk : 0 < k)
    {σ : SignalOrders 2 k} {x : AllocRule 2 k} (hx : x ∈ truthfulPolytope σ) : 1 ≤ ratioV ρ x := by
  let s : Profile 2 k := fun _ => ⟨0, hk⟩
  refine le_trans ?_ (le_ratioV ρ x s)
  have hS : ∑ i, x i s * ρ i s ≤ 1 := by
    calc ∑ i, x i s * ρ i s ≤ ∑ i, x i s :=
          Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hx.1 i s) (hρ.1 i s).2
      _ = 1 := hx.2.1 s
  have hpos : 0 < ∑ i, x i s * ρ i s := by
    obtain ⟨h0, -, h1, -, -⟩ := rc_facts hρ s
    rw [Fin.sum_univ_two, x1_eq hx]
    have hx0 := hx.1 0 s
    have hx1 : x 0 s ≤ 1 := by have := hx.1 1 s; rw [x1_eq hx] at this; linarith
    rcases eq_or_lt_of_le hx1 with e | lt
    · rw [e]; simp; exact h0
    · have := mul_pos (sub_pos.2 lt) h1; nlinarith [mul_nonneg hx0 h0.le]
  rw [le_div_iff₀ hpos, one_mul]; exact hS

theorem one_le_ratioC {ρ : Fin 2 → Profile 2 k → ℝ} (hρ : IsRatioCollection ρ) (hk : 0 < k)
    {σ : SignalOrders 2 k} {x : AllocRule 2 k} (hx : x ∈ truthfulPolytope σ) : 1 ≤ ratioC ρ x := by
  let s : Profile 2 k := fun _ => ⟨0, hk⟩
  refine le_trans ?_ (le_ratioC ρ x s)
  calc (1 : ℝ) = ∑ i, x i s := (hx.2.1 s).symm
    _ ≤ ∑ i, x i s / ρ i s := Finset.sum_le_sum fun i _ => by
        rw [le_div_iff₀ (hρ.1 i s).1]
        exact mul_le_of_le_one_right (hx.1 i s) (hρ.1 i s).2

end InterdepComplexity.L415

open InterdepComplexity InterdepComplexity.L415 in
theorem solution {k : ℕ} (hk : 0 < k) (ρ : Fin 2 → Profile 2 k → ℝ)
    (hρ : IsRatioCollection ρ) (σ : SignalOrders 2 k) :
    IsLeast (ratioV ρ '' truthfulPolytope σ) (formulaV ρ σ) ∧
    IsLeast (ratioC ρ '' truthfulPolytope σ) (formulaC ρ σ) ∧
    IsLeast (ratioD ρ '' detTruthful σ) (formulaD ρ σ) := by
  refine ⟨?_, ?_, ?_⟩
  · exact isLeast_of σ (ratioV ρ) _ (fun a b => 1 / conflictF (ρ 1 a) (ρ 0 b))
      (IsValueConflictPair ρ σ) (fun _ _ _ => Iff.rfl) (fun α hα => part_val ρ hρ σ α hα)
      (fun x hx => one_le_ratioV hρ hk hx)
  · exact isLeast_of σ (ratioC ρ) _ (fun a b => conflictF (1 / ρ 1 a) (1 / ρ 0 b))
      (IsCostConflictPair ρ σ) (fun _ _ _ => Iff.rfl) (fun α hα => part_cost ρ hρ σ α hα)
      (fun x hx => one_le_ratioC hρ hk hx)
  · exact isLeast_of σ (ratioD ρ) _ (fun a b => min (1 / ρ 1 a) (1 / ρ 0 b))
      (IsDetConflictPair ρ σ) (fun _ _ _ => Iff.rfl) (fun α hα => part_det ρ hρ σ α hα)
      (fun x hx => one_le_ratioV hρ hk hx.1)
end
