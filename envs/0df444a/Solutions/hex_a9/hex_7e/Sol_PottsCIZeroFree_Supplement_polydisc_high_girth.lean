-- Prove2me | solution 1 for PottsCIZeroFree.Supplement.polydisc_high_girth
-- status  : ACCEPTED   (prove)
-- author  : @ANON CHIHAYA
-- created : 2026-12-08T14:11:02.184854+00:00
-- url     : https://prove2.me/submissions/af06b47f-3418-402e-9d3c-b1c6e675313a

import Mathlib
import Definitions.hex_dc.hex_43.Def_PottsCIZeroFree_normPinnedPoly
import Definitions.hex_90.hex_a9.Def_PottsCIZeroFree_Supplement_fieldNormPinned

/-!
# `PottsCIZeroFree.Supplement.polydisc_high_girth`

Theorem 5.2 (Lee–Yang polydisc) in one regime: Δ ≥ 3, q ≥ Δ + 3, girth ≥ g_LY(q, Δ).

The first part of this file is a transplant of the Lean formalization of the paper
(https://github.com/KeShih/coupling-independence-implies-zero-freeness, namespaces
`ZeroFreeness.*` and `PottsCI.*`): modules in topological order, each wrapped in its own
`section`, with the `import` lines removed and every declaration that this theorem does not use
deleted.  Comments were removed to stay below the platform's source-size limit.  The exhaustive
`decide` checks of the Vigoda and Carlson--Vigoda certificates were replaced by equivalent
kernel-checked factorisations, and some proofs were rewritten for compile speed (`simp only`
calls reported by `simp?`, `linarith` for `nlinarith`) without changing any statement.  One Mathlib
instance is switched off for the whole file, since the repository never imports it and it would
change elaborated instance terms.  The bridge to the platform definitions and the final `solution`
follow at the end.
-/

set_option linter.all false

attribute [-instance] SimpleGraph.instDecidableRelReachable

section
set_option autoImplicit true

namespace PottsCI

open Finset

variable {S : Type*} {T : Type*} {U : Type*} {S' : Type*} {T' : Type*}
variable [Fintype S] [Fintype T] [Fintype U] [Fintype S'] [Fintype T']

@[ext]
structure FinDist (S : Type*) [Fintype S] where

  w : S → ℝ
  nonneg : ∀ x, 0 ≤ w x
  sum_one : ∑ x, w x = 1

namespace FinDist

lemma le_one (μ : FinDist S) (x : S) : μ.w x ≤ 1 := by
  have h := Finset.single_le_sum (f := μ.w) (fun i _ => μ.nonneg i) (Finset.mem_univ x)
  simpa only [ge_iff_le, μ.sum_one] using h

def pure [DecidableEq S] (x₀ : S) : FinDist S where
  w := fun x => if x = x₀ then 1 else 0
  nonneg := fun x => by split <;> norm_num
  sum_one := by simp only [sum_ite_eq', mem_univ, ↓reduceIte]

def bind (μ : FinDist S) (K : S → FinDist T) : FinDist T where
  w := fun y => ∑ x, μ.w x * (K x).w y
  nonneg := fun y => Finset.sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) ((K x).nonneg y)
  sum_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, FinDist.sum_one, mul_one]
    exact μ.sum_one

@[simp] lemma bind_w (μ : FinDist S) (K : S → FinDist T) (y : T) :
    (μ.bind K).w y = ∑ x, μ.w x * (K x).w y := rfl

structure Coupling (μ : FinDist S) (ν : FinDist T) where

  w : S → T → ℝ
  nonneg : ∀ x y, 0 ≤ w x y
  sum_row : ∀ x, ∑ y, w x y = μ.w x
  sum_col : ∀ y, ∑ x, w x y = ν.w y

namespace Coupling

variable {μ : FinDist S} {ν : FinDist T} {ρ : FinDist U}

def prod (μ : FinDist S) (ν : FinDist T) : Coupling μ ν where
  w := fun x y => μ.w x * ν.w y
  nonneg := fun x y => mul_nonneg (μ.nonneg x) (ν.nonneg y)
  sum_row := fun x => by rw [← Finset.mul_sum, ν.sum_one, mul_one]
  sum_col := fun y => by rw [← Finset.sum_mul, μ.sum_one, one_mul]

def diag [DecidableEq S] (α : FinDist S) : Coupling α α where
  w := fun x y => if y = x then α.w x else 0
  nonneg := fun x y => by
    split
    · exact α.nonneg x
    · exact le_rfl
  sum_row := fun x => by simp only [sum_ite_eq', mem_univ, ↓reduceIte]
  sum_col := fun y => by
    rw [Finset.sum_eq_single y]
    · simp only [↓reduceIte]
    · intro x _ hxy
      exact if_neg fun h => hxy h.symm
    · intro h
      exact absurd (Finset.mem_univ y) h

lemma total_mass (γ : Coupling μ ν) : ∑ x, ∑ y, γ.w x y = 1 := by
  simp_rw [γ.sum_row]; exact μ.sum_one

lemma eq_zero_of_col (γ : Coupling μ ν) {y : T} (hy : ν.w y = 0) (x : S) : γ.w x y = 0 := by
  have h0 : ∑ x, γ.w x y = 0 := by rw [γ.sum_col y, hy]
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => γ.nonneg i y)).mp h0 x (Finset.mem_univ x)

lemma eq_zero_of_row (γ : Coupling μ ν) {x : S} (hx : μ.w x = 0) (y : T) : γ.w x y = 0 := by
  have h0 : ∑ y, γ.w x y = 0 := by rw [γ.sum_row x, hx]
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => γ.nonneg x j)).mp h0 y (Finset.mem_univ y)

def cost (γ : Coupling μ ν) (d : S → T → ℝ) : ℝ := ∑ x, ∑ y, γ.w x y * d x y

lemma cost_nonneg (γ : Coupling μ ν) {d : S → T → ℝ} (hd : ∀ x y, 0 ≤ d x y) :
    0 ≤ γ.cost d :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (γ.nonneg x y) (hd x y)

private lemma glue_sum_z (γ₁ : Coupling μ ν) (γ₂ : Coupling ν ρ) (x : S) (y : T) :
    ∑ z, γ₁.w x y * γ₂.w y z / ν.w y = γ₁.w x y := by
  by_cases hy : ν.w y = 0
  · simp only [γ₁.eq_zero_of_col hy, zero_mul, zero_div, sum_const_zero]
  · have hstep : ∑ z, γ₁.w x y * γ₂.w y z / ν.w y
        = γ₁.w x y * (∑ z, γ₂.w y z) / ν.w y := by
      rw [Finset.mul_sum, Finset.sum_div]
    rw [hstep, γ₂.sum_row y, mul_div_assoc, div_self hy, mul_one]

private lemma glue_sum_x (γ₁ : Coupling μ ν) (γ₂ : Coupling ν ρ) (y : T) (z : U) :
    ∑ x, γ₁.w x y * γ₂.w y z / ν.w y = γ₂.w y z := by
  by_cases hy : ν.w y = 0
  · simp only [γ₂.eq_zero_of_row hy, mul_zero, zero_div, sum_const_zero]
  · have hstep : ∑ x, γ₁.w x y * γ₂.w y z / ν.w y
        = (∑ x, γ₁.w x y) * γ₂.w y z / ν.w y := by
      rw [Finset.sum_mul, Finset.sum_div]
    rw [hstep, γ₁.sum_col y, mul_comm, mul_div_assoc, div_self hy, mul_one]

noncomputable def glue (γ₁ : Coupling μ ν) (γ₂ : Coupling ν ρ) : Coupling μ ρ where
  w := fun x z => ∑ y, γ₁.w x y * γ₂.w y z / ν.w y
  nonneg := fun x z => Finset.sum_nonneg fun y _ =>
    div_nonneg (mul_nonneg (γ₁.nonneg x y) (γ₂.nonneg y z)) (ν.nonneg y)
  sum_row := fun x => by
    rw [Finset.sum_comm]
    simp_rw [glue_sum_z γ₁ γ₂ x]
    exact γ₁.sum_row x
  sum_col := fun z => by
    rw [Finset.sum_comm]
    simp_rw [glue_sum_x γ₁ γ₂ (z := z)]
    exact γ₂.sum_col z

lemma glue_cost_le (γ₁ : Coupling μ ν) (γ₂ : Coupling ν ρ)
    {d₁ : S → T → ℝ} {d₂ : T → U → ℝ} {d₃ : S → U → ℝ}
    (htri : ∀ x y z, d₃ x z ≤ d₁ x y + d₂ y z) :
    (γ₁.glue γ₂).cost d₃ ≤ γ₁.cost d₁ + γ₂.cost d₂ := by
  have ht0 : ∀ (x : S) (y : T) (z : U), 0 ≤ γ₁.w x y * γ₂.w y z / ν.w y := fun x y z =>
    div_nonneg (mul_nonneg (γ₁.nonneg x y) (γ₂.nonneg y z)) (ν.nonneg y)
  have hexpand : (γ₁.glue γ₂).cost d₃
      = ∑ x, ∑ z, ∑ y, γ₁.w x y * γ₂.w y z / ν.w y * d₃ x z := by
    unfold cost glue
    simp_rw [Finset.sum_mul]
  have hbound : ∑ x, ∑ z, ∑ y, γ₁.w x y * γ₂.w y z / ν.w y * d₃ x z
      ≤ ∑ x, ∑ z, ∑ y, γ₁.w x y * γ₂.w y z / ν.w y * (d₁ x y + d₂ y z) :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ =>
      Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (htri x y z) (ht0 x y z)
  have h1 : ∑ x, ∑ z, ∑ y, γ₁.w x y * γ₂.w y z / ν.w y * d₁ x y = γ₁.cost d₁ := by
    unfold cost
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul, glue_sum_z γ₁ γ₂ x y]
  have h2 : ∑ x, ∑ z, ∑ y, γ₁.w x y * γ₂.w y z / ν.w y * d₂ y z = γ₂.cost d₂ := by
    unfold cost
    calc ∑ x, ∑ z, ∑ y, γ₁.w x y * γ₂.w y z / ν.w y * d₂ y z
        = ∑ z, ∑ x, ∑ y, γ₁.w x y * γ₂.w y z / ν.w y * d₂ y z := Finset.sum_comm
      _ = ∑ z, ∑ y, ∑ x, γ₁.w x y * γ₂.w y z / ν.w y * d₂ y z :=
          Finset.sum_congr rfl fun z _ => Finset.sum_comm
      _ = ∑ z, ∑ y, γ₂.w y z * d₂ y z := by
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_mul, glue_sum_x γ₁ γ₂ y z]
      _ = ∑ y, ∑ z, γ₂.w y z * d₂ y z := Finset.sum_comm
  have hsplit : ∑ x, ∑ z, ∑ y, γ₁.w x y * γ₂.w y z / ν.w y * (d₁ x y + d₂ y z)
      = γ₁.cost d₁ + γ₂.cost d₂ := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [h1, h2]
  rw [hexpand]
  exact hbound.trans_eq hsplit

def mixBind {α : FinDist S} {β : FinDist T} (γ : Coupling α β)
    (K : S → FinDist S') (L : T → FinDist T')
    (κ : ∀ x y, Coupling (K x) (L y)) : Coupling (α.bind K) (β.bind L) where
  w := fun s' t' => ∑ x, ∑ y, γ.w x y * (κ x y).w s' t'
  nonneg := fun s' t' => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (γ.nonneg x y) ((κ x y).nonneg s' t')
  sum_row := fun s' => by
    calc ∑ t', ∑ x, ∑ y, γ.w x y * (κ x y).w s' t'
        = ∑ x, ∑ t', ∑ y, γ.w x y * (κ x y).w s' t' := Finset.sum_comm
      _ = ∑ x, ∑ y, ∑ t', γ.w x y * (κ x y).w s' t' :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x, ∑ y, γ.w x y * (K x).w s' := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.mul_sum, (κ x y).sum_row s']
      _ = ∑ x, α.w x * (K x).w s' := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_mul, γ.sum_row x]
      _ = (α.bind K).w s' := rfl
  sum_col := fun t' => by
    calc ∑ s', ∑ x, ∑ y, γ.w x y * (κ x y).w s' t'
        = ∑ x, ∑ s', ∑ y, γ.w x y * (κ x y).w s' t' := Finset.sum_comm
      _ = ∑ x, ∑ y, ∑ s', γ.w x y * (κ x y).w s' t' :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x, ∑ y, γ.w x y * (L y).w t' := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.mul_sum, (κ x y).sum_col t']
      _ = ∑ y, ∑ x, γ.w x y * (L y).w t' := Finset.sum_comm
      _ = ∑ y, β.w y * (L y).w t' := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_mul, γ.sum_col y]
      _ = (β.bind L).w t' := rfl

lemma mixBind_cost {α : FinDist S} {β : FinDist T} (γ : Coupling α β)
    (K : S → FinDist S') (L : T → FinDist T') (κ : ∀ x y, Coupling (K x) (L y))
    (d : S' → T' → ℝ) :
    (γ.mixBind K L κ).cost d = ∑ x, ∑ y, γ.w x y * (κ x y).cost d := by
  unfold cost mixBind
  calc ∑ s', ∑ t', (∑ x, ∑ y, γ.w x y * (κ x y).w s' t') * d s' t'
      = ∑ s', ∑ t', ∑ x, ∑ y, γ.w x y * (κ x y).w s' t' * d s' t' := by
        refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun t' _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
    _ = ∑ s', ∑ x, ∑ t', ∑ y, γ.w x y * (κ x y).w s' t' * d s' t' :=
        Finset.sum_congr rfl fun s' _ => Finset.sum_comm
    _ = ∑ x, ∑ s', ∑ t', ∑ y, γ.w x y * (κ x y).w s' t' * d s' t' := Finset.sum_comm
    _ = ∑ x, ∑ s', ∑ y, ∑ t', γ.w x y * (κ x y).w s' t' * d s' t' :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun s' _ => Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ s', ∑ t', γ.w x y * (κ x y).w s' t' * d s' t' :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x, ∑ y, γ.w x y * (κ x y).cost d := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        unfold cost
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t' _ => ?_
        rw [mul_assoc]

end Coupling

def costSet (d : S → T → ℝ) (μ : FinDist S) (ν : FinDist T) : Set ℝ :=
  Set.range fun γ : Coupling μ ν => γ.cost d

lemma costSet_nonempty (d : S → T → ℝ) (μ : FinDist S) (ν : FinDist T) :
    (costSet d μ ν).Nonempty := ⟨_, ⟨Coupling.prod μ ν, rfl⟩⟩

lemma costSet_bddBelow {d : S → T → ℝ} (hd : ∀ x y, 0 ≤ d x y) (μ : FinDist S) (ν : FinDist T) :
    BddBelow (costSet d μ ν) := by
  refine ⟨0, ?_⟩
  rintro r ⟨γ, rfl⟩
  exact γ.cost_nonneg hd

noncomputable def W (d : S → T → ℝ) (μ : FinDist S) (ν : FinDist T) : ℝ :=
  sInf (costSet d μ ν)

section Wlemmas

variable {d : S → T → ℝ} {μ : FinDist S} {ν : FinDist T}

lemma W_le_cost (hd : ∀ x y, 0 ≤ d x y) (γ : Coupling μ ν) :
    W d μ ν ≤ γ.cost d :=
  csInf_le (costSet_bddBelow hd μ ν) ⟨γ, rfl⟩

lemma W_nonneg (hd : ∀ x y, 0 ≤ d x y) : 0 ≤ W d μ ν := by
  refine le_csInf (costSet_nonempty d μ ν) ?_
  rintro r ⟨γ, rfl⟩
  exact γ.cost_nonneg hd

lemma le_W {c : ℝ} (h : ∀ γ : Coupling μ ν, c ≤ γ.cost d) : c ≤ W d μ ν := by
  refine le_csInf (costSet_nonempty d μ ν) ?_
  rintro r ⟨γ, rfl⟩
  exact h γ

lemma exists_coupling_lt (_hd : ∀ x y, 0 ≤ d x y) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : Coupling μ ν, γ.cost d < W d μ ν + ε := by
  obtain ⟨r, hr, hlt⟩ := exists_lt_of_csInf_lt (costSet_nonempty d μ ν)
    (lt_add_of_pos_right (W d μ ν) hε)
  obtain ⟨γ, rfl⟩ := hr
  exact ⟨γ, hlt⟩

end Wlemmas

lemma W_self [DecidableEq S] {d : S → S → ℝ} (hd : ∀ x y, 0 ≤ d x y)
    (hd0 : ∀ x, d x x = 0) (μ : FinDist S) : W d μ μ = 0 := by
  refine le_antisymm ?_ (W_nonneg hd)
  have hcost : (Coupling.diag μ).cost d = 0 := by
    unfold Coupling.cost
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    show (if y = x then μ.w x else 0) * d x y = 0
    rcases eq_or_ne y x with h | h
    · subst h; rw [if_pos rfl, hd0, mul_zero]
    · rw [if_neg h, zero_mul]
  calc W d μ μ ≤ (Coupling.diag μ).cost d := W_le_cost hd _
    _ = 0 := hcost

lemma W_triangle {d₁ : S → T → ℝ} {d₂ : T → U → ℝ} {d₃ : S → U → ℝ}
    (hd₁ : ∀ x y, 0 ≤ d₁ x y) (hd₂ : ∀ x y, 0 ≤ d₂ x y) (hd₃ : ∀ x y, 0 ≤ d₃ x y)
    (htri : ∀ x y z, d₃ x z ≤ d₁ x y + d₂ y z)
    (μ : FinDist S) (ν : FinDist T) (ρ : FinDist U) :
    W d₃ μ ρ ≤ W d₁ μ ν + W d₂ ν ρ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨γ₁, h₁⟩ := exists_coupling_lt (μ := μ) (ν := ν) hd₁ (half_pos hε)
  obtain ⟨γ₂, h₂⟩ := exists_coupling_lt (μ := ν) (ν := ρ) hd₂ (half_pos hε)
  have hglue := γ₁.glue_cost_le γ₂ htri
  have hW := W_le_cost hd₃ (γ₁.glue γ₂)
  linarith

lemma W_bind_le {d' : S' → T' → ℝ} (hd' : ∀ x y, 0 ≤ d' x y)
    {α : FinDist S} {β : FinDist T} (γ : Coupling α β)
    (K : S → FinDist S') (L : T → FinDist T') :
    W d' (α.bind K) (β.bind L) ≤ ∑ x, ∑ y, γ.w x y * W d' (K x) (L y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hκ : ∀ x : S, ∀ y : T, ∃ κ : Coupling (K x) (L y),
      κ.cost d' < W d' (K x) (L y) + ε := fun x y => exists_coupling_lt hd' hε
  choose κ hκ using hκ
  have h1 : W d' (α.bind K) (β.bind L) ≤ (γ.mixBind K L κ).cost d' := W_le_cost hd' _
  rw [γ.mixBind_cost K L κ d'] at h1
  have h2 : ∑ x, ∑ y, γ.w x y * (κ x y).cost d'
      ≤ ∑ x, ∑ y, γ.w x y * (W d' (K x) (L y) + ε) := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    exact mul_le_mul_of_nonneg_left (hκ x y).le (γ.nonneg x y)
  have h3 : ∑ x, ∑ y, γ.w x y * (W d' (K x) (L y) + ε)
      = (∑ x, ∑ y, γ.w x y * W d' (K x) (L y)) + ε := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [γ.total_mass, one_mul]
  linarith

lemma W_bind_diag [DecidableEq S] {d' : S' → T' → ℝ} (hd' : ∀ x y, 0 ≤ d' x y)
    (α : FinDist S) (K : S → FinDist S') (L : S → FinDist T') :
    W d' (α.bind K) (α.bind L) ≤ ∑ x, α.w x * W d' (K x) (L x) := by
  refine (W_bind_le hd' (Coupling.diag α) K L).trans_eq ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  have hterm : ∀ y, (Coupling.diag α).w x y * W d' (K x) (L y)
      = if y = x then α.w x * W d' (K x) (L y) else 0 := by
    intro y
    show (if y = x then α.w x else 0) * W d' (K x) (L y) = _
    rcases eq_or_ne y x with h | h
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte, zero_mul]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ x fun y => α.w x * W d' (K x) (L y)]
  simp only [mem_univ, ↓reduceIte]

end FinDist

end PottsCI

end

section
set_option autoImplicit true

namespace PottsCI

open Finset

attribute [local instance] Classical.propDecidable

variable {V : Type*} {C : Type*}
variable [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

structure PinningData (V C : Type*) where

  graph : SimpleGraph V

  boundaryCount : V → C → ℕ

namespace PinningData

variable (I : PinningData V C)

noncomputable def constraintDegree (u : V) : ℕ :=
  I.graph.degree u + ∑ c, I.boundaryCount u c

def DegreeBound (Δ : ℕ) : Prop := ∀ u, I.constraintDegree u ≤ Δ

def edgeFactor (x : ℝ) (σ : V → C) (e : Sym2 V) : ℝ :=
  Sym2.lift
    ⟨fun u v => if σ u = σ v then x else 1, fun u v => by simp only [eq_comm]⟩ e

omit [Fintype V] [DecidableEq V] [Fintype C] in
@[simp]
lemma edgeFactor_mk (x : ℝ) (σ : V → C) (u v : V) :
    edgeFactor x σ s(u, v) = if σ u = σ v then x else 1 := rfl

noncomputable def weight (x : ℝ) (σ : V → C) : ℝ :=
  (∏ u, x ^ I.boundaryCount u (σ u)) *
    ∏ e ∈ I.graph.edgeFinset, edgeFactor x σ e

noncomputable def partition (x : ℝ) : ℝ :=
  ∑ σ : V → C, I.weight x σ

omit [DecidableEq V] [Fintype C] in
lemma weight_nonneg {x : ℝ} (hx : 0 ≤ x) (σ : V → C) : 0 ≤ I.weight x σ := by
  unfold weight
  refine mul_nonneg (Finset.prod_nonneg fun u _ => pow_nonneg hx _)
    (Finset.prod_nonneg fun e _ => ?_)
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeFactor_mk]
    split
    · exact hx
    · exact zero_le_one

omit [DecidableEq V] [Fintype C] in
lemma weight_pos {x : ℝ} (hx : 0 < x) (σ : V → C) : 0 < I.weight x σ := by
  unfold weight
  refine mul_pos (Finset.prod_pos fun u _ => pow_pos hx _)
    (Finset.prod_pos fun e _ => ?_)
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeFactor_mk]
    split
    · exact hx
    · exact one_pos

lemma partition_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ I.partition x :=
  Finset.sum_nonneg fun σ _ => I.weight_nonneg hx σ

lemma partition_pos_of_parameter_pos [Nonempty C] {x : ℝ} (hx : 0 < x) :
    0 < I.partition x :=
  Finset.sum_pos (fun σ _ => I.weight_pos hx σ) Finset.univ_nonempty

noncomputable def gibbs (x : ℝ) (hx : 0 ≤ x) (hZ : 0 < I.partition x) :
    FinDist (V → C) where
  w := fun σ => I.weight x σ / I.partition x
  nonneg := fun σ => div_nonneg (I.weight_nonneg hx σ) hZ.le
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self hZ.ne'

def HardAdmissible (σ : V → C) : Prop :=
  (∀ u v, I.graph.Adj u v → σ u ≠ σ v) ∧
    ∀ u, I.boundaryCount u (σ u) = 0

omit [DecidableEq V] [Fintype C] in

lemma weight_zero_eq (σ : V → C) :
    I.weight 0 σ = if I.HardAdmissible σ then 1 else 0 := by
  unfold weight
  by_cases h : I.HardAdmissible σ
  · rw [if_pos h]
    obtain ⟨hproper, hboundary⟩ := h
    have hboundaryProduct : ∏ u, (0 : ℝ) ^ I.boundaryCount u (σ u) = 1 :=
      Finset.prod_eq_one fun u _ => by rw [hboundary u, pow_zero]
    have hedgeProduct : ∏ e ∈ I.graph.edgeFinset, edgeFactor 0 σ e = 1 := by
      refine Finset.prod_eq_one fun e he => ?_
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset] at he
        have hadj : I.graph.Adj u v := (SimpleGraph.mem_edgeSet _).mp he
        rw [edgeFactor_mk, if_neg (hproper u v hadj)]
    rw [hboundaryProduct, hedgeProduct, one_mul]
  · rw [if_neg h]
    by_cases hproper : ∀ u v, I.graph.Adj u v → σ u ≠ σ v
    · have hboundary : ¬ ∀ u, I.boundaryCount u (σ u) = 0 :=
        fun hb => h ⟨hproper, hb⟩
      push Not at hboundary
      obtain ⟨u₀, hu₀⟩ := hboundary
      have hboundaryProduct : ∏ u, (0 : ℝ) ^ I.boundaryCount u (σ u) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ u₀) (by rw [zero_pow hu₀])
      rw [hboundaryProduct, zero_mul]
    · push Not at hproper
      obtain ⟨u, v, hadj, heq⟩ := hproper
      have hmem : s(u, v) ∈ I.graph.edgeFinset := by
        rw [SimpleGraph.mem_edgeFinset]
        exact (SimpleGraph.mem_edgeSet _).mpr hadj
      have hedgeProduct : ∏ e ∈ I.graph.edgeFinset, edgeFactor 0 σ e = 0 :=
        Finset.prod_eq_zero hmem (by rw [edgeFactor_mk, if_pos heq])
      rw [hedgeProduct, mul_zero]

omit [Fintype C] in

lemma exists_proper_listColoring [Nonempty C] (G : SimpleGraph V) (L : V → Finset C)
    (hL : ∀ u, G.degree u + 1 ≤ (L u).card) :
    ∃ σ : V → C, (∀ u v, G.Adj u v → σ u ≠ σ v) ∧ ∀ u, σ u ∈ L u := by
  have colourSubset : ∀ s : Finset V, ∃ σ : V → C,
      (∀ u ∈ s, ∀ v ∈ s, G.Adj u v → σ u ≠ σ v) ∧
        ∀ u ∈ s, σ u ∈ L u := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => Classical.arbitrary C, by simp, by simp⟩
    | @insert u₀ s hu₀ ih =>
      obtain ⟨σ, hproper, hlist⟩ := ih
      have husedCard : ((s.filter fun v => G.Adj u₀ v).image σ).card < (L u₀).card := by
        have himage : ((s.filter fun v => G.Adj u₀ v).image σ).card ≤
            (s.filter fun v => G.Adj u₀ v).card := Finset.card_image_le
        have hneighbours : (s.filter fun v => G.Adj u₀ v).card ≤ G.degree u₀ := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_le_card fun v hv => ?_
          rw [SimpleGraph.mem_neighborFinset]
          exact (Finset.mem_filter.mp hv).2
        have hlistSize := hL u₀
        omega
      have hfresh : (L u₀ \ ((s.filter fun v => G.Adj u₀ v).image σ)).Nonempty := by
        rw [← Finset.card_pos]
        have hdiff := Finset.le_card_sdiff ((s.filter fun v => G.Adj u₀ v).image σ) (L u₀)
        omega
      obtain ⟨c₀, hc₀⟩ := hfresh
      have hc₀List : c₀ ∈ L u₀ := (Finset.mem_sdiff.mp hc₀).1
      have hc₀Fresh : c₀ ∉ (s.filter fun v => G.Adj u₀ v).image σ :=
        (Finset.mem_sdiff.mp hc₀).2
      refine ⟨Function.update σ u₀ c₀, ?_, ?_⟩
      · intro u hu v hv hadj
        rcases Finset.mem_insert.mp hu with rfl | hu' <;>
          rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact absurd hadj G.irrefl
        · have hvne : v ≠ u := fun h => hu₀ (h ▸ hv')
          rw [Function.update_apply, Function.update_apply, if_pos rfl, if_neg hvne]
          intro hcc
          exact hc₀Fresh
            (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv', hadj⟩, hcc.symm⟩)
        · have hune : u ≠ v := fun h => hu₀ (h ▸ hu')
          rw [Function.update_apply, Function.update_apply, if_pos rfl, if_neg hune]
          intro hcc
          exact hc₀Fresh
            (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu', hadj.symm⟩, hcc⟩)
        · have hune : u ≠ u₀ := fun h => hu₀ (h ▸ hu')
          have hvne : v ≠ u₀ := fun h => hu₀ (h ▸ hv')
          rw [Function.update_apply, Function.update_apply, if_neg hune, if_neg hvne]
          exact hproper u hu' v hv' hadj
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · rw [Function.update_apply, if_pos rfl]
          exact hc₀List
        · have hune : u ≠ u₀ := fun h => hu₀ (h ▸ hu')
          rw [Function.update_apply, if_neg hune]
          exact hlist u hu'
  obtain ⟨σ, hproper, hlist⟩ := colourSubset Finset.univ
  exact ⟨σ,
    fun u v hadj => hproper u (Finset.mem_univ u) v (Finset.mem_univ v) hadj,
    fun u => hlist u (Finset.mem_univ u)⟩

noncomputable def hardList (u : V) : Finset C :=
  Finset.univ.filter fun c => I.boundaryCount u c = 0

omit [DecidableEq V] [DecidableEq C] in

lemma card_hardList {Δ : ℕ} (hdegree : I.DegreeBound Δ)
    (hcolours : Δ + 2 ≤ Fintype.card C) (u : V) :
    I.graph.degree u + 2 ≤ (I.hardList u).card := by
  have hsplit : (Finset.univ.filter fun c => I.boundaryCount u c = 0).card +
      (Finset.univ.filter fun c => ¬ I.boundaryCount u c = 0).card = Fintype.card C := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hforbidden : (Finset.univ.filter fun c => ¬ I.boundaryCount u c = 0).card ≤
      ∑ c, I.boundaryCount u c := by
    calc
      (Finset.univ.filter fun c => ¬ I.boundaryCount u c = 0).card =
          ∑ c ∈ Finset.univ.filter (fun c => ¬ I.boundaryCount u c = 0), 1 := by
            rw [Finset.card_eq_sum_ones]
      _ ≤ ∑ c ∈ Finset.univ.filter (fun c => ¬ I.boundaryCount u c = 0),
          I.boundaryCount u c := by
            refine Finset.sum_le_sum fun c hc => ?_
            have hcpos := (Finset.mem_filter.mp hc).2
            omega
      _ ≤ ∑ c, I.boundaryCount u c := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
            intro c _ _
            exact Nat.zero_le _
  have htotal := hdegree u
  unfold constraintDegree at htotal
  unfold hardList
  omega

lemma exists_hardAdmissible [Nonempty C] {Δ : ℕ} (hdegree : I.DegreeBound Δ)
    (hcolours : Δ + 2 ≤ Fintype.card C) :
    ∃ σ : V → C, I.HardAdmissible σ := by
  obtain ⟨σ, hproper, hlist⟩ := exists_proper_listColoring I.graph I.hardList (fun u => by
    have hsize := I.card_hardList hdegree hcolours u
    omega)
  refine ⟨σ, hproper, fun u => ?_⟩
  exact (Finset.mem_filter.mp (hlist u)).2

lemma partition_zero_pos [Nonempty C] {Δ : ℕ} (hdegree : I.DegreeBound Δ)
    (hcolours : Δ + 2 ≤ Fintype.card C) : 0 < I.partition 0 := by
  obtain ⟨σ₀, hσ₀⟩ := I.exists_hardAdmissible hdegree hcolours
  have hweight : I.weight 0 σ₀ = 1 := by
    rw [I.weight_zero_eq, if_pos hσ₀]
  have hle : I.weight 0 σ₀ ≤ I.partition 0 :=
    Finset.single_le_sum (f := fun σ => I.weight 0 σ)
      (fun σ _ => I.weight_nonneg le_rfl σ) (Finset.mem_univ σ₀)
  rw [hweight] at hle
  linarith

lemma partition_pos [Nonempty C] {Δ : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hdegree : I.DegreeBound Δ) (hcolours : Δ + 2 ≤ Fintype.card C) :
    0 < I.partition x := by
  rcases eq_or_lt_of_le hx with hzero | hpos
  · rw [← hzero]
    exact I.partition_zero_pos hdegree hcolours
  · exact I.partition_pos_of_parameter_pos hpos

end PinningData

end PottsCI

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
universe u v
variable {V W T : Type u} {C : Type v}

def restrictPinningData [Fintype V] (I : PinningData V C)
    (e : W ↪ V) (p : V → Option C) : PinningData W C where
  graph := I.graph.comap e
  boundaryCount w c := I.boundaryCount (e w) c +
    ∑ v : V, if I.graph.Adj (e w) v ∧ p v = some c then 1 else 0

@[simp] theorem restrictPinningData_graph [Fintype V]
    (I : PinningData V C) (e : W ↪ V) (p : V → Option C) :
    (restrictPinningData I e p).graph = I.graph.comap e := rfl

@[simp] theorem restrictPinningData_count [Fintype V]
    (I : PinningData V C) (e : W ↪ V) (p : V → Option C) (w : W) (c : C) :
    (restrictPinningData I e p).boundaryCount w c = I.boundaryCount (e w) c +
      ∑ v : V, if I.graph.Adj (e w) v ∧ p v = some c then 1 else 0 := rfl

def composePinning (e : W ↪ V) (p : V → Option C) (q : W → Option C) : V → Option C :=
  Function.extend e q p

@[simp] theorem composePinning_apply (e : W ↪ V) (p : V → Option C)
    (q : W → Option C) (w : W) : composePinning e p q (e w) = q w :=
  e.injective.extend_apply q p w

theorem composePinning_of_not_mem_range (e : W ↪ V) (p : V → Option C)
    (q : W → Option C) (v : V) (hv : v ∉ Set.range e) : composePinning e p q v = p v :=
  Function.extend_apply' q p v hv

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI
universe u v

structure PinningFamily (C : Type v) [Fintype C] where
  contains : {V : Type u} → [Fintype V] → PinningData V C → Prop
  restrict_mem : ∀ {V W : Type u} [Fintype V] [Fintype W]
    (I : PinningData V C) (e : W ↪ V) (p : V → Option C),
    (∀ w, p (e w) = none) → contains I → contains (restrictPinningData I e p)

end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace PottsCI

open Finset

variable {V : Type*} {C : Type*} [Fintype V] [DecidableEq C]

def hamCard (x y : V → C) : ℕ := (Finset.univ.filter fun u => x u ≠ y u).card

def ham (x y : V → C) : ℝ := hamCard x y

lemma ham_nonneg : ∀ x y : V → C, 0 ≤ ham x y := fun _ _ => Nat.cast_nonneg _

lemma hamCard_self (x : V → C) : hamCard x x = 0 := by simp only [hamCard, ne_eq, not_true_eq_false,
    filter_false, card_empty]

lemma ham_self (x : V → C) : ham x x = 0 := by simp only [ham, hamCard_self, CharP.cast_eq_zero]

lemma hamCard_eq_zero {x y : V → C} (h : hamCard x y = 0) : x = y := by
  funext u
  by_contra hne
  have hu : u ∈ Finset.univ.filter fun v => x v ≠ y v := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hne
  rw [hamCard, Finset.card_eq_zero] at h
  rw [h] at hu
  exact absurd hu (Finset.notMem_empty u)

lemma hamCard_triangle [DecidableEq V] (x y z : V → C) :
    hamCard x z ≤ hamCard x y + hamCard y z := by
  unfold hamCard
  have hsub : (Finset.univ.filter fun u => x u ≠ z u)
      ⊆ (Finset.univ.filter fun u => x u ≠ y u) ∪ (Finset.univ.filter fun u => y u ≠ z u) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hcon
    push Not at hcon
    exact hu (hcon.1.trans hcon.2)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

lemma ham_triangle [DecidableEq V] (x y z : V → C) : ham x z ≤ ham x y + ham y z := by
  unfold ham
  exact_mod_cast hamCard_triangle x y z

lemma hamCard_le_card (x y : V → C) : hamCard x y ≤ Fintype.card V := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_univ]

lemma ham_le_card (x y : V → C) : ham x y ≤ Fintype.card V := by
  unfold ham
  exact_mod_cast hamCard_le_card x y

lemma exists_intermediate [DecidableEq V] {x y : V → C} {k : ℕ} (h : hamCard x y = k + 1) :
    ∃ z : V → C, hamCard x z = 1 ∧ hamCard z y = k := by
  have hne : (Finset.univ.filter fun u => x u ≠ y u).Nonempty := by
    rw [← Finset.card_pos, ← hamCard, h]
    exact Nat.succ_pos k
  obtain ⟨u, hu⟩ := hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  refine ⟨Function.update x u (y u), ?_, ?_⟩
  · have hset : (Finset.univ.filter fun v => x v ≠ Function.update x u (y u) v) = {u} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Function.update_apply]
      rcases eq_or_ne v u with rfl | hv
      · simpa only [↓reduceIte, ne_eq, iff_true] using hu
      · simp only [hv, ↓reduceIte, ne_eq, not_true_eq_false]
    rw [hamCard, hset, Finset.card_singleton]
  · have hset : (Finset.univ.filter fun v => Function.update x u (y u) v ≠ y v)
        = (Finset.univ.filter fun v => x v ≠ y v).erase u := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        Function.update_apply]
      rcases eq_or_ne v u with rfl | hv
      · simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and]
      · simp only [hv, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    rw [hamCard, hset, Finset.card_erase_of_mem (by simpa only [ne_eq, mem_filter, mem_univ,
        true_and] using hu), ← hamCard, h]
    omega

lemma W_le_half_l1 {S : Type*} [Fintype S] [DecidableEq S] {d : S → S → ℝ} {B : ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (hd0 : ∀ x, d x x = 0) (hB : ∀ x y, d x y ≤ B)
    (μ ν : FinDist S) :
    FinDist.W d μ ν ≤ B * (∑ x, |μ.w x - ν.w x|) / 2 := by
  classical
  set m : S → ℝ := fun x => min (μ.w x) (ν.w x) with hm
  set t : ℝ := ∑ x, (μ.w x - m x) with htdef
  have hm0 : ∀ x, 0 ≤ m x := fun x => le_min (μ.nonneg x) (ν.nonneg x)
  have hmμ : ∀ x, m x ≤ μ.w x := fun x => min_le_left _ _
  have hmν : ∀ x, m x ≤ ν.w x := fun x => min_le_right _ _
  have hμm0 : ∀ x, 0 ≤ μ.w x - m x := fun x => sub_nonneg.mpr (hmμ x)
  have hνm0 : ∀ x, 0 ≤ ν.w x - m x := fun x => sub_nonneg.mpr (hmν x)
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun x _ => hμm0 x

  have htν : t = ∑ x, (ν.w x - m x) := by
    rw [htdef, Finset.sum_sub_distrib, Finset.sum_sub_distrib, μ.sum_one, ν.sum_one]

  have habs : ∀ x, |μ.w x - ν.w x| = (μ.w x - m x) + (ν.w x - m x) := by
    intro x
    rcases le_total (μ.w x) (ν.w x) with h | h
    · rw [abs_of_nonpos (by linarith)]
      simp only [hm]
      rw [min_eq_left h]
      ring
    · rw [abs_of_nonneg (by linarith)]
      simp only [hm]
      rw [min_eq_right h]
      ring
  have hl1 : ∑ x, |μ.w x - ν.w x| = 2 * t := by
    calc ∑ x, |μ.w x - ν.w x| = ∑ x, ((μ.w x - m x) + (ν.w x - m x)) :=
          Finset.sum_congr rfl fun x _ => habs x
      _ = t + t := by rw [Finset.sum_add_distrib, ← htdef, ← htν]
      _ = 2 * t := by ring
  rcases eq_or_lt_of_le ht0 with ht | ht
  ·
    have hμν : μ = ν := by
      have hzero : ∀ x ∈ Finset.univ, μ.w x - m x = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hμm0 x).mp (htdef.symm.trans ht.symm)
      have hzero' : ∀ x ∈ Finset.univ, ν.w x - m x = 0 := by
        have hn : (0:ℝ) = ∑ x, (ν.w x - m x) := ht.trans htν
        exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hνm0 x).mp hn.symm
      ext x
      have h1 := hzero x (Finset.mem_univ x)
      have h2 := hzero' x (Finset.mem_univ x)
      linarith
    subst hμν
    rw [FinDist.W_self hd hd0]
    have hz : ∑ x, |μ.w x - μ.w x| = 0 := by simp only [sub_self, abs_zero, sum_const_zero]
    rw [hz]
    simp only [mul_zero, zero_div, Std.le_refl]
  ·
    have htne : t ≠ 0 := ne_of_gt ht
    have hγ0 : ∀ x y : S, 0 ≤ (if y = x then m x else 0) + (μ.w x - m x) * (ν.w y - m y) / t := by
      intro x y
      refine add_nonneg ?_ (div_nonneg (mul_nonneg (hμm0 x) (hνm0 y)) ht0)
      split
      · exact hm0 x
      · exact le_rfl
    have hrow : ∀ x : S,
        ∑ y, ((if y = x then m x else 0) + (μ.w x - m x) * (ν.w y - m y) / t) = μ.w x := by
      intro x
      rw [Finset.sum_add_distrib]
      have h1 : ∑ y : S, (if y = x then m x else 0) = m x := by simp only [sum_ite_eq', mem_univ,
          ↓reduceIte]
      have h2 : ∑ y : S, (μ.w x - m x) * (ν.w y - m y) / t = μ.w x - m x := by
        rw [← Finset.sum_div, ← Finset.mul_sum, ← htν, mul_div_assoc, div_self htne, mul_one]
      rw [h1, h2]
      ring
    have hcol : ∀ y : S,
        ∑ x, ((if y = x then m x else 0) + (μ.w x - m x) * (ν.w y - m y) / t) = ν.w y := by
      intro y
      rw [Finset.sum_add_distrib]
      have h1 : ∑ x : S, (if y = x then m x else 0) = m y := by simp only [sum_ite_eq, mem_univ,
          ↓reduceIte]
      have h2 : ∑ x : S, (μ.w x - m x) * (ν.w y - m y) / t = ν.w y - m y := by
        rw [← Finset.sum_div, ← Finset.sum_mul, ← htdef, mul_comm, mul_div_assoc,
          div_self htne, mul_one]
      rw [h1, h2]
      ring
    set γ : FinDist.Coupling μ ν :=
      ⟨fun x y => (if y = x then m x else 0) + (μ.w x - m x) * (ν.w y - m y) / t,
        hγ0, hrow, hcol⟩ with hγdef
    have hcost : γ.cost d ≤ B * t := by
      have hterm : ∀ x y : S, γ.w x y * d x y
          = (if y = x then m x else 0) * d x y
            + (μ.w x - m x) * (ν.w y - m y) / t * d x y := by
        intro x y
        show ((if y = x then m x else 0) + (μ.w x - m x) * (ν.w y - m y) / t) * d x y = _
        ring
      have hpart1 : ∑ x, ∑ y, (if y = x then m x else 0) * d x y = 0 := by
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        rcases eq_or_ne y x with rfl | h
        · rw [if_pos rfl, hd0, mul_zero]
        · rw [if_neg h, zero_mul]
      have hpart2 : ∑ x, ∑ y, (μ.w x - m x) * (ν.w y - m y) / t * d x y ≤ B * t := by
        have hb : ∀ x y : S, (μ.w x - m x) * (ν.w y - m y) / t * d x y
            ≤ (μ.w x - m x) * (ν.w y - m y) / t * B := fun x y =>
          mul_le_mul_of_nonneg_left (hB x y)
            (div_nonneg (mul_nonneg (hμm0 x) (hνm0 y)) ht0)
        calc ∑ x, ∑ y, (μ.w x - m x) * (ν.w y - m y) / t * d x y
            ≤ ∑ x, ∑ y, (μ.w x - m x) * (ν.w y - m y) / t * B :=
              Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hb x y
          _ = (∑ x, (μ.w x - m x)) * (∑ y, (ν.w y - m y)) * t⁻¹ * B := by
              simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
              conv_rhs => rw [Finset.sum_mul]
          _ = t * t * t⁻¹ * B := by rw [← htdef, ← htν]
          _ = B * t := by field_simp
      calc γ.cost d = ∑ x, ∑ y, γ.w x y * d x y := rfl
        _ = ∑ x, ∑ y, ((if y = x then m x else 0) * d x y
              + (μ.w x - m x) * (ν.w y - m y) / t * d x y) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hterm x y
        _ = (∑ x, ∑ y, (if y = x then m x else 0) * d x y)
              + ∑ x, ∑ y, (μ.w x - m x) * (ν.w y - m y) / t * d x y := by
            simp_rw [Finset.sum_add_distrib]
        _ ≤ 0 + B * t := add_le_add hpart1.le hpart2
        _ = B * t := by ring
    calc FinDist.W d μ ν ≤ γ.cost d := FinDist.W_le_cost hd γ
      _ ≤ B * t := hcost
      _ = B * (∑ x, |μ.w x - ν.w x|) / 2 := by rw [hl1]; ring

end PottsCI

end

section
set_option autoImplicit true

namespace ZeroFreeness

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι]

def complexAverage (p : ι → ℝ) (f : ι → ℂ) : ℂ :=
  ∑ i, (p i : ℂ) * f i

theorem norm_complexAverage_le (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (f : ι → ℂ) (B : ℝ)
    (hf : ∀ i, ‖f i‖ ≤ B) : ‖complexAverage p f‖ ≤ B := by
  calc
    ‖complexAverage p f‖ ≤ ∑ i, ‖(p i : ℂ) * f i‖ := by
      exact norm_sum_le _ _
    _ = ∑ i, p i * ‖f i‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp i)]
    _ ≤ ∑ i, p i * B := by
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (hp i)
    _ = B := by rw [← Finset.sum_mul, hsum, one_mul]

theorem complexAverage_sub_const (p : ι → ℝ) (hsum : ∑ i, p i = 1)
    (f : ι → ℂ) (a : ℂ) :
    complexAverage p (fun i => f i - a) = complexAverage p f - a := by
  have hsumC : ∑ i, (p i : ℂ) = 1 := by exact_mod_cast hsum
  simp only [complexAverage, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, hsumC, one_mul]

theorem norm_complexAverage_sub_le (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (f : ι → ℂ) (a : ℂ) (B : ℝ)
    (hf : ∀ i, ‖f i - a‖ ≤ B) : ‖complexAverage p f - a‖ ≤ B := by
  rw [← complexAverage_sub_const p hsum f a]
  exact norm_complexAverage_le p hp hsum _ B hf

theorem complexAverage_ne_zero_of_norm_sub_le (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (f : ι → ℂ) (a : ℂ) (B : ℝ) (hB : B < ‖a‖)
    (hf : ∀ i, ‖f i - a‖ ≤ B) : complexAverage p f ≠ 0 := by
  intro hz
  have hb := norm_complexAverage_sub_le p hp hsum f a B hf
  rw [hz, zero_sub, norm_neg] at hb
  exact (not_le_of_gt hB) hb

theorem exp_quarter_le_four_thirds : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
  have h := Real.add_one_le_exp (-(1 / 4 : ℝ))
  rw [Real.exp_neg] at h
  have hp := Real.exp_pos (1 / 4 : ℝ)
  have hm := mul_le_mul_of_nonneg_right h hp.le
  rw [inv_mul_cancel₀ (ne_of_gt hp)] at hm
  linarith

theorem norm_exp_sub_exp_le_four_thirds (u v : ℂ)
    (hu : ‖u‖ ≤ 1 / 4) (hv : ‖v‖ ≤ 1 / 4) :
    ‖Complex.exp u - Complex.exp v‖ ≤ (4 / 3 : ℝ) * ‖u - v‖ := by
  have bound : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 4 : ℝ),
      ‖Complex.exp z‖ ≤ (4 / 3 : ℝ) := by
    intro z hz
    have hz' : ‖z‖ ≤ 1 / 4 := by simpa only [one_div, Metric.mem_closedBall, dist_eq_norm,
        sub_zero] using hz
    rw [Complex.norm_exp]
    exact (Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans hz')).trans
      exp_quarter_le_four_thirds
  exact (convex_closedBall (0 : ℂ) (1 / 4 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt) bound
    (by simpa only [one_div, Metric.mem_closedBall, dist_eq_norm, sub_zero] using hv)
    (by simpa only [one_div, Metric.mem_closedBall, dist_eq_norm, sub_zero] using hu)

theorem norm_exp_sub_one_le_third (u : ℂ) (hu : ‖u‖ ≤ 1 / 4) :
    ‖Complex.exp u - 1‖ ≤ (1 / 3 : ℝ) := by
  have h := norm_exp_sub_exp_le_four_thirds u 0 hu (by norm_num)
  simp only [Complex.exp_zero, sub_zero] at h
  linarith

theorem norm_complexAverage_exp_sub_one_le (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (u : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1 / 4) :
    ‖complexAverage p (fun i => Complex.exp (u i)) - 1‖ ≤ (1 / 3 : ℝ) := by
  exact norm_complexAverage_sub_le p hp hsum _ 1 _
    (fun i => norm_exp_sub_one_le_third (u i) (hu i))

theorem complexAverage_exp_ne_zero (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (u : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1 / 4) :
    complexAverage p (fun i => Complex.exp (u i)) ≠ 0 := by
  exact complexAverage_ne_zero_of_norm_sub_le p hp hsum _ 1 (1 / 3) (by norm_num)
    (fun i => norm_exp_sub_one_le_third (u i) (hu i))

theorem mem_slitPlane_of_norm_sub_one_le_third (z : ℂ)
    (hz : ‖z - 1‖ ≤ (1 / 3 : ℝ)) : z ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  have h := Complex.re_le_norm (1 - z)
  rw [norm_sub_rev] at h
  simp only [Complex.sub_re, Complex.one_re] at h
  linarith

theorem norm_log_sub_log_le_three_halves (u v : ℂ)
    (hu : ‖u - 1‖ ≤ (1 / 3 : ℝ)) (hv : ‖v - 1‖ ≤ (1 / 3 : ℝ)) :
    ‖Complex.log u - Complex.log v‖ ≤ (3 / 2 : ℝ) * ‖u - v‖ := by
  have hnorm : ∀ z ∈ Metric.closedBall (1 : ℂ) (1 / 3 : ℝ),
      ‖z - 1‖ ≤ (1 / 3 : ℝ) := by
    intro z hz
    simpa only [one_div, Metric.mem_closedBall, dist_eq_norm] using hz
  have bound : ∀ z ∈ Metric.closedBall (1 : ℂ) (1 / 3 : ℝ),
      ‖z⁻¹‖ ≤ (3 / 2 : ℝ) := by
    intro z hz
    have hn := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one, norm_sub_rev] at hn
    have hz' := hnorm z hz
    have hlow : (2 / 3 : ℝ) ≤ ‖z‖ := by linarith
    rw [norm_inv]
    have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 2 / 3) hlow
    norm_num at hi ⊢
    exact hi
  exact (convex_closedBall (1 : ℂ) (1 / 3 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (Complex.hasDerivAt_log
      (mem_slitPlane_of_norm_sub_one_le_third z (hnorm z hz))).hasDerivWithinAt) bound
    (by simpa only [one_div, Metric.mem_closedBall, dist_eq_norm] using hv)
    (by simpa only [one_div, Metric.mem_closedBall, dist_eq_norm] using hu)

theorem norm_complexAverage_sub_le_sum (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (f g : ι → ℂ) :
    ‖complexAverage p f - complexAverage p g‖ ≤ ∑ i, p i * ‖f i - g i‖ := by
  calc
    ‖complexAverage p f - complexAverage p g‖ =
        ‖∑ i, (p i : ℂ) * (f i - g i)‖ := by
      simp only [complexAverage, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ i, ‖(p i : ℂ) * (f i - g i)‖ := norm_sum_le _ _
    _ = ∑ i, p i * ‖f i - g i‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp i)]

theorem norm_log_complexAverage_exp_sub_le (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (u v : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1 / 4) (hv : ∀ i, ‖v i‖ ≤ 1 / 4) :
    ‖Complex.log (complexAverage p (fun i => Complex.exp (u i))) -
      Complex.log (complexAverage p (fun i => Complex.exp (v i)))‖ ≤
      2 * ∑ i, p i * ‖u i - v i‖ := by
  have hav := norm_complexAverage_sub_le_sum p hp
    (fun i => Complex.exp (u i)) (fun i => Complex.exp (v i))
  have hsumExp : (∑ i, p i * ‖Complex.exp (u i) - Complex.exp (v i)‖) ≤
      (4 / 3 : ℝ) * ∑ i, p i * ‖u i - v i‖ := by
    calc
      _ ≤ ∑ i, p i * ((4 / 3 : ℝ) * ‖u i - v i‖) := by
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (norm_exp_sub_exp_le_four_thirds (u i) (v i) (hu i) (hv i)) (hp i)
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
  have hlog := norm_log_sub_log_le_three_halves
    (complexAverage p (fun i => Complex.exp (u i)))
    (complexAverage p (fun i => Complex.exp (v i)))
    (norm_complexAverage_exp_sub_one_le p hp hsum u hu)
    (norm_complexAverage_exp_sub_one_le p hp hsum v hv)
  linarith

theorem complexAverage_exp_add_const (p : ι → ℝ) (u : ι → ℂ) (a : ℂ) :
    complexAverage p (fun i => Complex.exp (u i + a)) =
      Complex.exp a * complexAverage p (fun i => Complex.exp (u i)) := by
  simp only [complexAverage, Complex.exp_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem complex_average_comparison (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (h₀ h₁ η₀ η₁ : ι → ℂ) (d : ι → ℝ) (A δ : ℝ)
    (hδ : δ ≤ 1 / 8)
    (hh₀ : ∀ i, ‖h₀ i‖ ≤ 1 / 8) (hh₁ : ∀ i, ‖h₁ i‖ ≤ 1 / 8)
    (hη₀ : ∀ i, ‖η₀ i‖ ≤ δ) (hη₁ : ∀ i, ‖η₁ i‖ ≤ δ)
    (hlip : ∀ i, ‖h₀ i - h₁ i‖ ≤ A * d i) :
    ‖Complex.log (complexAverage p (fun i => Complex.exp (h₀ i + η₀ i))) -
      Complex.log (complexAverage p (fun i => Complex.exp (h₁ i + η₁ i)))‖ ≤
      2 * A * (∑ i, p i * d i) + 4 * δ := by
  have hu : ∀ i, ‖h₀ i + η₀ i‖ ≤ 1 / 4 := by
    intro i
    have h := norm_add_le (h₀ i) (η₀ i)
    have hh := hh₀ i
    have he := hη₀ i
    linarith
  have hv : ∀ i, ‖h₁ i + η₁ i‖ ≤ 1 / 4 := by
    intro i
    have h := norm_add_le (h₁ i) (η₁ i)
    have hh := hh₁ i
    have he := hη₁ i
    linarith
  have hdiff : ∀ i, ‖h₀ i + η₀ i - (h₁ i + η₁ i)‖ ≤ A * d i + 2 * δ := by
    intro i
    have heq : h₀ i + η₀ i - (h₁ i + η₁ i) =
        (h₀ i - h₁ i) + (η₀ i - η₁ i) := by ring
    rw [heq]
    have h := norm_add_le (h₀ i - h₁ i) (η₀ i - η₁ i)
    have he := norm_sub_le (η₀ i) (η₁ i)
    have hl := hlip i
    have h0 := hη₀ i
    have h1 := hη₁ i
    linarith
  have hsumDiff : (∑ i, p i * ‖h₀ i + η₀ i - (h₁ i + η₁ i)‖) ≤
      A * (∑ i, p i * d i) + 2 * δ := by
    calc
      _ ≤ ∑ i, p i * (A * d i + 2 * δ) := by
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hdiff i) (hp i)
      _ = A * (∑ i, p i * d i) + 2 * δ := by
        simp only [mul_add, Finset.sum_add_distrib]
        rw [← Finset.sum_mul, hsum, one_mul, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        ring
  have h := norm_log_complexAverage_exp_sub_le p hp hsum
    (fun i => h₀ i + η₀ i) (fun i => h₁ i + η₁ i) hu hv
  linarith

theorem differentiableOn_log_complexAverage_exp (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (u : ι → ℂ → ℂ) (s : Set ℂ)
    (hu : ∀ i, DifferentiableOn ℂ (u i) s)
    (hbound : ∀ z ∈ s, ∀ i, ‖u i z‖ ≤ 1 / 4) :
    DifferentiableOn ℂ
      (fun z => Complex.log (complexAverage p (fun i => Complex.exp (u i z)))) s := by
  apply DifferentiableOn.clog
  · unfold complexAverage
    exact DifferentiableOn.fun_sum fun i _ => (hu i).cexp.const_mul (p i : ℂ)
  · intro z hz
    exact mem_slitPlane_of_norm_sub_one_le_third _
      (norm_complexAverage_exp_sub_one_le p hp hsum _ (hbound z hz))

theorem log_complexAverage_exp_zero (p : ι → ℝ) (hsum : ∑ i, p i = 1) :
    Complex.log (complexAverage p (fun _ => Complex.exp (0 : ℂ))) = 0 := by
  have hsumC : ∑ i, (p i : ℂ) = 1 := by exact_mod_cast hsum
  simp only [complexAverage, Complex.exp_zero, mul_one, hsumC, Complex.log_one]

end

end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness

open scoped BigOperators
open PottsCI PottsCI.FinDist

noncomputable section

variable {S T : Type*} [Fintype S] [Fintype T]
variable {μ : FinDist S} {ν : FinDist T}

def expectReal (μ : FinDist S) (f : S → ℝ) : ℝ := ∑ x, μ.w x * f x

def expectComplex (μ : FinDist S) (f : S → ℂ) : ℂ := ∑ x, (μ.w x : ℂ) * f x

@[simp] theorem expectReal_const (μ : FinDist S) (c : ℝ) :
    expectReal μ (fun _ => c) = c := by
  simp only [expectReal, ← Finset.sum_mul, μ.sum_one, one_mul]

@[simp] theorem expectComplex_const (μ : FinDist S) (c : ℂ) :
    expectComplex μ (fun _ => c) = c := by
  simp only [expectComplex, ← Finset.sum_mul, ← Complex.ofReal_sum, μ.sum_one,
    Complex.ofReal_one, one_mul]

theorem coupling_complex_left (π : Coupling μ ν) (f : S → ℂ) :
    (∑ x, ∑ y, (π.w x y : ℂ) * f x) = expectComplex μ f := by
  simp only [expectComplex, ← Finset.sum_mul, ← Complex.ofReal_sum, π.sum_row]

theorem coupling_complex_right (π : Coupling μ ν) (g : T → ℂ) :
    (∑ x, ∑ y, (π.w x y : ℂ) * g y) = expectComplex ν g := by
  rw [Finset.sum_comm]
  simp only [expectComplex, ← Finset.sum_mul, ← Complex.ofReal_sum, π.sum_col]

def couplingLaw (π : Coupling μ ν) : FinDist (S × T) where
  w p := π.w p.1 p.2
  nonneg p := π.nonneg p.1 p.2
  sum_one := by
    rw [Fintype.sum_prod_type]
    exact π.total_mass

theorem expectComplex_couplingLaw_left (π : Coupling μ ν) (f : S → ℂ) :
    expectComplex (couplingLaw π) (fun p => f p.1) = expectComplex μ f := by
  simp only [expectComplex, couplingLaw, Fintype.sum_prod_type]
  exact coupling_complex_left π f

theorem expectComplex_couplingLaw_right (π : Coupling μ ν) (g : T → ℂ) :
    expectComplex (couplingLaw π) (fun p => g p.2) = expectComplex ν g := by
  simp only [expectComplex, couplingLaw, Fintype.sum_prod_type]
  exact coupling_complex_right π g

theorem expectReal_couplingLaw_cost (π : Coupling μ ν) (d : S → T → ℝ) :
    expectReal (couplingLaw π) (fun p => d p.1 p.2) = π.cost d := by
  simp only [expectReal, couplingLaw, Fintype.sum_prod_type, Coupling.cost]

theorem cost_le_cost (π : Coupling μ ν) {d e : S → T → ℝ}
    (h : ∀ x y, d x y ≤ e x y) : π.cost d ≤ π.cost e :=
  Finset.sum_le_sum fun x _ =>
    Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h x y) (π.nonneg x y)

theorem sum_cost_eq_cost_sum {ι : Type*} [Fintype ι]
    (π : Coupling μ ν) (d : ι → S → T → ℝ) :
    (∑ i, π.cost (d i)) = π.cost (fun x y => ∑ i, d i x y) := by
  unfold Coupling.cost
  simp only [Finset.mul_sum]
  calc
    (∑ i, ∑ x, ∑ y, π.w x y * d i x y) =
        ∑ x, ∑ i, ∑ y, π.w x y * d i x y := Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ i, π.w x y * d i x y := by
      exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

theorem sum_cost_le_cost {ι : Type*} [Fintype ι]
    (π : Coupling μ ν) (d : ι → S → T → ℝ) (D : S → T → ℝ)
    (h : ∀ x y, ∑ i, d i x y ≤ D x y) :
    (∑ i, π.cost (d i)) ≤ π.cost D := by
  rw [sum_cost_eq_cost_sum]
  exact cost_le_cost π h

theorem sum_W_le_W {ι : Type*} [Fintype ι]
    (d : ι → S → T → ℝ) (D : S → T → ℝ)
    (hd : ∀ i x y, 0 ≤ d i x y)
    (h : ∀ x y, ∑ i, d i x y ≤ D x y) :
    (∑ i, W (d i) μ ν) ≤ W D μ ν := by
  apply le_W
  intro π
  calc
    (∑ i, W (d i) μ ν) ≤ ∑ i, π.cost (d i) :=
      Finset.sum_le_sum fun i _ => W_le_cost (hd i) π
    _ ≤ π.cost D := sum_cost_le_cost π d D h

theorem exists_low_W_shell {ι : Type*} [Fintype ι] [Nonempty ι]
    (d : ι → S → T → ℝ) (D : S → T → ℝ)
    (hd : ∀ i x y, 0 ≤ d i x y)
    (h : ∀ x y, ∑ i, d i x y ≤ D x y) {B : ℝ}
    (hbudget : W D μ ν ≤ B) :
    ∃ i, W (d i) μ ν ≤ B / Fintype.card ι := by
  classical
  have htotal : (∑ i, W (d i) μ ν) ≤ B := (sum_W_le_W d D hd h).trans hbudget
  by_contra hnone
  push Not at hnone
  have hsum : ∑ i : ι, B / (Fintype.card ι : ℝ) < ∑ i, W (d i) μ ν := by
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hnone i)
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hconst : (∑ _ : ι, B / (Fintype.card ι : ℝ)) = B := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  linarith

theorem complex_average_comparison_coupling (π : Coupling μ ν)
    (h₀ η₀ : S → ℂ) (h₁ η₁ : T → ℂ) (d : S → T → ℝ) (A δ : ℝ)
    (hδ : δ ≤ 1 / 8)
    (hh₀ : ∀ x, ‖h₀ x‖ ≤ 1 / 8) (hh₁ : ∀ y, ‖h₁ y‖ ≤ 1 / 8)
    (hη₀ : ∀ x, ‖η₀ x‖ ≤ δ) (hη₁ : ∀ y, ‖η₁ y‖ ≤ δ)
    (hlip : ∀ x y, ‖h₀ x - h₁ y‖ ≤ A * d x y) :
    ‖Complex.log (expectComplex μ (fun x => Complex.exp (h₀ x + η₀ x))) -
      Complex.log (expectComplex ν (fun y => Complex.exp (h₁ y + η₁ y)))‖ ≤
      2 * A * π.cost d + 4 * δ := by
  have hcomp := complex_average_comparison (couplingLaw π).w
    (couplingLaw π).nonneg (couplingLaw π).sum_one
    (fun p => h₀ p.1) (fun p => h₁ p.2)
    (fun p => η₀ p.1) (fun p => η₁ p.2)
    (fun p => d p.1 p.2) A δ hδ
    (fun p => hh₀ p.1) (fun p => hh₁ p.2)
    (fun p => hη₀ p.1) (fun p => hη₁ p.2)
    (fun p => hlip p.1 p.2)
  change ‖Complex.log (expectComplex (couplingLaw π) (fun p => Complex.exp (h₀ p.1 + η₀ p.1))) -
      Complex.log (expectComplex (couplingLaw π) (fun p => Complex.exp (h₁ p.2 + η₁ p.2)))‖ ≤
      2 * A * expectReal (couplingLaw π) (fun p => d p.1 p.2) + 4 * δ at hcomp
  rw [expectComplex_couplingLaw_left π (fun x => Complex.exp (h₀ x + η₀ x)),
    expectComplex_couplingLaw_right π (fun y => Complex.exp (h₁ y + η₁ y)),
    expectReal_couplingLaw_cost π d] at hcomp
  exact hcomp

theorem complex_average_comparison_W
    (h₀ η₀ : S → ℂ) (h₁ η₁ : T → ℂ) (d : S → T → ℝ) {A : ℝ} (hA : 0 ≤ A) (δ : ℝ)
    (hδ : δ ≤ 1 / 8)
    (hh₀ : ∀ x, ‖h₀ x‖ ≤ 1 / 8) (hh₁ : ∀ y, ‖h₁ y‖ ≤ 1 / 8)
    (hη₀ : ∀ x, ‖η₀ x‖ ≤ δ) (hη₁ : ∀ y, ‖η₁ y‖ ≤ δ)
    (hlip : ∀ x y, ‖h₀ x - h₁ y‖ ≤ A * d x y) :
    ‖Complex.log (expectComplex μ (fun x => Complex.exp (h₀ x + η₀ x))) -
      Complex.log (expectComplex ν (fun y => Complex.exp (h₁ y + η₁ y)))‖ ≤
      2 * A * W d μ ν + 4 * δ := by
  let C := ‖Complex.log (expectComplex μ (fun x => Complex.exp (h₀ x + η₀ x))) -
      Complex.log (expectComplex ν (fun y => Complex.exp (h₁ y + η₁ y)))‖
  have hcost : ∀ π : Coupling μ ν, C ≤ 2 * A * π.cost d + 4 * δ := fun π =>
    complex_average_comparison_coupling π h₀ η₀ h₁ η₁ d A δ hδ hh₀ hh₁ hη₀ hη₁ hlip
  rcases eq_or_lt_of_le hA with hA | hA
  · simpa only [← hA, mul_zero, zero_mul, zero_add, ge_iff_le] using hcost (Coupling.prod μ ν)
  · have h2A : 0 < 2 * A := by positivity
    have hW : (C - 4 * δ) / (2 * A) ≤ W d μ ν := by
      apply le_W
      intro π
      apply (div_le_iff₀ h2A).2
      have hπ := hcost π
      linarith
    have h := (div_le_iff₀ h2A).1 hW
    change C ≤ _
    linarith

def mapLaw (μ : FinDist S) (f : S → T) : FinDist T := by
  classical
  exact μ.bind (fun x => FinDist.pure (f x))

def mapCoupling {S' T' : Type*} [Fintype S'] [Fintype T']
    (π : Coupling μ ν) (f : S → S') (g : T → T') :
    Coupling (mapLaw μ f) (mapLaw ν g) := by
  classical
  exact π.mixBind (fun x => FinDist.pure (f x)) (fun y => FinDist.pure (g y))
    (fun x y => Coupling.prod (FinDist.pure (f x)) (FinDist.pure (g y)))

theorem cost_mapCoupling {S' T' : Type*} [Fintype S'] [Fintype T']
    (π : Coupling μ ν) (f : S → S') (g : T → T') (d : S' → T' → ℝ) :
    (mapCoupling π f g).cost d = π.cost (fun x y => d (f x) (g y)) := by
  classical
  change (π.mixBind (fun x => FinDist.pure (f x)) (fun y => FinDist.pure (g y))
    (fun x y => Coupling.prod (FinDist.pure (f x)) (FinDist.pure (g y)))).cost d = _
  rw [Coupling.mixBind_cost]
  simp only [Coupling.cost, Coupling.prod, FinDist.pure]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]

theorem W_mapLaw_le {S' T' : Type*} [Fintype S'] [Fintype T']
    (f : S → S') (g : T → T') (d : S' → T' → ℝ)
    (hd : ∀ x y, 0 ≤ d x y) :
    W d (mapLaw μ f) (mapLaw ν g) ≤ W (fun x y => d (f x) (g y)) μ ν := by
  apply le_W
  intro π
  calc
    W d (mapLaw μ f) (mapLaw ν g) ≤ (mapCoupling π f g).cost d := W_le_cost hd _
    _ = π.cost (fun x y => d (f x) (g y)) := cost_mapCoupling π f g d

section HammingShells

variable {V C ι : Type*} [Fintype V]
variable [DecidableEq C] [DecidableEq ι]

def shellHam (shellOf : V → Option ι) (i : ι) (σ τ : V → C) : ℝ :=
  ∑ v, if shellOf v = some i then (if σ v = τ v then 0 else 1) else 0

theorem shellHam_nonneg (shellOf : V → Option ι) (i : ι) (σ τ : V → C) :
    0 ≤ shellHam shellOf i σ τ := by
  unfold shellHam
  apply Finset.sum_nonneg
  intro v _
  split_ifs <;> norm_num

theorem sum_shellHam_le_ham [Fintype ι] (shellOf : V → Option ι) (σ τ : V → C) :
    (∑ i, shellHam shellOf i σ τ) ≤ PottsCI.ham σ τ := by
  classical
  have hham : PottsCI.ham σ τ = ∑ v, if σ v = τ v then (0 : ℝ) else 1 := by
    unfold PottsCI.ham PottsCI.hamCard
    rw [Finset.natCast_card_filter]
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> simp_all
  rw [hham]
  unfold shellHam
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro v _
  cases shellOf v with
  | none =>
      simp only [reduceCtorEq, ↓reduceIte, Finset.sum_const_zero]
      split_ifs <;> norm_num
  | some i => simp only [Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Std.le_refl]

theorem exists_low_hamming_shell [Fintype C] [Fintype ι] [DecidableEq V] [Nonempty ι]
    (μ ν : FinDist (V → C)) (shellOf : V → Option ι) {B : ℝ}
    (hCI : W PottsCI.ham μ ν ≤ B) :
    ∃ i, W (shellHam shellOf i) μ ν ≤ B / Fintype.card ι := by
  exact exists_low_W_shell (μ := μ) (ν := ν) (shellHam shellOf) PottsCI.ham
    (shellHam_nonneg shellOf) (sum_shellHam_le_ham shellOf) hCI

end HammingShells

end

end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.Separator

open PottsCI PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable section

local instance (priority := 2000) (A B : Type*) : DecidableEq (A → B) := Classical.decEq _

variable {U S O C R : Type*}

abbrev Vertex (U S O : Type*) := U ⊕ (S ⊕ O)

def join (α : U → C) (ξ : S → C) (ζ : O → C) : Vertex U S O → C :=
  Sum.elim α (Sum.elim ξ ζ)

def shell (σ : Vertex U S O → C) : S → C := fun s => σ (Sum.inr (Sum.inl s))

def coloringEquiv : (Vertex U S O → C) ≃ (S → C) × ((U → C) × (O → C)) where
  toFun σ := (shell σ, (fun u => σ (Sum.inl u)), fun o => σ (Sum.inr (Sum.inr o)))
  invFun p := join p.2.1 p.1 p.2.2
  left_inv σ := by funext v; rcases v with u | s | o <;> rfl
  right_inv p := by cases p with | mk ξ p => cases p; rfl

def Separates (I : PinningData (Vertex U S O) C) : Prop :=
  ∀ u o, ¬ I.graph.Adj (Sum.inl u) (Sum.inr (Sum.inr o))

section Weight

variable [CommSemiring R]

def edgeWeight {V : Type*} (z : R) (σ : V → C) (e : Sym2 V) : R :=
  Sym2.lift ⟨fun u v => if σ u = σ v then z else 1, fun u v => by simp only [eq_comm]⟩ e

@[simp] theorem edgeWeight_mk {V : Type*} (z : R) (σ : V → C) (u v : V) :
    edgeWeight z σ s(u, v) = if σ u = σ v then z else 1 := rfl

def partialEdgeWeight (z : R) (σ : Vertex U S O → Option C) (e : Sym2 (Vertex U S O)) : R :=
  Sym2.lift ⟨fun u v => if ∃ c, σ u = some c ∧ σ v = some c then z else 1,
    fun u v => by simp only [and_comm]⟩ e

@[simp] theorem partialEdgeWeight_mk (z : R) (σ : Vertex U S O → Option C)
    (u v : Vertex U S O) :
    partialEdgeWeight z σ s(u, v) =
      if ∃ c, σ u = some c ∧ σ v = some c then z else 1 := rfl

end Weight

def insideColor (α : U → C) (ξ : S → C) : Vertex U S O → Option C :=
  Sum.elim (fun u => some (α u)) (Sum.elim (fun s => some (ξ s)) (fun _ => none))

def exteriorColor (ξ : S → C) (ζ : O → C) : Vertex U S O → Option C :=
  Sum.elim (fun _ => none) (Sum.elim (fun s => some (ξ s)) (fun o => some (ζ o)))

def isOutside : Vertex U S O → Prop := Sum.elim (fun _ => False) (Sum.elim (fun _ => False) (fun _ => True))

def touchesOutside (e : Sym2 (Vertex U S O)) : Prop :=
  Sym2.lift ⟨fun u v => isOutside u ∨ isOutside v, fun u v => by simp only [or_comm]⟩ e

@[simp] theorem touchesOutside_mk (u v : Vertex U S O) :
    touchesOutside s(u, v) ↔ isOutside u ∨ isOutside v := Iff.rfl

section Finite

variable [Fintype U] [Fintype S] [Fintype O] [Fintype C] [CommSemiring R]

def weight (I : PinningData (Vertex U S O) C) (z : R) (σ : Vertex U S O → C) : R :=
  (∏ v, z ^ I.boundaryCount v (σ v)) * ∏ e ∈ I.graph.edgeFinset, edgeWeight z σ e

def partition (I : PinningData (Vertex U S O) C) (z : R) : R :=
  ∑ σ : Vertex U S O → C, weight I z σ

def insideWeight (I : PinningData (Vertex U S O) C) (z : R) (α : U → C) (ξ : S → C) : R :=
  ((∏ u, z ^ I.boundaryCount (Sum.inl u) (α u)) *
    (∏ s, z ^ I.boundaryCount (Sum.inr (Sum.inl s)) (ξ s))) *
    ∏ e ∈ I.graph.edgeFinset.filter (fun e => ¬ touchesOutside e),
      partialEdgeWeight z (insideColor α ξ) e

def exteriorWeight (I : PinningData (Vertex U S O) C) (z : R) (ξ : S → C) (ζ : O → C) : R :=
  (∏ o, z ^ I.boundaryCount (Sum.inr (Sum.inr o)) (ζ o)) *
    ∏ e ∈ I.graph.edgeFinset.filter touchesOutside,
      partialEdgeWeight z (exteriorColor ξ ζ) e

def insidePartition (I : PinningData (Vertex U S O) C) (z : R) (ξ : S → C) : R :=
  ∑ α : U → C, insideWeight I z α ξ

def exteriorPartition (I : PinningData (Vertex U S O) C) (z : R) (ξ : S → C) : R :=
  ∑ ζ : O → C, exteriorWeight I z ξ ζ

omit [Fintype U] [Fintype S] [Fintype O] [Fintype C] in
lemma edgeWeight_eq_inside (z : R) (α : U → C) (ξ : S → C) (ζ : O → C)
    (e : Sym2 (Vertex U S O)) (he : ¬ touchesOutside e) :
    edgeWeight z (join α ξ ζ) e = partialEdgeWeight z (insideColor α ξ) e := by
  induction e using Sym2.ind with
  | _ v w =>
    rcases v with u | s | o <;> rcases w with u' | s' | o'
    all_goals simp_all [touchesOutside_mk, isOutside, insideColor, join, eq_comm]
    all_goals split_ifs <;> simp_all

omit [Fintype C] in
lemma edgeWeight_eq_exterior (I : PinningData (Vertex U S O) C) (hsep : Separates I)
    (z : R) (α : U → C) (ξ : S → C) (ζ : O → C)
    (e : Sym2 (Vertex U S O)) (he : e ∈ I.graph.edgeFinset) (hout : touchesOutside e) :
    edgeWeight z (join α ξ ζ) e = partialEdgeWeight z (exteriorColor ξ ζ) e := by
  induction e using Sym2.ind with
  | _ v w =>
    have hadj : I.graph.Adj v w := (SimpleGraph.mem_edgeFinset.mp he)
    rcases v with u | s | o <;> rcases w with u' | s' | o'
    all_goals simp_all [touchesOutside_mk, isOutside, exteriorColor, join, eq_comm]
    all_goals first
      | exact (hsep _ _ hadj).elim
      | exact (hsep _ _ hadj.symm).elim
      | split_ifs <;> simp_all

omit [Fintype C] in

theorem weight_join (I : PinningData (Vertex U S O) C) (hsep : Separates I)
    (z : R) (α : U → C) (ξ : S → C) (ζ : O → C) :
    weight I z (join α ξ ζ) = insideWeight I z α ξ * exteriorWeight I z ξ ζ := by
  have hin : (∏ e ∈ I.graph.edgeFinset.filter (fun e => ¬ touchesOutside e),
      edgeWeight z (join α ξ ζ) e) =
      ∏ e ∈ I.graph.edgeFinset.filter (fun e => ¬ touchesOutside e),
        partialEdgeWeight z (insideColor α ξ) e := by
    apply Finset.prod_congr rfl
    intro e he
    exact edgeWeight_eq_inside z α ξ ζ e (Finset.mem_filter.mp he).2
  have hout : (∏ e ∈ I.graph.edgeFinset.filter touchesOutside,
      edgeWeight z (join α ξ ζ) e) =
      ∏ e ∈ I.graph.edgeFinset.filter touchesOutside,
        partialEdgeWeight z (exteriorColor ξ ζ) e := by
    apply Finset.prod_congr rfl
    intro e he
    exact edgeWeight_eq_exterior I hsep z α ξ ζ e
      (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
  unfold weight insideWeight exteriorWeight
  rw [← Finset.prod_filter_mul_prod_filter_not I.graph.edgeFinset touchesOutside]
  rw [hin, hout]
  simp only [Fintype.prod_sum_type, join, Sum.elim_inl, Sum.elim_inr]
  ring

omit [CommSemiring R] in

theorem sum_colorings {M : Type*} [AddCommMonoid M] (f : (Vertex U S O → C) → M) :
    (∑ σ : Vertex U S O → C, f σ) =
      ∑ ξ : S → C, ∑ α : U → C, ∑ ζ : O → C, f (join α ξ ζ) := by
  rw [Fintype.sum_equiv coloringEquiv _
    (fun p : (S → C) × ((U → C) × (O → C)) => f (join p.2.1 p.1 p.2.2))
      (fun σ => by congr 1; exact (coloringEquiv.left_inv σ).symm)]
  simp only [Fintype.sum_prod_type]

theorem partition_eq_triple_sum (I : PinningData (Vertex U S O) C) (z : R) :
    partition I z = ∑ ξ : S → C, ∑ α : U → C, ∑ ζ : O → C, weight I z (join α ξ ζ) := by
  unfold partition
  rw [Fintype.sum_equiv coloringEquiv _
    (fun p : (S → C) × ((U → C) × (O → C)) => weight I z (join p.2.1 p.1 p.2.2))
      (fun σ => by congr 1; exact (coloringEquiv.left_inv σ).symm)]
  simp only [Fintype.sum_prod_type]

theorem partition_factorization (I : PinningData (Vertex U S O) C) (hsep : Separates I) (z : R) :
    partition I z = ∑ ξ : S → C, insidePartition I z ξ * exteriorPartition I z ξ := by
  rw [partition_eq_triple_sum]
  apply Finset.sum_congr rfl
  intro ξ _
  simp_rw [weight_join I hsep]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  rfl

end Finite

section Real

variable [Fintype U] [Fintype S] [Fintype O] [Fintype C]

omit [Fintype C] in

theorem weight_real (I : PinningData (Vertex U S O) C) (x : ℝ) (σ : Vertex U S O → C) :
    weight I x σ = I.weight x σ := rfl

def shellMarginal (I : PinningData (Vertex U S O) C) (x : ℝ) (hx : 0 ≤ x)
    (hZ : 0 < I.partition x) : FinDist (S → C) :=
  mapLaw (I.gibbs x hx hZ) shell

theorem shellMarginal_apply (I : PinningData (Vertex U S O) C) (hsep : Separates I)
    (x : ℝ) (hx : 0 ≤ x) (hZ : 0 < I.partition x) (ξ : S → C) :
    (shellMarginal I x hx hZ).w ξ =
      insidePartition I x ξ * exteriorPartition I x ξ / I.partition x := by
  simp only [shellMarginal, mapLaw, FinDist.bind, FinDist.pure, PinningData.gibbs]
  change (∑ σ : Vertex U S O → C,
    (weight I x σ / I.partition x) * (if ξ = shell σ then 1 else 0)) = _
  rw [sum_colorings]
  simp_rw [weight_join I hsep]
  change (∑ η : S → C, ∑ α : U → C, ∑ ζ : O → C,
    (insideWeight I x α η * exteriorWeight I x η ζ / I.partition x) *
      (if ξ = η then 1 else 0)) = _
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp_rw [← Finset.sum_div, ← Finset.mul_sum]
  rw [← Finset.sum_mul]
  rfl

end Real

end

end ZeroFreeness.Potts.Separator

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.Separator

open PottsCI PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable section

local instance (priority := 2000) (A B : Type*) : DecidableEq (A → B) := Classical.decEq _

variable {U S O C R R' : Type*}

section Map

variable [CommSemiring R] [CommSemiring R']

variable [Fintype U] [Fintype S] [Fintype O] [Fintype C]

end Map

section Positive

variable [Fintype U] [Fintype S] [Fintype O] [Fintype C]

end Positive

end

end ZeroFreeness.Potts.Separator

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.Separator

open PottsCI
open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable section

local instance (priority := 2000) (A B : Type*) : DecidableEq (A → B) := Classical.decEq _

variable {U S O C R : Type*}

def outsideEmbedding : O ↪ Vertex U S O where
  toFun o := Sum.inr (Sum.inr o)
  inj' := by intro a b h; simpa only [Sum.inr.injEq] using h

@[simp] theorem outsideEmbedding_apply (o : O) :
    (outsideEmbedding : O ↪ Vertex U S O) o = Sum.inr (Sum.inr o) := rfl

def crossingEmbedding : S × O ↪ Sym2 (Vertex U S O) where
  toFun p := s(Sum.inr (Sum.inl p.1), Sum.inr (Sum.inr p.2))
  inj' := by
    intro a b h
    exact Prod.ext ((by simpa only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Sum.inr.injEq,
        Sum.inl.injEq, Prod.swap_prod_mk, reduceCtorEq, and_self,
        or_false] using h : a.1 = b.1 ∧ a.2 = b.2).1)
      ((by simpa only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq,
          Prod.swap_prod_mk, reduceCtorEq, and_self, or_false] using h : a.1 = b.1 ∧ a.2 = b.2).2)

@[simp] theorem crossingEmbedding_apply (p : S × O) :
    (crossingEmbedding : S × O ↪ Sym2 (Vertex U S O)) p =
      s(Sum.inr (Sum.inl p.1), Sum.inr (Sum.inr p.2)) := rfl

def allOutside (e : Sym2 (Vertex U S O)) : Prop :=
  Sym2.lift ⟨fun u v => isOutside u ∧ isOutside v, fun u v => by simp only [and_comm]⟩ e

@[simp] theorem allOutside_mk (u v : Vertex U S O) :
    allOutside s(u, v) ↔ isOutside u ∧ isOutside v := Iff.rfl

variable [Fintype U] [Fintype S] [Fintype O] [Fintype C]

def exteriorData (I : PinningData (Vertex U S O) C) (ξ : S → C) : PinningData O C where
  graph := I.graph.comap outsideEmbedding
  boundaryCount o c := I.boundaryCount (outsideEmbedding o) c +
    ∑ s : S, if I.graph.Adj (Sum.inr (Sum.inl s)) (outsideEmbedding o) ∧ ξ s = c then 1 else 0

def crossingPairs (I : PinningData (Vertex U S O) C) : Finset (S × O) :=
  Finset.univ.filter (fun p => I.graph.Adj (Sum.inr (Sum.inl p.1)) (outsideEmbedding p.2))

omit [Fintype C] in
lemma outsideEdges_eq_filter (I : PinningData (Vertex U S O) C) :
    (I.graph.comap outsideEmbedding).edgeFinset.map outsideEmbedding.sym2Map =
      I.graph.edgeFinset.filter allOutside := by
  ext e
  constructor
  · intro he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp he
    induction f using Sym2.ind with
    | _ a b =>
      apply Finset.mem_filter.mpr
      constructor
      · have hadj : (I.graph.comap outsideEmbedding).Adj a b :=
          SimpleGraph.mem_edgeFinset.mp hf
        exact SimpleGraph.mem_edgeFinset.mpr hadj
      · change True ∧ True
        exact ⟨trivial, trivial⟩
  · intro he
    obtain ⟨hedge, hall⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with
    | _ a b =>
      rcases a with u | s | o <;> rcases b with u' | s' | o'
      all_goals simp only [allOutside_mk, isOutside, Sum.elim_inl, Sum.elim_inr,
        false_and, and_false] at hall
      refine Finset.mem_map.mpr ⟨s(o, o'), ?_, rfl⟩
      have hadj : I.graph.Adj (Sum.inr (Sum.inr o)) (Sum.inr (Sum.inr o')) :=
        SimpleGraph.mem_edgeFinset.mp hedge
      exact SimpleGraph.mem_edgeFinset.mpr hadj

omit [Fintype C] in
lemma crossingEdges_eq_filter (I : PinningData (Vertex U S O) C) (hsep : Separates I) :
    (crossingPairs I).map crossingEmbedding =
      I.graph.edgeFinset.filter (fun e => touchesOutside e ∧ ¬ allOutside e) := by
  ext e
  constructor
  · intro he
    obtain ⟨⟨s, o⟩, hpair, rfl⟩ := Finset.mem_map.mp he
    have hadj : I.graph.Adj (Sum.inr (Sum.inl s)) (outsideEmbedding o) :=
      (Finset.mem_filter.mp hpair).2
    apply Finset.mem_filter.mpr
    refine ⟨SimpleGraph.mem_edgeFinset.mpr hadj, ?_, ?_⟩
    · change False ∨ True
      exact Or.inr trivial
    · change ¬ (False ∧ True)
      simp only [and_true, not_false_eq_true]
  · intro he
    obtain ⟨hedge, hout, hnot⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : I.graph.Adj a b := SimpleGraph.mem_edgeFinset.mp hedge
      rcases a with u | s | o <;> rcases b with u' | s' | o'
      all_goals simp only [touchesOutside_mk, allOutside_mk, isOutside, Sum.elim_inl,
        Sum.elim_inr, false_or, or_false, true_and, and_true] at hout hnot
      · exact (hsep u o' hadj).elim
      · refine Finset.mem_map.mpr ⟨(s, o'), ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
      · exact (hsep u' o hadj.symm).elim
      · refine Finset.mem_map.mpr ⟨(s', o), ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩
        · exact Sym2.eq_swap
      · exact (hnot trivial).elim

omit [Fintype U] [Fintype S] [Fintype O] [Fintype C] in
lemma allOutside_touchesOutside (e : Sym2 (Vertex U S O)) (h : allOutside e) :
    touchesOutside e := by
  induction e using Sym2.ind with
  | _ a b => exact Or.inl h.1

omit [Fintype C] in
lemma exterior_edge_product [CommMonoid R]
    (I : PinningData (Vertex U S O) C) (hsep : Separates I)
    (f : Sym2 (Vertex U S O) → R) :
    (∏ e ∈ I.graph.edgeFinset.filter touchesOutside, f e) =
      (∏ p ∈ crossingPairs I, f (crossingEmbedding p)) *
      ∏ e ∈ (I.graph.comap outsideEmbedding).edgeFinset, f (outsideEmbedding.sym2Map e) := by
  have hout : (I.graph.edgeFinset.filter touchesOutside).filter allOutside =
      I.graph.edgeFinset.filter allOutside := by
    ext e
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩,
      fun h => ⟨⟨h.1, allOutside_touchesOutside e h.2⟩, h.2⟩⟩
  rw [← Finset.prod_filter_not_mul_prod_filter
    (I.graph.edgeFinset.filter touchesOutside) allOutside f]
  rw [Finset.filter_filter, hout, ← crossingEdges_eq_filter I hsep, ← outsideEdges_eq_filter I]
  simp only [Finset.prod_map]

section Weight

variable [CommSemiring R]

omit [Fintype U] [Fintype S] [Fintype O] [Fintype C] in
lemma partialEdgeWeight_crossing (z : R) (ξ : S → C) (ζ : O → C) (p : S × O) :
    partialEdgeWeight z (exteriorColor ξ ζ) (crossingEmbedding (U := U) p) =
      if ξ p.1 = ζ p.2 then z else 1 := by
  simp only [crossingEmbedding_apply, partialEdgeWeight_mk, exteriorColor,
    Sum.elim_inl, Sum.elim_inr, Option.some.injEq]
  by_cases h : ξ p.1 = ζ p.2 <;> simp_all [eq_comm]

omit [Fintype U] [Fintype S] [Fintype O] [Fintype C] in
lemma partialEdgeWeight_outside (z : R) (ξ : S → C) (ζ : O → C) (e : Sym2 O) :
    partialEdgeWeight z (exteriorColor (U := U) ξ ζ) (outsideEmbedding.sym2Map e) =
      edgeWeight z ζ e := by
  induction e using Sym2.ind with
  | _ a b =>
    change (if ∃ c, some (ζ a) = some c ∧ some (ζ b) = some c then z else 1) =
      (if ζ a = ζ b then z else 1)
    by_cases h : ζ a = ζ b <;> simp_all [eq_comm]

omit [Fintype U] [Fintype C] in
lemma crossing_product_eq_boundary (I : PinningData (Vertex U S O) C)
    (z : R) (ξ : S → C) (ζ : O → C) :
    (∏ p ∈ crossingPairs I, if ξ p.1 = ζ p.2 then z else 1) =
      ∏ o : O, z ^ (∑ s : S,
        if I.graph.Adj (Sum.inr (Sum.inl s)) (outsideEmbedding o) ∧ ξ s = ζ o then 1 else 0) := by
  unfold crossingPairs
  rw [Finset.prod_filter]
  simp only [Fintype.prod_prod_type]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro o _
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro s _
  by_cases ha : I.graph.Adj (Sum.inr (Sum.inl s)) (outsideEmbedding o)
  all_goals by_cases hc : ξ s = ζ o
  all_goals simp_all

def pinningProductWeight {V : Type*} [Fintype V] (I : PinningData V C)
    (z : R) (σ : V → C) : R :=
  (∏ v, z ^ I.boundaryCount v (σ v)) * ∏ e ∈ I.graph.edgeFinset, edgeWeight z σ e

omit [Fintype C] in

theorem exteriorWeight_eq_pinningProductWeight
    (I : PinningData (Vertex U S O) C) (hsep : Separates I)
    (z : R) (ξ : S → C) (ζ : O → C) :
    exteriorWeight I z ξ ζ = pinningProductWeight (exteriorData I ξ) z ζ := by
  unfold exteriorWeight
  rw [exterior_edge_product I hsep]
  simp_rw [partialEdgeWeight_crossing, partialEdgeWeight_outside]
  rw [crossing_product_eq_boundary]
  unfold pinningProductWeight exteriorData
  simp only [pow_add, Finset.prod_mul_distrib]
  dsimp only [outsideEmbedding]
  rw [mul_assoc]
  congr 1

end Weight

theorem exteriorPartition_eq_real_partition (I : PinningData (Vertex U S O) C)
    (hsep : Separates I) (x : ℝ) (ξ : S → C) :
    exteriorPartition I x ξ = (exteriorData I ξ).partition x := by
  unfold exteriorPartition PinningData.partition
  apply Finset.sum_congr rfl
  intro ζ _
  exact exteriorWeight_eq_pinningProductWeight I hsep x ξ ζ

end

end ZeroFreeness.Potts.Separator

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.Separator

open PottsCI
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false

variable {U S O C : Type*} [Fintype U] [Fintype S] [Fintype O] [Fintype C]

lemma graph_degree_eq_adj_sum {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    G.degree v = ∑ w : V, if G.Adj v w then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  simp only [Finset.card_filter]

theorem exteriorData_boundary_sum (I : PinningData (Vertex U S O) C)
    (ξ : S → C) (o : O) :
    (∑ c : C, (exteriorData I ξ).boundaryCount o c) =
      (∑ c : C, I.boundaryCount (outsideEmbedding o) c) +
        ∑ s : S, if I.graph.Adj (Sum.inr (Sum.inl s)) (outsideEmbedding o) then 1 else 0 := by
  simp only [exteriorData, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hadj : I.graph.Adj (Sum.inr (Sum.inl s)) (outsideEmbedding o)
  · change I.graph.Adj (Sum.inr (Sum.inl s)) (Sum.inr (Sum.inr o)) at hadj
    simp only [outsideEmbedding_apply, hadj, eq_comm, true_and, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
  · change ¬ I.graph.Adj (Sum.inr (Sum.inl s)) (Sum.inr (Sum.inr o)) at hadj
    simp only [outsideEmbedding_apply, hadj, false_and, ↓reduceIte, Finset.sum_const_zero]

theorem exteriorData_free_degree (I : PinningData (Vertex U S O) C)
    (hsep : Separates I) (ξ : S → C) (o : O) :
    (exteriorData I ξ).graph.degree o +
        (∑ s : S, if I.graph.Adj (Sum.inr (Sum.inl s)) (outsideEmbedding o) then 1 else 0) =
      I.graph.degree (outsideEmbedding o) := by
  simp only [graph_degree_eq_adj_sum, Fintype.sum_sum_type]
  have hz (u : U) : ¬ I.graph.Adj (outsideEmbedding o) (Sum.inl u) :=
    fun hh => hsep u o hh.symm
  simp only [hz, if_false, Finset.sum_const_zero, zero_add]
  have hs (s : S) : I.graph.Adj (Sum.inr (Sum.inl s)) (outsideEmbedding o) ↔
      I.graph.Adj (outsideEmbedding o) (Sum.inr (Sum.inl s)) := I.graph.adj_comm _ _
  simp only [hs]
  change (∑ w : O, if I.graph.Adj (outsideEmbedding o) (outsideEmbedding w) then 1 else 0) +
      (∑ s : S, if I.graph.Adj (outsideEmbedding o) (Sum.inr (Sum.inl s)) then 1 else 0) = _
  exact Nat.add_comm _ _

theorem exteriorData_constraintDegree (I : PinningData (Vertex U S O) C)
    (hsep : Separates I) (ξ : S → C) (o : O) :
    (exteriorData I ξ).constraintDegree o = I.constraintDegree (outsideEmbedding o) := by
  rw [PinningData.constraintDegree, exteriorData_boundary_sum]
  unfold PinningData.constraintDegree
  rw [← exteriorData_free_degree I hsep ξ o]
  omega

theorem exteriorData_degreeBound (I : PinningData (Vertex U S O) C)
    (hsep : Separates I) {Δ : ℕ} (hdegree : I.DegreeBound Δ) (ξ : S → C) :
    (exteriorData I ξ).DegreeBound Δ := by
  intro o
  rw [exteriorData_constraintDegree I hsep ξ o]
  exact hdegree (outsideEmbedding o)

end
end ZeroFreeness.Potts.Separator

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts

open PottsCI

attribute [local instance] Classical.propDecidable

noncomputable section

variable {V C : Type*}

def addBoundarySet (I : PinningData V C) (S : Finset V) (c : C) : PinningData V C where
  graph := I.graph
  boundaryCount := fun v b => I.boundaryCount v b + if v ∈ S ∧ b = c then 1 else 0

@[simp] theorem addBoundarySet_empty (I : PinningData V C) (c : C) :
    addBoundarySet I ∅ c = I := by
  cases I
  simp only [addBoundarySet, Finset.notMem_empty, false_and, ↓reduceIte, add_zero]

end

end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts

open PottsCI Separator
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false

variable {O C : Type*} [Fintype O] [Fintype C]

def optionMiddleData (I : PinningData (Option O) C) : PinningData O C where
  graph := I.graph.comap Option.some
  boundaryCount o := I.boundaryCount (some o)

def optionRootNeighbours (I : PinningData (Option O) C) : Finset O :=
  Finset.univ.filter (fun o => I.graph.Adj none (some o))

def optionChildData (I : PinningData (Option O) C) (a : C) : PinningData O C :=
  addBoundarySet (optionMiddleData I) (optionRootNeighbours I) a

lemma optionChildData_count (I : PinningData (Option O) C) (a c : C) (o : O) :
    (optionChildData I a).boundaryCount o c = I.boundaryCount (some o) c +
      if I.graph.Adj none (some o) ∧ c = a then 1 else 0 := by
  simp only [optionChildData, addBoundarySet, optionMiddleData, optionRootNeighbours,
    Finset.mem_filter, Finset.mem_univ, true_and]

lemma optionMiddleData_degree (I : PinningData (Option O) C) (o : O) :
    (optionMiddleData I).graph.degree o + (if I.graph.Adj none (some o) then 1 else 0) =
      I.graph.degree (some o) := by
  simp only [graph_degree_eq_adj_sum, Fintype.sum_option]
  change (∑ w : O, if I.graph.Adj (some o) (some w) then 1 else 0) +
    (if I.graph.Adj none (some o) then 1 else 0) = _
  rw [I.graph.adj_comm none (some o)]
  omega

theorem optionChildData_constraintDegree (I : PinningData (Option O) C) (a : C) (o : O) :
    (optionChildData I a).constraintDegree o = I.constraintDegree (some o) := by
  have hb : (∑ c : C, (optionChildData I a).boundaryCount o c) =
      (∑ c : C, I.boundaryCount (some o) c) +
        (if I.graph.Adj none (some o) then 1 else 0) := by
    simp only [optionChildData_count, Finset.sum_add_distrib]
    by_cases he : I.graph.Adj none (some o) <;> simp only [he, true_and, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Nat.add_left_cancel_iff, false_and, Finset.sum_const_zero,
        add_zero]
  rw [PinningData.constraintDegree, hb]
  change (optionMiddleData I).graph.degree o + _ = _
  rw [PinningData.constraintDegree, ← optionMiddleData_degree I o]
  omega

theorem optionChildData_degreeBound (I : PinningData (Option O) C)
    {Δ : ℕ} (hdegree : I.DegreeBound Δ) (a : C) : (optionChildData I a).DegreeBound Δ := by
  intro o
  rw [optionChildData_constraintDegree]
  exact hdegree _

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace PottsCI

open Finset

attribute [local instance] Classical.propDecidable

variable {V : Type*} {C : Type*}
variable [Fintype V] [Fintype C]

namespace PinningData

variable (I : PinningData V C)

end PinningData

end PottsCI

end

section
set_option autoImplicit true

namespace PottsCI

open Finset

attribute [local instance] Classical.propDecidable

variable {V C : Type*}
variable [Fintype V] [Fintype C]

namespace PinningData

variable (I : PinningData V C)

end PinningData

end PottsCI

end

section
set_option autoImplicit true

namespace PottsCI
namespace Vigoda

open Finset

attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V C : Type*}
variable [Fintype V] [Fintype C]

end Vigoda
end PottsCI

end

section
set_option autoImplicit true

namespace PottsCI.Vigoda
open Finset
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end PottsCI.Vigoda

end

section
set_option autoImplicit true

namespace PottsCI.Vigoda
open Finset
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C]

end
end PottsCI.Vigoda

end

section
set_option autoImplicit true

namespace ZeroFreeness
open Finset PottsCI
noncomputable section
variable {S T : Type*} [Fintype S] [Fintype T]

namespace PartialCoupling

variable {mu : FinDist S} {nu : FinDist T}

end PartialCoupling
end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness.VigodaArithmetic

open PottsCI.Vigoda

noncomputable section

end

end ZeroFreeness.VigodaArithmetic

end

section
set_option autoImplicit true

namespace ZeroFreeness.VigodaArithmetic

open PottsCI.Vigoda

noncomputable section

end

end ZeroFreeness.VigodaArithmetic

end

section
set_option autoImplicit true

namespace ZeroFreeness.IncidenceMatching

open scoped BigOperators
open PottsCI PottsCI.Vigoda ZeroFreeness.VigodaArithmetic

noncomputable section

variable {I A B : Type*} [Fintype I]
variable [DecidableEq A] [DecidableEq B]

end

end ZeroFreeness.IncidenceMatching

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

namespace PartialCoupling
variable {S T : Type*} [Fintype S] [Fintype T]
variable {mu : FinDist S} {nu : FinDist T}

end PartialCoupling

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness.RootComponentGeometry

open Finset PottsCI PottsCI.Vigoda
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V C : Type*} [Fintype V]

end
end ZeroFreeness.RootComponentGeometry

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open RootComponentGeometry VigodaArithmetic
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance rootAllocationFunctionDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace PottsCI.Vigoda
open Finset
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V]

end
end PottsCI.Vigoda

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance regularAllocationFunctionDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness.PartialCoupling
open PottsCI
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
variable {S T K : Type*} [Fintype S] [Fintype T] [Fintype K]
variable {mu : FinDist S} {nu : FinDist T}

end
end ZeroFreeness.PartialCoupling

end

section
set_option autoImplicit true

namespace ZeroFreeness.RegularColourCharge

open Finset PottsCI PottsCI.Vigoda RootComponentGeometry VigodaArithmetic
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.RegularColourCharge

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open RootComponentGeometry RegularColourCharge
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance globalRegularFunctionDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness

open PottsCI PottsCI.FinDist PottsCI.Vigoda
open RootComponentGeometry RegularColourCharge
open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable section

namespace PartialCoupling

variable {S T K : Type*} [Fintype S] [Fintype T]
variable {μ : FinDist S} {ν : FinDist T}

end PartialCoupling

section Hamming

variable {V C : Type*} [Fintype V] [Fintype C]
local instance hardGlobalCostConfigDecEq : DecidableEq (V → C) := Classical.decEq _

end Hamming

end

end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open RootComponentGeometry RegularColourCharge
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance regularRatesFunctionDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open RootComponentGeometry RegularColourCharge
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance incidenceRatesFunctionDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open RootComponentGeometry RegularColourCharge
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance pieceSumsFunctionDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open RootComponentGeometry RegularColourCharge
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance singletonRegularFunctionDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
local instance baselineDataConfigDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness

open PottsCI PottsCI.FinDist PottsCI.Vigoda RootComponentGeometry RegularColourCharge
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section

variable {V C : Type*} [Fintype V] [Fintype C]
local instance hardRegularCostConfigDecEq : DecidableEq (V → C) := Classical.decEq _
set_option linter.unusedSectionVars false

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C]
local instance hardRootColoursColouringDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C]
local instance : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
local instance rootColourChargeColouringDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.FinDist PottsCI.Vigoda
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
local instance hardRootCostConfigDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
local instance baselinePartitionConfigDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness.VigodaArithmetic
noncomputable section

end
end ZeroFreeness.VigodaArithmetic

end

section
set_option autoImplicit true

namespace ZeroFreeness.VigodaArithmetic
noncomputable section

end
end ZeroFreeness.VigodaArithmetic

end

section
set_option autoImplicit true

namespace ZeroFreeness.RegularColourCharge
open Finset PottsCI PottsCI.Vigoda RootComponentGeometry VigodaArithmetic
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.RegularColourCharge

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C]

variable [Nonempty V] [Nonempty C]

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness

open PottsCI PottsCI.FinDist PottsCI.Vigoda RegularColourCharge
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section

variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness

attribute [local instance] Classical.propDecidable

open PottsCI PottsCI.FinDist
open scoped BigOperators
noncomputable section

variable {K A B : Type*} [Fintype K] [DecidableEq K] [Fintype A] [Fintype B]

theorem expectReal_mapLaw (p : FinDist A) (f : A → B) (g : B → ℝ) :
    expectReal (mapLaw p f) g = expectReal p (fun a => g (f a)) := by
  classical
  simp only [expectReal, mapLaw, FinDist.bind_w, FinDist.pure]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]

theorem mapLaw_comp {D : Type*} [Fintype D] (p : FinDist A) (f : A → B) (g : B → D) :
    mapLaw (mapLaw p f) g = mapLaw p (fun a => g (f a)) := by
  apply FinDist.ext
  funext d
  simp only [mapLaw, FinDist.bind_w, FinDist.pure]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (f a)]
  · simp only [↓reduceIte, mul_one, mul_ite, mul_zero]
  · intro b _ hb
    simp only [hb, ↓reduceIte, mul_zero, mul_ite, mul_one, ite_self]
  · simp only [Finset.mem_univ, not_true_eq_false, ↓reduceIte, mul_one, mul_ite, mul_zero,
      ite_eq_right_iff, IsEmpty.forall_iff]

theorem mapLaw_equiv_w (p : FinDist A) (e : A ≃ B) (b : B) :
    (mapLaw p e).w b = p.w (e.symm b) := by
  simp only [mapLaw, FinDist.bind_w, FinDist.pure]
  have he (a : A) : b = e a ↔ a = e.symm b := by
    constructor
    · intro h
      exact (e.symm_apply_apply a).symm.trans (congrArg e.symm h.symm)
    · intro h
      simp only [h, Equiv.apply_symm_apply]
  simp_rw [he, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness

open PottsCI PottsCI.FinDist PottsCI.Vigoda
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option maxHeartbeats 1200000

variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.FinDist PottsCI.Vigoda
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section

variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace PottsCI

open Finset

attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V : Type*} {C : Type*}
variable [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

structure PartialColouring (V C : Type*) [DecidableEq V] where
  domain : Finset V
  colour : domain → C

namespace PartialColouring

variable (tau : PartialColouring V C)

def freeSet : Set V := {v | v ∉ tau.domain}

abbrev FreeVertex := tau.freeSet

def extend (sigma : tau.FreeVertex → C) (v : V) : C :=
  if h : v ∈ tau.domain then tau.colour ⟨v, h⟩ else sigma ⟨v, h⟩

@[simp]
lemma extend_of_mem (sigma : tau.FreeVertex → C) {v : V} (hv : v ∈ tau.domain) :
    tau.extend sigma v = tau.colour ⟨v, hv⟩ := by
  simp only [extend, hv, ↓reduceDIte]

@[simp]
lemma extend_of_not_mem (sigma : tau.FreeVertex → C) {v : V} (hv : v ∉ tau.domain) :
    tau.extend sigma v = sigma ⟨v, hv⟩ := by
  simp only [extend, hv, ↓reduceDIte]

def Extends (sigma : V → C) : Prop :=
  ∀ v (hv : v ∈ tau.domain), sigma v = tau.colour ⟨v, hv⟩

def restrictFree (sigma : V → C) : tau.FreeVertex → C := fun v ↦ sigma v.1

@[simp]
lemma restrictFree_extend (sigma : tau.FreeVertex → C) :
    tau.restrictFree (tau.extend sigma) = sigma := by
  funext v
  exact tau.extend_of_not_mem sigma v.2

lemma extend_extends (sigma : tau.FreeVertex → C) : tau.Extends (tau.extend sigma) := by
  intro v hv
  exact tau.extend_of_mem sigma hv

lemma extend_restrictFree {sigma : V → C} (hsigma : tau.Extends sigma) :
    tau.extend (tau.restrictFree sigma) = sigma := by
  funext v
  by_cases hv : v ∈ tau.domain
  · rw [tau.extend_of_mem _ hv, hsigma v hv]
  · rw [tau.extend_of_not_mem _ hv]
    rfl

def extensionEquiv : (tau.FreeVertex → C) ≃ {sigma : V → C // tau.Extends sigma} where
  toFun := fun sigma ↦ ⟨tau.extend sigma, tau.extend_extends sigma⟩
  invFun := fun sigma ↦ tau.restrictFree sigma.1
  left_inv := tau.restrictFree_extend
  right_inv := fun sigma ↦ by
    apply Subtype.ext
    exact tau.extend_restrictFree sigma.2

def freeGraph (G : SimpleGraph V) : SimpleGraph tau.FreeVertex :=
  G.induce tau.freeSet

noncomputable def pinnedNeighbours (G : SimpleGraph V) (u : tau.FreeVertex) : Finset tau.domain :=
  Finset.univ.filter fun v ↦ G.Adj u.1 v.1

noncomputable def boundaryCount (G : SimpleGraph V) (u : tau.FreeVertex) (c : C) : ℕ :=
  (tau.pinnedNeighbours G u).filter (fun v ↦ tau.colour v = c) |>.card

noncomputable def toPinningData (G : SimpleGraph V) : PinningData tau.FreeVertex C where
  graph := tau.freeGraph G
  boundaryCount := tau.boundaryCount G

@[simp]
lemma toPinningData_graph (G : SimpleGraph V) :
    (tau.toPinningData G).graph = tau.freeGraph G := rfl

@[simp]
lemma toPinningData_boundaryCount (G : SimpleGraph V) (u : tau.FreeVertex) (c : C) :
    (tau.toPinningData G).boundaryCount u c = tau.boundaryCount G u c := rfl

lemma sum_boundaryCount (G : SimpleGraph V) (u : tau.FreeVertex) :
    ∑ c, tau.boundaryCount G u c = (tau.pinnedNeighbours G u).card := by
  unfold boundaryCount
  simpa using
    (Finset.sum_card_fiberwise_eq_card_filter (tau.pinnedNeighbours G u)
      (Finset.univ : Finset C) tau.colour)

lemma map_pinnedNeighbours (G : SimpleGraph V) (u : tau.FreeVertex) :
    (tau.pinnedNeighbours G u).map (Function.Embedding.subtype _) =
      (G.neighborFinset u.1).filter (fun v ↦ v ∈ tau.domain) := by
  ext v
  simp only [pinnedNeighbours, univ_eq_attach, mem_map, mem_filter, mem_attach, true_and,
      Function.Embedding.subtype_apply, Subtype.exists, exists_and_left, exists_prop,
      exists_eq_right_right, SimpleGraph.mem_neighborFinset]

lemma card_pinnedNeighbours (G : SimpleGraph V) (u : tau.FreeVertex) :
    (tau.pinnedNeighbours G u).card =
      ((G.neighborFinset u.1).filter (fun v ↦ v ∈ tau.domain)).card := by
  rw [← tau.map_pinnedNeighbours G u, Finset.card_map]

lemma free_degree_eq_card_filter (G : SimpleGraph V) (u : tau.FreeVertex) :
    (tau.freeGraph G).degree u =
      ((G.neighborFinset u.1).filter (fun v ↦ v ∉ tau.domain)).card := by
  change ((tau.freeGraph G).neighborFinset u).card = _
  apply Finset.card_bij (fun v _ ↦ v.1)
  · intro v hv
    refine Finset.mem_filter.mpr ⟨?_, v.2⟩
    rw [SimpleGraph.mem_neighborFinset] at hv ⊢
    exact hv
  · intro v _ w _ heq
    exact Subtype.ext heq
  · intro v hv
    refine ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact (G.mem_neighborFinset u.1 v).mp (Finset.mem_filter.mp hv).1

lemma constraintDegree_eq_degree (G : SimpleGraph V) (u : tau.FreeVertex) :
    (tau.toPinningData G).constraintDegree u = G.degree u.1 := by
  rw [PinningData.constraintDegree]
  change (tau.freeGraph G).degree u + ∑ c, tau.boundaryCount G u c = G.degree u.1
  rw [tau.sum_boundaryCount G u,
    tau.card_pinnedNeighbours G u, tau.free_degree_eq_card_filter G u,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  simpa only [SimpleGraph.card_neighborFinset_eq_degree,
      Decidable.not_not] using (Finset.card_filter_add_card_filter_not
    (s := G.neighborFinset u.1) (p := fun v ↦ v ∉ tau.domain))

lemma degreeBound_of_original (G : SimpleGraph V) {Δ : ℕ}
    (hdegree : ∀ v, G.degree v ≤ Δ) : (tau.toPinningData G).DegreeBound Δ := by
  intro u
  rw [tau.constraintDegree_eq_degree G u]
  exact hdegree u.1

def sameColour (sigma : tau.FreeVertex → C) (e : Sym2 tau.FreeVertex) : Prop :=
  Sym2.lift
    ⟨fun u v ↦ sigma u = sigma v, fun u v ↦ by simp only [eq_comm]⟩ e

@[simp]
lemma sameColour_mk (sigma : tau.FreeVertex → C) (u v : tau.FreeVertex) :
    tau.sameColour sigma s(u, v) ↔ sigma u = sigma v := by
  rfl

noncomputable def freeConflictCount (G : SimpleGraph V) (sigma : tau.FreeVertex → C) : ℕ :=
  ((tau.freeGraph G).edgeFinset.filter (tau.sameColour sigma)).card

noncomputable def boundaryConflictCount (G : SimpleGraph V) (sigma : tau.FreeVertex → C) : ℕ :=
  ∑ u, tau.boundaryCount G u (sigma u)

lemma edgeFactor_eq_of_sameColour (x : ℝ) (sigma : tau.FreeVertex → C)
    (e : Sym2 tau.FreeVertex) :
    PinningData.edgeFactor x sigma e = if tau.sameColour sigma e then x else 1 := by
  induction e using Sym2.ind with
  | _ u v =>
      by_cases h : sigma u = sigma v <;> simp only [PinningData.edgeFactor_mk, h, ↓reduceIte,
          sameColour, Sym2.lift_mk]

lemma prod_edgeFactor_eq_pow (G : SimpleGraph V) (x : ℝ)
    (sigma : tau.FreeVertex → C) :
    (∏ e ∈ (tau.freeGraph G).edgeFinset, PinningData.edgeFactor x sigma e) =
      x ^ tau.freeConflictCount G sigma := by
  let S := (tau.freeGraph G).edgeFinset
  have hprod : ∀ T : Finset (Sym2 tau.FreeVertex),
      (∏ e ∈ T, PinningData.edgeFactor x sigma e) =
        x ^ (T.filter (tau.sameColour sigma)).card := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp only [prod_empty, filter_empty, card_empty, pow_zero]
    | @insert e T he ih =>
      by_cases hsame : tau.sameColour sigma e
      · have hefilter : e ∉ T.filter (tau.sameColour sigma) :=
          fun he' ↦ he (Finset.mem_filter.mp he').1
        have hcard : ((insert e T).filter (tau.sameColour sigma)).card =
            (T.filter (tau.sameColour sigma)).card + 1 := by
          rw [Finset.filter_insert]
          simp only [hsame, ↓reduceIte, hefilter, not_false_eq_true, card_insert_of_notMem,
              Nat.add_left_cancel_iff]
        rw [Finset.prod_insert he, ih, tau.edgeFactor_eq_of_sameColour x sigma e,
          if_pos hsame, hcard, pow_succ]
        ring
      · have hcard : ((insert e T).filter (tau.sameColour sigma)).card =
            (T.filter (tau.sameColour sigma)).card := by
          rw [Finset.filter_insert]
          simp only [hsame, ↓reduceIte]
        rw [Finset.prod_insert he, ih, tau.edgeFactor_eq_of_sameColour x sigma e,
          if_neg hsame, one_mul, hcard]
  exact hprod S

lemma childWeight_eq_pow (G : SimpleGraph V) (x : ℝ)
    (sigma : tau.FreeVertex → C) :
    (tau.toPinningData G).weight x sigma =
      x ^ tau.boundaryConflictCount G sigma * x ^ tau.freeConflictCount G sigma := by
  unfold PinningData.weight boundaryConflictCount
  change (∏ u, x ^ tau.boundaryCount G u (sigma u)) *
      (∏ e ∈ (tau.freeGraph G).edgeFinset, PinningData.edgeFactor x sigma e) = _
  rw [Finset.prod_pow_eq_pow_sum, tau.prod_edgeFactor_eq_pow G x sigma]

def pinnedEdge (e : Sym2 V) : Prop :=
  Sym2.lift
    ⟨fun u v ↦ u ∈ tau.domain ∧ v ∈ tau.domain,
      fun u v ↦ by simp only [and_comm]⟩ e

def freeEdge (e : Sym2 V) : Prop :=
  Sym2.lift
    ⟨fun u v ↦ u ∉ tau.domain ∧ v ∉ tau.domain,
      fun u v ↦ by simp only [and_comm]⟩ e

def crossingEdge (e : Sym2 V) : Prop :=
  Sym2.lift
    ⟨fun u v ↦
        (u ∉ tau.domain ∧ v ∈ tau.domain) ∨
          (u ∈ tau.domain ∧ v ∉ tau.domain),
      fun u v ↦ by aesop⟩ e

def fullSameColour (rho : V → C) (e : Sym2 V) : Prop :=
  Sym2.lift
    ⟨fun u v ↦ rho u = rho v, fun u v ↦ by simp only [eq_comm]⟩ e

def pinnedSameColour (e : Sym2 V) : Prop :=
  Sym2.lift
    ⟨fun u v ↦ ∃ hu : u ∈ tau.domain, ∃ hv : v ∈ tau.domain,
        tau.colour ⟨u, hu⟩ = tau.colour ⟨v, hv⟩,
      fun u v ↦ by
        apply propext
        constructor
        · rintro ⟨hu, hv, h⟩
          exact ⟨hv, hu, h.symm⟩
        · rintro ⟨hv, hu, h⟩
          exact ⟨hu, hv, h.symm⟩⟩ e

@[simp] lemma pinnedEdge_mk (u v : V) :
    tau.pinnedEdge s(u, v) ↔ u ∈ tau.domain ∧ v ∈ tau.domain := by rfl

@[simp] lemma freeEdge_mk (u v : V) :
    tau.freeEdge s(u, v) ↔ u ∉ tau.domain ∧ v ∉ tau.domain := by rfl

@[simp] lemma crossingEdge_mk (u v : V) :
    tau.crossingEdge s(u, v) ↔
      (u ∉ tau.domain ∧ v ∈ tau.domain) ∨
        (u ∈ tau.domain ∧ v ∉ tau.domain) := by rfl

@[simp] lemma fullSameColour_mk (rho : V → C) (u v : V) :
    fullSameColour rho s(u, v) ↔ rho u = rho v := by rfl

@[simp] lemma pinnedSameColour_mk (u v : V) :
    tau.pinnedSameColour s(u, v) ↔
      ∃ hu : u ∈ tau.domain, ∃ hv : v ∈ tau.domain,
        tau.colour ⟨u, hu⟩ = tau.colour ⟨v, hv⟩ := by rfl

noncomputable def fullConflictEdges (G : SimpleGraph V) (sigma : tau.FreeVertex → C) :
    Finset (Sym2 V) :=
  G.edgeFinset.filter (fullSameColour (tau.extend sigma))

noncomputable def pinnedConflictEdges (G : SimpleGraph V) : Finset (Sym2 V) :=
  G.edgeFinset.filter tau.pinnedSameColour

noncomputable def crossingConflictEdges (G : SimpleGraph V)
    (sigma : tau.FreeVertex → C) : Finset (Sym2 V) :=
  (tau.fullConflictEdges G sigma).filter tau.crossingEdge

noncomputable def originalFreeConflictEdges (G : SimpleGraph V)
    (sigma : tau.FreeVertex → C) : Finset (Sym2 V) :=
  (tau.fullConflictEdges G sigma).filter tau.freeEdge

noncomputable def boundaryConflictPairs (G : SimpleGraph V)
    (sigma : tau.FreeVertex → C) : Finset (Σ _u : tau.FreeVertex, tau.domain) :=
  Finset.univ.sigma fun u ↦
    (tau.pinnedNeighbours G u).filter (fun v ↦ tau.colour v = sigma u)

lemma card_boundaryConflictPairs (G : SimpleGraph V) (sigma : tau.FreeVertex → C) :
    (tau.boundaryConflictPairs G sigma).card = tau.boundaryConflictCount G sigma := by
  rw [boundaryConflictPairs, Finset.card_sigma]
  simp only [boundaryConflictCount, boundaryCount]

lemma card_boundaryConflictPairs_eq_crossing (G : SimpleGraph V)
    (sigma : tau.FreeVertex → C) :
    (tau.boundaryConflictPairs G sigma).card =
      (tau.crossingConflictEdges G sigma).card := by
  apply Finset.card_bij
      (fun z _ ↦ s((z.1 : V), (z.2 : V)))
  · rintro ⟨u, v⟩ huv
    simp only [boundaryConflictPairs, Finset.mem_sigma, Finset.mem_univ, true_and,
      Finset.mem_filter] at huv
    rcases huv with ⟨hvu, hcolour⟩
    have hadj : G.Adj u.1 v.1 := by
      simpa only [pinnedNeighbours, univ_eq_attach, mem_filter, mem_attach, true_and] using hvu
    have hfree : u.1 ∉ tau.domain := u.2
    have hpinned : v.1 ∈ tau.domain := v.2
    have hsame : tau.extend sigma u.1 = tau.extend sigma v.1 := by
      rw [tau.extend_of_not_mem sigma hfree, tau.extend_of_mem sigma hpinned]
      exact hcolour.symm
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset]
      exact (SimpleGraph.mem_edgeSet G).mpr hadj
    · exact hsame
    · exact Or.inl ⟨hfree, hpinned⟩
  · rintro ⟨u, v⟩ huv ⟨u', v'⟩ huv' heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · cases u with
      | mk u hufree =>
        cases u' with
        | mk u' hu'free =>
          cases v with
          | mk v hvpin =>
            cases v' with
            | mk v' hv'pin =>
              have huu : (⟨u, hufree⟩ : tau.FreeVertex) = ⟨u', hu'free⟩ :=
                Subtype.ext hu
              have hvv : (⟨v, hvpin⟩ : tau.domain) = ⟨v', hv'pin⟩ :=
                Subtype.ext hv
              cases huu
              cases hvv
              rfl
    · have hufree : u.1 ∉ tau.domain := u.2
      have hv'pin : v'.1 ∈ tau.domain := v'.2
      exact False.elim (hufree (hu.symm ▸ hv'pin))
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [crossingConflictEdges, fullConflictEdges, Finset.mem_filter] at he
      rcases he with ⟨⟨hedge, hsame⟩, hcross⟩
      rw [tau.crossingEdge_mk] at hcross
      rw [fullSameColour_mk] at hsame
      have hadj : G.Adj a b := by
        simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hedge
      rcases hcross with ⟨hafree, hbpin⟩ | ⟨hapin, hbfree⟩
      · let u : tau.FreeVertex := ⟨a, hafree⟩
        let v : tau.domain := ⟨b, hbpin⟩
        have hcolour : tau.colour v = sigma u := by
          simpa only [tau.extend_of_mem sigma hbpin,
              tau.extend_of_not_mem sigma hafree] using hsame.symm
        refine ⟨⟨u, v⟩, ?_, rfl⟩
        simp only [boundaryConflictPairs, pinnedNeighbours, univ_eq_attach, mem_sigma, mem_univ,
          mem_filter, mem_attach, hadj, and_self, hcolour, u, v]
      · let u : tau.FreeVertex := ⟨b, hbfree⟩
        let v : tau.domain := ⟨a, hapin⟩
        have hcolour : tau.colour v = sigma u := by
          simpa only [tau.extend_of_mem sigma hapin, tau.extend_of_not_mem sigma hbfree] using hsame
        refine ⟨⟨u, v⟩, ?_, ?_⟩
        · simp only [boundaryConflictPairs, pinnedNeighbours, univ_eq_attach, mem_sigma, mem_univ,
            mem_filter, mem_attach, hadj.symm, and_self, hcolour, u, v]
        · exact Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)

lemma card_originalFreeConflictEdges (G : SimpleGraph V)
    (sigma : tau.FreeVertex → C) :
    (tau.originalFreeConflictEdges G sigma).card = tau.freeConflictCount G sigma := by
  symm
  apply Finset.card_bij
      (fun e _ ↦ (Function.Embedding.subtype (fun x => x ∈ tau.freeSet)).sym2Map e)
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_filter] at he
      rcases he with ⟨hedge, hsame⟩
      have hadjFree : (tau.freeGraph G).Adj u v :=
        (SimpleGraph.mem_edgeSet _).mp ((SimpleGraph.mem_edgeFinset).mp hedge)
      have hadj : G.Adj u.1 v.1 := hadjFree
      have hfull : tau.extend sigma u.1 = tau.extend sigma v.1 := by
        rw [tau.extend_of_not_mem sigma u.2, tau.extend_of_not_mem sigma v.2]
        exact hsame
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [SimpleGraph.mem_edgeFinset]
        exact (SimpleGraph.mem_edgeSet G).mpr hadj
      · exact hfull
      · exact ⟨u.2, v.2⟩
  · intro e he e' he' heq
    exact (Function.Embedding.sym2Map (Function.Embedding.subtype (fun x => x ∈ tau.freeSet))).injective heq
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [originalFreeConflictEdges, fullConflictEdges, Finset.mem_filter] at he
      rcases he with ⟨⟨hedge, hsame⟩, hfree⟩
      rw [tau.freeEdge_mk] at hfree
      rw [fullSameColour_mk] at hsame
      rcases hfree with ⟨hafree, hbfree⟩
      let u : tau.FreeVertex := ⟨a, hafree⟩
      let v : tau.FreeVertex := ⟨b, hbfree⟩
      have hadj : (tau.freeGraph G).Adj u v := by
        exact (SimpleGraph.mem_edgeSet G).mp ((SimpleGraph.mem_edgeFinset).mp hedge)
      have hcolour : sigma u = sigma v := by
        simpa only [tau.extend_of_not_mem sigma hafree,
            tau.extend_of_not_mem sigma hbfree] using hsame
      refine ⟨s(u, v), ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨
        ((SimpleGraph.mem_edgeFinset).mpr ((SimpleGraph.mem_edgeSet _).mpr hadj)), hcolour⟩

lemma pinned_part_eq (G : SimpleGraph V) (sigma : tau.FreeVertex → C) :
    (tau.fullConflictEdges G sigma).filter tau.pinnedEdge = tau.pinnedConflictEdges G := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    by_cases hu : u ∈ tau.domain <;> by_cases hv : v ∈ tau.domain <;>
      simp only [fullConflictEdges, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          fullSameColour_mk, extend, hu, ↓reduceDIte, hv, pinnedEdge_mk, and_self, and_true,
          pinnedConflictEdges, pinnedSameColour_mk, exists_true_left, and_false, IsEmpty.exists_iff,
          exists_const]

lemma conflictEdges_partition (G : SimpleGraph V) (sigma : tau.FreeVertex → C) :
    (tau.fullConflictEdges G sigma).card =
      (tau.pinnedConflictEdges G).card +
        (tau.crossingConflictEdges G sigma).card +
        (tau.originalFreeConflictEdges G sigma).card := by
  let S := tau.fullConflictEdges G sigma
  have hfree :
      (S.filter (fun e ↦ ¬ tau.pinnedEdge e)).filter tau.freeEdge =
        S.filter tau.freeEdge := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      by_cases hu : u ∈ tau.domain <;> by_cases hv : v ∈ tau.domain <;>
        simp only [mem_filter, pinnedEdge_mk, hu, hv, and_self, not_true_eq_false, and_false,
            freeEdge_mk, not_false_eq_true, and_true]
  have hcross :
      (S.filter (fun e ↦ ¬ tau.pinnedEdge e)).filter (fun e ↦ ¬ tau.freeEdge e) =
        S.filter tau.crossingEdge := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      by_cases hu : u ∈ tau.domain <;> by_cases hv : v ∈ tau.domain <;>
        simp only [mem_filter, pinnedEdge_mk, hu, hv, and_self, not_true_eq_false, and_false,
            freeEdge_mk, not_false_eq_true, and_true, crossingEdge_mk, or_self, or_true, or_false]
  have hfirst := Finset.card_filter_add_card_filter_not
    (s := S) (p := tau.pinnedEdge)
  have hsecond := Finset.card_filter_add_card_filter_not
    (s := S.filter (fun e ↦ ¬ tau.pinnedEdge e)) (p := tau.freeEdge)
  rw [hfree, hcross] at hsecond
  rw [← tau.pinned_part_eq G sigma]
  change S.card = (S.filter tau.pinnedEdge).card +
    (S.filter tau.crossingEdge).card + (S.filter tau.freeEdge).card
  omega

noncomputable def fullConflictCount (G : SimpleGraph V)
    (sigma : tau.FreeVertex → C) : ℕ :=
  (tau.fullConflictEdges G sigma).card

noncomputable def pinnedConflictCount (G : SimpleGraph V) : ℕ :=
  (tau.pinnedConflictEdges G).card

lemma fullConflictCount_add (G : SimpleGraph V) (sigma : tau.FreeVertex → C) :
    tau.fullConflictCount G sigma =
      tau.pinnedConflictCount G + tau.boundaryConflictCount G sigma +
        tau.freeConflictCount G sigma := by
  have hpartition := tau.conflictEdges_partition G sigma
  have hboundary : (tau.crossingConflictEdges G sigma).card =
      tau.boundaryConflictCount G sigma := by
    rw [← tau.card_boundaryConflictPairs_eq_crossing G sigma,
      tau.card_boundaryConflictPairs G sigma]
  have hfree : (tau.originalFreeConflictEdges G sigma).card =
      tau.freeConflictCount G sigma := tau.card_originalFreeConflictEdges G sigma
  unfold fullConflictCount pinnedConflictCount
  omega

end PartialColouring

end PottsCI

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts

open Finset PottsCI

attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

lemma card_hardList_of_succ_le (I : PinningData V C) {Δ : ℕ}
    (hdegree : I.DegreeBound Δ) (hcolours : Δ + 1 ≤ Fintype.card C) (u : V) :
    I.graph.degree u + 1 ≤ (I.hardList u).card := by
  have hsplit : (Finset.univ.filter fun c => I.boundaryCount u c = 0).card +
      (Finset.univ.filter fun c => ¬ I.boundaryCount u c = 0).card = Fintype.card C := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hforbidden : (Finset.univ.filter fun c => ¬ I.boundaryCount u c = 0).card ≤
      ∑ c, I.boundaryCount u c := by
    calc
      (Finset.univ.filter fun c => ¬ I.boundaryCount u c = 0).card =
          ∑ c ∈ Finset.univ.filter (fun c => ¬ I.boundaryCount u c = 0), 1 := by
            rw [Finset.card_eq_sum_ones]
      _ ≤ ∑ c ∈ Finset.univ.filter (fun c => ¬ I.boundaryCount u c = 0),
          I.boundaryCount u c := by
            refine Finset.sum_le_sum fun c hc => ?_
            have hcpos := (Finset.mem_filter.mp hc).2
            omega
      _ ≤ ∑ c, I.boundaryCount u c := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
            intro c _ _
            exact Nat.zero_le _
  have htotal := hdegree u
  unfold PinningData.constraintDegree at htotal
  unfold PinningData.hardList
  omega

lemma exists_hardAdmissible_of_succ_le [Nonempty C] (I : PinningData V C) {Δ : ℕ}
    (hdegree : I.DegreeBound Δ) (hcolours : Δ + 1 ≤ Fintype.card C) :
    ∃ sigma : V → C, I.HardAdmissible sigma := by
  obtain ⟨sigma, hproper, hlist⟩ := PinningData.exists_proper_listColoring I.graph I.hardList
    (card_hardList_of_succ_le I hdegree hcolours)
  refine ⟨sigma, hproper, fun u => ?_⟩
  exact (Finset.mem_filter.mp (hlist u)).2

lemma partition_zero_pos_of_succ_le [Nonempty C] (I : PinningData V C) {Δ : ℕ}
    (hdegree : I.DegreeBound Δ) (hcolours : Δ + 1 ≤ Fintype.card C) :
    0 < I.partition 0 := by
  obtain ⟨sigma, hsigma⟩ := exists_hardAdmissible_of_succ_le I hdegree hcolours
  have hweight : I.weight 0 sigma = 1 := by
    rw [I.weight_zero_eq, if_pos hsigma]
  have hle : I.weight 0 sigma ≤ I.partition 0 :=
    Finset.single_le_sum (f := fun eta => I.weight 0 eta)
      (fun eta _ => I.weight_nonneg le_rfl eta) (Finset.mem_univ sigma)
  rw [hweight] at hle
  linarith

lemma partition_pos_of_succ_le [Nonempty C] (I : PinningData V C) {Δ : ℕ} {x : ℝ}
    (hx : 0 ≤ x) (hdegree : I.DegreeBound Δ) (hcolours : Δ + 1 ≤ Fintype.card C) :
    0 < I.partition x := by
  rcases eq_or_lt_of_le hx with hzero | hpos
  · rw [← hzero]
    exact partition_zero_pos_of_succ_le I hdegree hcolours
  · exact I.partition_pos_of_parameter_pos hpos

end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts

open scoped BigOperators
open PottsCI Finset

attribute [local instance] Classical.propDecidable

noncomputable section

variable {V C : Type*} [Fintype V] [Fintype C]

end

end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI PottsCI.Vigoda
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section

variable {K L A : Type*} [Fintype K] [Fintype L]
  [DecidableEq K] [DecidableEq L] [Fintype A]

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts

open PottsCI PottsCI.FinDist PottsCI.Vigoda
attribute [local instance] Classical.propDecidable

noncomputable section

local instance (priority := 2000) (α : Type*) : DecidableEq α := Classical.decEq α

variable {V C : Type*} [Fintype V] [Fintype C]

end

end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace PottsCI
namespace Vigoda

open FinDist

variable {V : Type*} {C : Type*}
variable [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

end Vigoda
end PottsCI

end

section
set_option autoImplicit true

namespace PottsCI

open Finset Filter Topology

variable {S : Type*} [Fintype S]

namespace FinDist

def l1Distance (μ ν : FinDist S) : ℝ := ∑ x, |μ.w x - ν.w x|

@[simp]
lemma l1Distance_self (μ : FinDist S) : l1Distance μ μ = 0 := by
  simp only [l1Distance, sub_self, abs_zero, sum_const_zero]

lemma l1Distance_comm (μ ν : FinDist S) : l1Distance μ ν = l1Distance ν μ := by
  unfold l1Distance
  refine Finset.sum_congr rfl fun x _ => ?_
  exact abs_sub_comm _ _

section FilterLimits

variable {α : Type*} {l : Filter α}

theorem tendsto_l1Distance_of_pointwise (μ : α → FinDist S) (μ₀ : FinDist S)
    (hμ : ∀ x, Tendsto (fun a => (μ a).w x) l (𝓝 (μ₀.w x))) :
    Tendsto (fun a => l1Distance (μ a) μ₀) l (𝓝 0) := by
  have hpoint : ∀ x : S,
      Tendsto (fun a => |(μ a).w x - μ₀.w x|) l (𝓝 0) := by
    intro x
    have hconst : Tendsto (fun _ : α => μ₀.w x) l (𝓝 (μ₀.w x)) :=
      tendsto_const_nhds
    simpa only [sub_self, abs_zero] using ((hμ x).sub hconst).abs
  have hsum := tendsto_finsetSum (Finset.univ : Finset S) fun x _ => hpoint x
  simpa only [l1Distance, sum_const_zero] using hsum

theorem tendsto_l1Distance_of_pointwise_left (μ : α → FinDist S) (μ₀ : FinDist S)
    (hμ : ∀ x, Tendsto (fun a => (μ a).w x) l (𝓝 (μ₀.w x))) :
    Tendsto (fun a => l1Distance μ₀ (μ a)) l (𝓝 0) := by
  have hright := tendsto_l1Distance_of_pointwise μ μ₀ hμ
  have heq : (fun a => l1Distance μ₀ (μ a)) =
      (fun a => l1Distance (μ a) μ₀) := by
    funext a
    exact l1Distance_comm _ _
  rw [heq]
  exact hright

theorem tendsto_W_of_pointwise [DecidableEq S] {d : S → S → ℝ} {B : ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (hd0 : ∀ x, d x x = 0)
    (hB : ∀ x y, d x y ≤ B) (μ : α → FinDist S) (μ₀ : FinDist S)
    (hμ : ∀ x, Tendsto (fun a => (μ a).w x) l (𝓝 (μ₀.w x))) :
    Tendsto (fun a => W d (μ a) μ₀) l (𝓝 0) := by
  have hl1 := tendsto_l1Distance_of_pointwise μ μ₀ hμ
  have hu : Tendsto (fun a => B * l1Distance (μ a) μ₀ / 2) l (𝓝 0) := by
    simpa only [mul_zero, zero_div] using (hl1.const_mul B).div_const 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hu ?_ ?_
  · exact Filter.Eventually.of_forall fun a => W_nonneg hd
  · exact Filter.Eventually.of_forall fun a =>
      W_le_half_l1 hd hd0 hB (μ a) μ₀

theorem tendsto_W_left_of_pointwise [DecidableEq S] {d : S → S → ℝ} {B : ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (hd0 : ∀ x, d x x = 0)
    (hB : ∀ x y, d x y ≤ B) (μ : α → FinDist S) (μ₀ : FinDist S)
    (hμ : ∀ x, Tendsto (fun a => (μ a).w x) l (𝓝 (μ₀.w x))) :
    Tendsto (fun a => W d μ₀ (μ a)) l (𝓝 0) := by
  have hl1 := tendsto_l1Distance_of_pointwise_left μ μ₀ hμ
  have hu : Tendsto (fun a => B * l1Distance μ₀ (μ a) / 2) l (𝓝 0) := by
    simpa only [mul_zero, zero_div] using (hl1.const_mul B).div_const 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hu ?_ ?_
  · exact Filter.Eventually.of_forall fun a => W_nonneg hd
  · exact Filter.Eventually.of_forall fun a =>
      W_le_half_l1 hd hd0 hB μ₀ (μ a)

theorem W_le_of_pointwise_limits [DecidableEq S] [l.NeBot]
    {d : S → S → ℝ} {B C : ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (hd0 : ∀ x, d x x = 0)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hB : ∀ x y, d x y ≤ B)
    (μ ν : α → FinDist S) (μ₀ ν₀ : FinDist S)
    (hμ : ∀ x, Tendsto (fun a => (μ a).w x) l (𝓝 (μ₀.w x)))
    (hν : ∀ x, Tendsto (fun a => (ν a).w x) l (𝓝 (ν₀.w x)))
    (hC : ∀ᶠ a in l, W d (μ a) (ν a) ≤ C) :
    W d μ₀ ν₀ ≤ C := by
  have hleft := tendsto_W_left_of_pointwise hd hd0 hB μ μ₀ hμ
  have hright := tendsto_W_of_pointwise hd hd0 hB ν ν₀ hν
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hleftSmall : ∀ᶠ a in l, W d μ₀ (μ a) < ε / 2 :=
    (tendsto_order.mp hleft).2 (ε / 2) (half_pos hε)
  have hrightSmall : ∀ᶠ a in l, W d (ν a) ν₀ < ε / 2 :=
    (tendsto_order.mp hright).2 (ε / 2) (half_pos hε)
  have hfinal : ∀ᶠ a in l, W d μ₀ ν₀ ≤ C + ε := by
    filter_upwards [hleftSmall, hC, hrightSmall] with a hLa hCa hRa
    have hfirst := W_triangle hd hd hd htri μ₀ (μ a) ν₀
    have hsecond := W_triangle hd hd hd htri (μ a) (ν a) ν₀
    linarith
  exact (Filter.Eventually.exists hfinal).choose_spec

end FilterLimits

end FinDist

end PottsCI

end

section
set_option autoImplicit true

namespace PottsCI

open Finset Filter Topology

attribute [local instance] Classical.propDecidable

variable {V : Type*} {C : Type*}
variable [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

namespace PinningData

abbrev NonnegativeParameter : Type := Set.Ici (0 : ℝ)

def hardParameter : NonnegativeParameter := ⟨0, by simp⟩

@[simp]
lemma coe_hardParameter : (hardParameter : ℝ) = 0 := rfl

variable (I : PinningData V C)

noncomputable def nonnegativeWeight (x : NonnegativeParameter) (σ : V → C) : ℝ :=
  I.weight (x : ℝ) σ

noncomputable def nonnegativePartition (x : NonnegativeParameter) : ℝ :=
  I.partition (x : ℝ)

noncomputable def nonnegativeGibbs [Nonempty C] {Δ : ℕ}
    (hdegree : I.DegreeBound Δ) (hcolours : Δ + 2 ≤ Fintype.card C)
    (x : NonnegativeParameter) : FinDist (V → C) :=
  I.gibbs (x : ℝ) x.property (I.partition_pos x.property hdegree hcolours)

noncomputable def hardGibbs [Nonempty C] {Δ : ℕ}
    (hdegree : I.DegreeBound Δ) (hcolours : Δ + 2 ≤ Fintype.card C) :
    FinDist (V → C) :=
  I.gibbs 0 le_rfl (I.partition_zero_pos hdegree hcolours)

omit [DecidableEq V] [Fintype C] in
lemma continuous_weight (σ : V → C) : Continuous (fun x : ℝ => I.weight x σ) := by
  unfold weight
  apply Continuous.mul
  · continuity
  · apply continuous_finsetProd
    intro e _
    induction e using Sym2.ind with
    | _ u v =>
      change Continuous (fun x : ℝ => if σ u = σ v then x else 1)
      split <;> continuity

lemma continuous_partition : Continuous I.partition := by
  unfold partition
  apply continuous_finsetSum
  intro σ _
  exact I.continuous_weight σ

omit [DecidableEq V] [Fintype C] in

theorem tendsto_nonnegativeWeight_hard (σ : V → C) :
    Tendsto (fun x : NonnegativeParameter => I.nonnegativeWeight x σ)
      (nhds hardParameter) (nhds (I.weight 0 σ)) := by
  exact (I.continuous_weight σ).continuousAt.comp
    continuous_subtype_val.continuousAt

theorem tendsto_nonnegativePartition_hard :
    Tendsto I.nonnegativePartition (nhds hardParameter) (nhds (I.partition 0)) := by
  exact I.continuous_partition.continuousAt.comp continuous_subtype_val.continuousAt

@[simp]
lemma nonnegativeGibbs_apply [Nonempty C] {Δ : ℕ}
    (hdegree : I.DegreeBound Δ) (hcolours : Δ + 2 ≤ Fintype.card C)
    (x : NonnegativeParameter) (σ : V → C) :
    (I.nonnegativeGibbs hdegree hcolours x).w σ =
      I.nonnegativeWeight x σ / I.nonnegativePartition x := rfl

@[simp]
lemma hardGibbs_apply [Nonempty C] {Δ : ℕ}
    (hdegree : I.DegreeBound Δ) (hcolours : Δ + 2 ≤ Fintype.card C)
    (σ : V → C) :
    (I.hardGibbs hdegree hcolours).w σ = I.weight 0 σ / I.partition 0 := rfl

theorem tendsto_nonnegativeGibbs_apply [Nonempty C] {Δ : ℕ}
    (hdegree : I.DegreeBound Δ) (hcolours : Δ + 2 ≤ Fintype.card C)
    (σ : V → C) :
    Tendsto (fun x : NonnegativeParameter => (I.nonnegativeGibbs hdegree hcolours x).w σ)
      (nhds hardParameter) (nhds ((I.hardGibbs hdegree hcolours).w σ)) := by
  have hweight := I.tendsto_nonnegativeWeight_hard σ
  have hpartition := I.tendsto_nonnegativePartition_hard
  convert hweight.div hpartition (I.partition_zero_pos hdegree hcolours).ne' using 1 <;> rfl

theorem hard_W_le_of_positive_parameter_bound [Nonempty C]
    (J : PinningData V C) {Δ : ℕ}
    (hdegreeI : I.DegreeBound Δ) (hdegreeJ : J.DegreeBound Δ)
    (hcolours : Δ + 2 ≤ Fintype.card C)
    {A : Type*} {l : Filter A} [l.NeBot]
    (x : A → NonnegativeParameter)
    (hx : Tendsto x l (nhds hardParameter))
    (hxpos : ∀ᶠ a in l, 0 < (x a : ℝ))
    (hxunit : ∀ᶠ a in l, (x a : ℝ) ≤ 1)
    {d : (V → C) → (V → C) → ℝ} {B K : ℝ}
    (hd : ∀ σ τ, 0 ≤ d σ τ) (hd0 : ∀ σ, d σ σ = 0)
    (htri : ∀ σ τ υ, d σ υ ≤ d σ τ + d τ υ)
    (hB : ∀ σ τ, d σ τ ≤ B)
    (hsoft : ∀ y : NonnegativeParameter, 0 < (y : ℝ) → (y : ℝ) ≤ 1 →
      FinDist.W d (I.nonnegativeGibbs hdegreeI hcolours y)
        (J.nonnegativeGibbs hdegreeJ hcolours y) ≤ K) :
    FinDist.W d (I.hardGibbs hdegreeI hcolours)
      (J.hardGibbs hdegreeJ hcolours) ≤ K := by
  apply FinDist.W_le_of_pointwise_limits (l := l) hd hd0 htri hB
    (fun a => I.nonnegativeGibbs hdegreeI hcolours (x a))
    (fun a => J.nonnegativeGibbs hdegreeJ hcolours (x a))
    (I.hardGibbs hdegreeI hcolours) (J.hardGibbs hdegreeJ hcolours)
  · intro σ
    exact (I.tendsto_nonnegativeGibbs_apply hdegreeI hcolours σ).comp hx
  · intro σ
    exact (J.tendsto_nonnegativeGibbs_apply hdegreeJ hcolours σ).comp hx
  · filter_upwards [hxpos, hxunit] with a hapos haunit
    exact hsoft (x a) hapos haunit

end PinningData

end PottsCI

end

section
set_option autoImplicit true

namespace ZeroFreeness

open scoped BigOperators
open PottsCI PottsCI.FinDist

attribute [local instance] Classical.propDecidable

noncomputable section

variable {V C : Type*} [Fintype V] [Fintype C]

theorem gibbs_one_eq [Nonempty C] (I J : PinningData V C)
    (hI : 0 < I.partition 1) (hJ : 0 < J.partition 1) :
    I.gibbs 1 (by norm_num) hI = J.gibbs 1 (by norm_num) hJ := by
  have hweight (K : PinningData V C) (σ : V → C) : K.weight 1 σ = 1 := by
    unfold PinningData.weight
    simp only [one_pow, Finset.prod_const_one, one_mul]
    apply Finset.prod_eq_one
    intro e he
    induction e using Sym2.ind with
    | _ u v => simp only [PinningData.edgeFactor_mk, ite_self]
  have hpartition (K : PinningData V C) :
      K.partition 1 = Fintype.card (V → C) := by
    simp only [PinningData.partition, hweight, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
        Finset.prod_const, nsmul_eq_mul, Nat.cast_pow, mul_one]
  apply FinDist.ext
  funext σ
  simp only [PinningData.gibbs, hweight, hpartition, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Nat.cast_pow, one_div]

theorem W_ham_gibbs_one [Nonempty C] (I J : PinningData V C)
    (hI : 0 < I.partition 1) (hJ : 0 < J.partition 1) :
    W ham (I.gibbs 1 (by norm_num) hI) (J.gibbs 1 (by norm_num) hJ) = 0 := by
  rw [gibbs_one_eq I J hI hJ]
  exact W_self ham_nonneg ham_self _

open Filter Topology

def hardApproach (n : ℕ) : PinningData.NonnegativeParameter :=
  ⟨1 / ((n : ℝ) + 1), by change 0 ≤ 1 / ((n : ℝ) + 1); positivity⟩

theorem hardApproach_pos (n : ℕ) : 0 < (hardApproach n : ℝ) := by
  change 0 < 1 / ((n : ℝ) + 1)
  positivity

theorem hardApproach_le_one (n : ℕ) : (hardApproach n : ℝ) ≤ 1 := by
  change 1 / ((n : ℝ) + 1) ≤ 1
  apply (div_le_one (by positivity : 0 < (n : ℝ) + 1)).2
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem tendsto_hardApproach :
    Tendsto hardApproach atTop (nhds PinningData.hardParameter) := by
  apply tendsto_subtype_rng.2
  exact tendsto_one_div_add_atTop_nhds_zero_nat

end

end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts

open PottsCI PottsCI.FinDist
attribute [local instance] Classical.propDecidable

noncomputable section

variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty C]

end

end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness

open scoped BigOperators
open PottsCI PottsCI.FinDist PottsCI.Vigoda
attribute [local instance] Classical.propDecidable

noncomputable section

variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]

end

end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts

open PottsCI PottsCI.FinDist
attribute [local instance] Classical.propDecidable

noncomputable section

variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty C]

end

end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.FinDist PottsCI.Vigoda
attribute [local instance] Classical.propDecidable
noncomputable section

variable {V C : Type*} [Fintype V] [Fintype C]

namespace Potts
variable [Nonempty C]

end Potts
end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts

open PottsCI PottsCI.FinDist PottsCI.Vigoda
attribute [local instance] Classical.propDecidable
noncomputable section

variable {O C : Type*} [Fintype O] [Fintype C] [Nonempty C]

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI PottsCI.FinDist
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.PinningFamily
open PottsCI PottsCI.FinDist
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v
variable {C : Type v} [Fintype C] [Nonempty C]

def RootCouplingBound (F : PinningFamily.{u, v} C)
    (Δ : ℕ) (hq : Δ + 1 ≤ Fintype.card C)
    (x : PinningData.NonnegativeParameter) (cost : ℝ) : Prop :=
  ∀ {O : Type u} [Fintype O] (I : PinningData (Option O) C), F.contains I →
    ∀ (hd : I.DegreeBound Δ) (a b : C),
    W ham
      ((optionChildData I a).gibbs x x.property
        (partition_pos_of_succ_le _ x.property (optionChildData_degreeBound I hd a) hq))
      ((optionChildData I b).gibbs x x.property
        (partition_pos_of_succ_le _ x.property (optionChildData_degreeBound I hd b) hq)) ≤ cost

end
end ZeroFreeness.Potts.PinningFamily

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
noncomputable section

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda
attribute [local instance] Classical.propDecidable
variable {V C : Type*} [Fintype V] [Fintype C]

end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance rootAllocationFunctionDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvRootColoursColouringDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV.CanonicalMatching
open PottsCI PottsCI.FinDist
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {I A B : Type*} [Fintype I]
variable [DecidableEq A] [DecidableEq B]

end
end ZeroFreeness.Appendix.CV.CanonicalMatching

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false

namespace CanonicalMatching
variable {I S T : Type*} [Fintype I] [Fintype S] [Fintype T]
variable {mu : FinDist S} {nu : FinDist T}

end CanonicalMatching

variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvCanonicalColouringDecidableEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda RootComponentGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvRegularSupportDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvGlobalRegularFunctionDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvGlobalCouplingColouringDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.FinDist
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

namespace Route

end Route

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
local instance (priority := 2000) cVGeometryDecidableEq (α : Type*) : DecidableEq α := Classical.decEq α
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvRatesColouringDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvIncidenceRatesColouringDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvDiscountSingletonColouringDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type*} [Fintype K] [DecidableEq K]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvFreshAccountConfigDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
noncomputable section

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type*} [Fintype K] [DecidableEq K]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvSingletonRegularDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvRootEventDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvDiscountTotalConfigDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist ZeroFreeness.Potts
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

local instance (priority := 2000) cVBoundaryDecidableEq (α : Type*) : DecidableEq α := Classical.decEq α

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace PottsCI

open Finset

variable {S : Type*} [Fintype S]

namespace FinDist

end FinDist

end PottsCI

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.FinDist ZeroFreeness.Potts
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvSoftEndgameConfigDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV

noncomputable section

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
noncomputable section

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
noncomputable section

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
attribute [local instance] Classical.propDecidable
noncomputable section

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV.CanonicalMatching
open PottsCI PottsCI.FinDist
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {I A B : Type*} [Fintype I]

end
end ZeroFreeness.Appendix.CV.CanonicalMatching

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvPieceSumsDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance cvRegularCostDecEq : DecidableEq (V → C) := Classical.decEq _

namespace CanonicalMatching
end CanonicalMatching

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
local instance cvRootColourChargeDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.FinDist PottsCI.Vigoda
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
local instance cvRootCostConfigDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
local instance cvBaselinePartitionConfigDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
local instance cvCouplingChargeDecEq : DecidableEq (V → C) := Classical.decEq _

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
noncomputable section

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type*} [Fintype K] [DecidableEq K]

variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI PottsCI.FinDist ZeroFreeness.Potts
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty C]
local instance cvRootCIConfigDecEq : DecidableEq (V → C) := Classical.decEq _

variable {O : Type*} [Fintype O]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.BFS
open Finset PottsCI
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V C : Type*} [Fintype V]

def ball (G : SimpleGraph V) (v : V) (r : ℕ) : Finset V :=
  univ.filter fun w => G.Reachable v w ∧ G.dist v w ≤ r

def shell (G : SimpleGraph V) (v : V) (r : ℕ) : Finset V :=
  univ.filter fun w => G.Reachable v w ∧ G.dist v w = r

@[simp] lemma mem_ball {G : SimpleGraph V} {v w : V} {r : ℕ} :
    w ∈ ball G v r ↔ G.Reachable v w ∧ G.dist v w ≤ r := by simp only [ball, mem_filter, mem_univ,
        true_and]

@[simp] lemma mem_shell {G : SimpleGraph V} {v w : V} {r : ℕ} :
    w ∈ shell G v r ↔ G.Reachable v w ∧ G.dist v w = r := by simp only [shell, mem_filter, mem_univ,
        true_and]

lemma center_mem_ball (G : SimpleGraph V) (v : V) (r : ℕ) : v ∈ ball G v r := by
  exact mem_ball.mpr ⟨SimpleGraph.Reachable.refl v, by simp⟩

@[simp] lemma ball_zero (G : SimpleGraph V) (v : V) : ball G v 0 = {v} := by
  ext w
  simp only [mem_ball, Nat.le_zero, mem_singleton]
  constructor
  · rintro ⟨hr, hd⟩
    exact (hr.dist_eq_zero_iff.mp hd).symm
  · rintro rfl
    exact ⟨SimpleGraph.Reachable.refl _, by simp⟩

lemma ball_mono (G : SimpleGraph V) (v : V) {r s : ℕ} (hrs : r ≤ s) :
    ball G v r ⊆ ball G v s := by
  intro w hw
  exact mem_ball.mpr ⟨(mem_ball.mp hw).1, (mem_ball.mp hw).2.trans hrs⟩

lemma ball_succ_eq_union_shell (G : SimpleGraph V) (v : V) (r : ℕ) :
    ball G v (r + 1) = ball G v r ∪ shell G v (r + 1) := by
  ext w
  simp only [mem_ball, mem_union, mem_shell]
  constructor
  · rintro ⟨hr, hd⟩
    by_cases hle : G.dist v w ≤ r
    · exact Or.inl ⟨hr, hle⟩
    · exact Or.inr ⟨hr, by omega⟩
  · rintro (⟨hr, hd⟩ | ⟨hr, hd⟩) <;> exact ⟨hr, by omega⟩

lemma shell_succ_disjoint_ball (G : SimpleGraph V) (v : V) (r : ℕ) :
    Disjoint (shell G v (r + 1)) (ball G v r) := by
  apply disjoint_left.mpr
  intro w hw hb
  have hs := (mem_shell.mp hw).2
  have hd := (mem_ball.mp hb).2
  omega

lemma adjacent_mem_ball_succ {G : SimpleGraph V} {v u w : V} {r : ℕ}
    (hu : u ∈ ball G v r) (huw : G.Adj u w) : w ∈ ball G v (r + 1) := by
  obtain ⟨hr, hd⟩ := mem_ball.mp hu
  refine mem_ball.mpr ⟨hr.trans huw.reachable, ?_⟩
  have ht := huw.reachable.dist_triangle_right v
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr huw] at ht
  omega

theorem no_edge_inside_outside {G : SimpleGraph V} {v u w : V} {r : ℕ}
    (hu : u ∈ ball G v r) (hw : w ∉ ball G v (r + 1)) : ¬ G.Adj u w :=
  fun hadj => hw (adjacent_mem_ball_succ hu hadj)

theorem walk_hits_shell {G : SimpleGraph V} {v u w : V} {r : ℕ} (p : G.Walk u w) :
    u ∈ ball G v r → w ∉ ball G v (r + 1) → ∃ s ∈ p.support, s ∈ shell G v (r + 1) := by
  induction p with
  | nil =>
    intro hi ho
    exact (ho (ball_mono G v (by omega) hi)).elim
  | @cons u z w hadj p ih =>
    intro hi ho
    by_cases hz : z ∈ ball G v r
    · obtain ⟨s, hsp, hss⟩ := ih hz ho
      exact ⟨s, by simp only [SimpleGraph.Walk.support_cons, List.mem_cons, hsp, or_true], hss⟩
    · have hz' := adjacent_mem_ball_succ hi hadj
      rw [ball_succ_eq_union_shell, mem_union] at hz'
      exact ⟨z, by simp, hz'.resolve_left hz⟩

theorem ball_succ_eq_neighbors (G : SimpleGraph V) (v : V) (r : ℕ) :
    ball G v (r + 1) = insert v ((ball G v r).biUnion fun w => G.neighborFinset w) := by
  ext w
  constructor
  · intro hw
    obtain ⟨hr, hd⟩ := mem_ball.mp hw
    obtain ⟨p, hp⟩ := hr.symm.exists_walk_length_eq_dist
    rw [SimpleGraph.dist_comm] at hp
    cases p with
    | nil => simp only [mem_insert, mem_biUnion, mem_ball, SimpleGraph.mem_neighborFinset, true_or]
    | @cons w z v hwz p =>
      have hdist : G.dist v z ≤ r := by
        have hle := SimpleGraph.dist_le p
        rw [SimpleGraph.dist_comm] at hle
        simp only [SimpleGraph.Walk.length_cons] at hp
        omega
      exact mem_insert_of_mem (mem_biUnion.mpr
        ⟨z, mem_ball.mpr ⟨p.reachable.symm, hdist⟩,
            by simpa only [SimpleGraph.mem_neighborFinset] using hwz.symm⟩)
  · intro hw
    rcases mem_insert.mp hw with rfl | hw
    · exact center_mem_ball G _ (r + 1)
    · obtain ⟨z, hz, hzw⟩ := mem_biUnion.mp hw
      exact adjacent_mem_ball_succ hz (by simpa only [SimpleGraph.mem_neighborFinset] using hzw)

theorem ball_card_succ_le (G : SimpleGraph V) (v : V) (r Δ : ℕ)
    (hdeg : ∀ w, G.degree w ≤ Δ) :
    (ball G v (r + 1)).card ≤ 1 + Δ * (ball G v r).card := by
  rw [ball_succ_eq_neighbors]
  calc
    _ ≤ ((ball G v r).biUnion fun w => G.neighborFinset w).card + 1 := card_insert_le _ _
    _ ≤ (∑ w ∈ ball G v r, (G.neighborFinset w).card) + 1 := Nat.add_le_add_right card_biUnion_le _
    _ ≤ (∑ _w ∈ ball G v r, Δ) + 1 := Nat.add_le_add_right
      (sum_le_sum fun w _ => by simpa only [SimpleGraph.card_neighborFinset_eq_degree] using hdeg w) _
    _ = 1 + Δ * (ball G v r).card := by simp only [sum_const, smul_eq_mul, Nat.mul_comm,
        Nat.add_comm, Nat.add_left_cancel_iff]

theorem ball_card_le_geom (G : SimpleGraph V) (v : V) (r Δ : ℕ)
    (hdeg : ∀ w, G.degree w ≤ Δ) :
    (ball G v r).card ≤ ∑ k ∈ range (r + 1), Δ ^ k := by
  induction r with
  | zero => simp only [ball_zero, card_singleton, zero_add, range_one, sum_singleton, pow_zero,
      Std.le_refl]
  | succ r ih =>
    calc
      _ ≤ 1 + Δ * (ball G v r).card := ball_card_succ_le G v r Δ hdeg
      _ ≤ 1 + Δ * ∑ k ∈ range (r + 1), Δ ^ k :=
        Nat.add_le_add_left (Nat.mul_le_mul_left Δ ih) 1
      _ = ∑ k ∈ range (r + 1 + 1), Δ ^ k := by
        rw [sum_range_succ' (fun k => Δ ^ k) (r + 1)]
        simp_rw [pow_succ']
        rw [← mul_sum]
        simp only [pow_zero, Nat.add_comm, Nat.add_left_cancel_iff]

theorem reachable_mem_ball_of_shell_empty (G : SimpleGraph V) (v : V) (r : ℕ)
    (hs : shell G v (r + 1) = ∅) {w : V} (hr : G.Reachable v w) :
    w ∈ ball G v r := by
  by_contra hw
  have ho : w ∉ ball G v (r + 1) := by
    simpa only [ball_succ_eq_union_shell, hs, union_empty, mem_ball, not_and, not_le] using hw
  obtain ⟨p⟩ := hr
  obtain ⟨s, _, hss⟩ := walk_hits_shell p (center_mem_ball G v r) ho
  simp only [hs, notMem_empty] at hss

def shellLabelFrom (G : SimpleGraph V) (v : V) (offset R : ℕ) (w : V) : Option (Fin R) :=
  if h : G.Reachable v w ∧ offset < G.dist v w ∧ G.dist v w ≤ offset + R
  then some ⟨G.dist v w - (offset + 1), by omega⟩ else none

@[simp] theorem shellLabelFrom_eq_some_iff (G : SimpleGraph V) (v w : V)
    (offset R : ℕ) (i : Fin R) :
    shellLabelFrom G v offset R w = some i ↔ w ∈ shell G v (offset + i.val + 1) := by
  unfold shellLabelFrom
  split_ifs with h
  · simp only [Option.some.injEq, Fin.ext_iff, mem_shell]
    exact ⟨fun hi => ⟨h.1, by omega⟩, fun hi => by omega⟩
  · simp only [false_iff, mem_shell]
    rintro ⟨hr, hd⟩
    exact h ⟨hr, by omega, by omega⟩

abbrev Inside (G : SimpleGraph V) (v : V) (r : ℕ) := {w : V // w ∈ ball G v r}
abbrev Shell (G : SimpleGraph V) (v : V) (r : ℕ) := {w : V // w ∈ shell G v (r + 1)}
abbrev Outside (G : SimpleGraph V) (v : V) (r : ℕ) := {w : V // w ∉ ball G v (r + 1)}
abbrev SplitVertex (G : SimpleGraph V) (v : V) (r : ℕ) :=
  ZeroFreeness.Potts.Separator.Vertex (Inside G v r) (Shell G v r) (Outside G v r)

def unsplit (G : SimpleGraph V) (v : V) (r : ℕ) : SplitVertex G v r → V :=
  Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)

def splitPinning (I : PinningData V C) (v : V) (r : ℕ) : PinningData (SplitVertex I.graph v r) C where
  graph := I.graph.comap (unsplit I.graph v r)
  boundaryCount w := I.boundaryCount (unsplit I.graph v r w)

end
end ZeroFreeness.BFS

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.Separator

open PottsCI
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false

variable {V W C R : Type*} [Fintype V] [Fintype W] [Fintype C]

def relabelData (I : PinningData V C) (e : V ≃ W) : PinningData W C where
  graph := I.graph.comap e.symm
  boundaryCount w := I.boundaryCount (e.symm w)

def relabelColouring (e : V ≃ W) : (V → C) ≃ (W → C) where
  toFun σ := σ ∘ e.symm
  invFun τ := τ ∘ e
  left_inv σ := by funext v; simp only [Function.comp_apply, Equiv.symm_apply_apply]
  right_inv τ := by funext w; simp only [Function.comp_apply, Equiv.apply_symm_apply]

section Products
variable [CommSemiring R]

lemma edgeWeight_map (e : V ≃ W) (z : R) (τ : W → C) (p : Sym2 V) :
    edgeWeight z τ (e.toEmbedding.sym2Map p) = edgeWeight z (τ ∘ e) p := by
  induction p using Sym2.ind with
  | _ u v => rfl

theorem pinningProductWeight_relabel (I : PinningData V C) (e : V ≃ W)
    (z : R) (τ : W → C) :
    pinningProductWeight (relabelData I e) z τ = pinningProductWeight I z (τ ∘ e) := by
  unfold pinningProductWeight
  apply congrArg₂ (· * ·)
  · exact Fintype.prod_equiv e.symm _ _ (fun w => by simp only [relabelData, Function.comp_apply,
      Equiv.apply_symm_apply])
  · have hg : (relabelData I e).graph = I.graph.map e.toEmbedding :=
      SimpleGraph.comap_symm I.graph e
    have he : (relabelData I e).graph.edgeFinset =
        I.graph.edgeFinset.map e.toEmbedding.sym2Map := by
      rw [hg]
      convert SimpleGraph.edgeFinset_map e.toEmbedding I.graph using 1
      apply Finset.coe_injective
      simp only [SimpleGraph.coe_edgeFinset]
    rw [he, Finset.prod_map]
    apply Finset.prod_congr rfl
    intro p _
    exact edgeWeight_map e z τ p

omit [CommSemiring R] in
theorem relabelData_constraintDegree (I : PinningData V C) (e : V ≃ W) (w : W) :
    (relabelData I e).constraintDegree w = I.constraintDegree (e.symm w) := by
  unfold PinningData.constraintDegree
  congr 1
  rw [graph_degree_eq_adj_sum, graph_degree_eq_adj_sum]
  exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

omit [CommSemiring R] in
theorem relabelData_degreeBound (I : PinningData V C) (e : V ≃ W)
    {Δ : ℕ} (hdegree : I.DegreeBound Δ) : (relabelData I e).DegreeBound Δ := by
  intro w
  rw [relabelData_constraintDegree]
  exact hdegree _

end Products

variable [CommSemiring R]

def pinningProductPartition (I : PinningData V C) (z : R) : R :=
  ∑ σ : V → C, pinningProductWeight I z σ

theorem pinningProductPartition_relabel (I : PinningData V C) (e : V ≃ W) (z : R) :
    pinningProductPartition (relabelData I e) z = pinningProductPartition I z := by
  unfold pinningProductPartition
  apply Fintype.sum_equiv (relabelColouring (C := C) e).symm
  intro τ
  exact pinningProductWeight_relabel I e z τ

end
end ZeroFreeness.Potts.Separator

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.OptionBFS
open PottsCI Finset Separator
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {O C : Type*} [Fintype O]
local instance (priority := 2000) : DecidableEq (Option O) := Classical.decEq _

abbrev Inside (G : SimpleGraph (Option O)) (k : ℕ) :=
  {o : O // some o ∈ BFS.ball G none k}
abbrev Vertex (G : SimpleGraph (Option O)) (k : ℕ) :=
  Separator.Vertex (Inside G k) (BFS.Shell G none k) (BFS.Outside G none k)

private def unSome (w : Option O) (hw : w ≠ none) : O :=
  match w with
  | none => False.elim (hw rfl)
  | some o => o

omit [Fintype O] in
private lemma some_unSome (w : Option O) (hw : w ≠ none) : some (unSome w hw) = w := by
  cases w with
  | none => exact (hw rfl).elim
  | some o => rfl

lemma shell_ne_none (G : SimpleGraph (Option O)) (k : ℕ) (s : BFS.Shell G none k) :
    s.val ≠ none := by
  intro he
  have hd := (BFS.mem_shell.mp s.property).2
  rw [he, SimpleGraph.dist_self] at hd
  omega

lemma outside_ne_none (G : SimpleGraph (Option O)) (k : ℕ) (o : BFS.Outside G none k) :
    o.val ≠ none := by
  intro he
  apply o.property
  rw [he]
  exact BFS.center_mem_ball G none (k + 1)

def parentValue (G : SimpleGraph (Option O)) (k : ℕ) : Vertex G k → Option O :=
  Sum.elim (fun u => some u.val) (Sum.elim Subtype.val Subtype.val)

def parentEmbedding (G : SimpleGraph (Option O)) (k : ℕ) : Vertex G k → BFS.SplitVertex G none k :=
  Sum.elim (fun u => Sum.inl ⟨some u.val, u.property⟩)
    (Sum.elim (fun s => Sum.inr (Sum.inl s)) (fun o => Sum.inr (Sum.inr o)))

lemma unsplit_parentEmbedding (G : SimpleGraph (Option O)) (k : ℕ) (w : Vertex G k) :
    BFS.unsplit G none k (parentEmbedding G k w) = parentValue G k w := by
  rcases w with u | s | o <;> rfl

private def childJoin (G : SimpleGraph (Option O)) (k : ℕ) : Vertex G k → O :=
  Sum.elim Subtype.val
    (Sum.elim (fun s => unSome s.val (shell_ne_none G k s))
      (fun o => unSome o.val (outside_ne_none G k o)))

def childEquiv (G : SimpleGraph (Option O)) (k : ℕ) : O ≃ Vertex G k where
  toFun o := if hi : some o ∈ BFS.ball G none k then Sum.inl ⟨o, hi⟩
    else if hb : some o ∈ BFS.ball G none (k + 1) then Sum.inr (Sum.inl ⟨some o, by
      rw [BFS.ball_succ_eq_union_shell, mem_union] at hb
      exact hb.resolve_left hi⟩)
    else Sum.inr (Sum.inr ⟨some o, hb⟩)
  invFun := childJoin G k
  left_inv o := by dsimp only; split_ifs <;> rfl
  right_inv w := by
    rcases w with u | s | o
    · simp only [childJoin, Sum.elim_inl, u.property, ↓reduceDIte, Subtype.coe_eta]
    · have hv := some_unSome s.val (shell_ne_none G k s)
      have hi : s.val ∉ BFS.ball G none k :=
        fun hh => disjoint_left.mp (BFS.shell_succ_disjoint_ball G none k) s.property hh
      have hb : s.val ∈ BFS.ball G none (k + 1) := by
        rw [BFS.ball_succ_eq_union_shell, mem_union]
        exact Or.inr s.property
      simp only [childJoin, Sum.elim_inr, Sum.elim_inl, hv, hi, ↓reduceDIte, hb, Subtype.coe_eta]
    · have hv := some_unSome o.val (outside_ne_none G k o)
      have hi : o.val ∉ BFS.ball G none k :=
        fun hh => o.property (BFS.ball_mono G none (by omega) hh)
      simp only [childJoin, Sum.elim_inr, hv, hi, ↓reduceDIte, o.property, Subtype.coe_eta]

lemma some_childEquiv_symm (G : SimpleGraph (Option O)) (k : ℕ) (w : Vertex G k) :
    some ((childEquiv G k).symm w) =
      BFS.unsplit G none k (parentEmbedding G k w) := by
  rcases w with u | s | o
  · rfl
  · exact some_unSome s.val (shell_ne_none G k s)
  · exact some_unSome o.val (outside_ne_none G k o)

@[simp] lemma some_childEquiv_symm_inside (G : SimpleGraph (Option O)) (k : ℕ)
    (u : Inside G k) : some ((childEquiv G k).symm (Sum.inl u)) = some u.val := rfl

@[simp] lemma some_childEquiv_symm_shell (G : SimpleGraph (Option O)) (k : ℕ)
    (s : BFS.Shell G none k) : some ((childEquiv G k).symm (Sum.inr (Sum.inl s))) = s.val :=
  some_unSome s.val (shell_ne_none G k s)

@[simp] lemma some_childEquiv_symm_outside (G : SimpleGraph (Option O)) (k : ℕ)
    (o : BFS.Outside G none k) : some ((childEquiv G k).symm (Sum.inr (Sum.inr o))) = o.val :=
  some_unSome o.val (outside_ne_none G k o)

variable [Fintype C]

def childSplit (I : PinningData (Option O) C) (a : C) (k : ℕ) : PinningData (Vertex I.graph k) C :=
  relabelData (optionChildData I a) (childEquiv I.graph k)

omit [Fintype C] in
lemma childSplit_adj (I : PinningData (Option O) C) (a : C) (k : ℕ)
    (u w : Vertex I.graph k) :
    (childSplit I a k).graph.Adj u w ↔ I.graph.Adj (parentValue I.graph k u) (parentValue I.graph k w) := by
  change I.graph.Adj (some ((childEquiv I.graph k).symm u))
    (some ((childEquiv I.graph k).symm w)) ↔ _
  rw [some_childEquiv_symm, some_childEquiv_symm, unsplit_parentEmbedding, unsplit_parentEmbedding]

omit [Fintype C] in
theorem childSplit_separates (I : PinningData (Option O) C) (a : C) (k : ℕ) :
    Separates (childSplit I a k) := by
  intro u o
  rw [childSplit_adj]
  exact BFS.no_edge_inside_outside u.property o.property

theorem childSplit_degreeBound (I : PinningData (Option O) C) (a : C) (k : ℕ)
    {Δ : ℕ} (hd : I.DegreeBound Δ) : (childSplit I a k).DegreeBound Δ :=
  relabelData_degreeBound (optionChildData I a) (childEquiv I.graph k)
    (optionChildData_degreeBound I hd a)

omit [Fintype C] in
theorem inside_shell_card_le_ball (G : SimpleGraph (Option O)) (k : ℕ) :
    Fintype.card (Inside G k) + Fintype.card (BFS.Shell G none k) ≤
      (BFS.ball G none (k + 1)).card := by
  have hI : Fintype.card (Inside G k) ≤ Fintype.card (BFS.Inside G none k) := by
    apply Fintype.card_le_of_injective
      (fun u : Inside G k => (⟨some u.val, u.property⟩ : BFS.Inside G none k))
    intro u v he
    apply Subtype.ext
    exact Option.some.inj (congrArg Subtype.val he)
  have hI' : Fintype.card (Inside G k) ≤ (BFS.ball G none k).card := by
    simpa only [BFS.Inside, Fintype.card_coe] using hI
  have hS : Fintype.card (BFS.Shell G none k) = (BFS.shell G none (k + 1)).card := by
    simp only [BFS.Shell, Fintype.card_coe]
  rw [hS, BFS.ball_succ_eq_union_shell,
    card_union_of_disjoint (BFS.shell_succ_disjoint_ball G none k).symm]
  exact Nat.add_le_add_right hI' _

theorem inside_shell_card_le_geom (I : PinningData (Option O) C) (k Δ : ℕ)
    (hd : I.DegreeBound Δ) :
    Fintype.card (Inside I.graph k) + Fintype.card (BFS.Shell I.graph none k) ≤
      ∑ j ∈ range (k + 1 + 1), Δ ^ j := by
  apply (inside_shell_card_le_ball I.graph k).trans
  apply BFS.ball_card_le_geom
  intro w
  have hw := hd w
  unfold PinningData.constraintDegree at hw
  omega

omit [Fintype C] in
lemma outside_not_root_adj (G : SimpleGraph (Option O)) (k : ℕ) (o : BFS.Outside G none k) :
    ¬ G.Adj none o.val := by
  intro ha
  exact o.property (BFS.adjacent_mem_ball_succ (BFS.center_mem_ball G none k) ha)

lemma childSplit_boundary_outside (I : PinningData (Option O) C) (a c : C) (k : ℕ)
    (o : BFS.Outside I.graph none k) :
    (childSplit I a k).boundaryCount (Sum.inr (Sum.inr o)) c = I.boundaryCount o.val c := by
  change (optionChildData I a).boundaryCount ((childEquiv I.graph k).symm (Sum.inr (Sum.inr o))) c = _
  rw [optionChildData_count, some_childEquiv_symm_outside]
  simp only [outside_not_root_adj I.graph k o, false_and, ↓reduceIte, add_zero]

theorem childSplit_exterior_eq_parent (I : PinningData (Option O) C) (a : C) (k : ℕ)
    (ξ : BFS.Shell I.graph none k → C) :
    exteriorData (childSplit I a k) ξ = exteriorData (BFS.splitPinning I none k) ξ := by
  have hg : (exteriorData (childSplit I a k) ξ).graph =
      (exteriorData (BFS.splitPinning I none k) ξ).graph := by
    ext u v
    change (childSplit I a k).graph.Adj (Sum.inr (Sum.inr u)) (Sum.inr (Sum.inr v)) ↔
      I.graph.Adj u.val v.val
    rw [childSplit_adj]
    rfl
  have hb : (exteriorData (childSplit I a k) ξ).boundaryCount =
      (exteriorData (BFS.splitPinning I none k) ξ).boundaryCount := by
    funext o c
    change (childSplit I a k).boundaryCount (Sum.inr (Sum.inr o)) c +
        (∑ s : BFS.Shell I.graph none k,
          if (childSplit I a k).graph.Adj (Sum.inr (Sum.inl s)) (Sum.inr (Sum.inr o)) ∧ ξ s = c
            then 1 else 0) =
      I.boundaryCount o.val c +
        ∑ s : BFS.Shell I.graph none k, if I.graph.Adj s.val o.val ∧ ξ s = c then 1 else 0
    rw [childSplit_boundary_outside]
    congr 1
    apply sum_congr rfl
    intro s _
    simp only [childSplit_adj, parentValue, Sum.elim_inl, Sum.elim_inr]
  exact congrArg₂ PinningData.mk hg hb

end
end ZeroFreeness.Potts.OptionBFS

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.OptionBFS
open PottsCI Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {O C : Type*} [Fintype O]
local instance (priority := 2000) : DecidableEq (Option O) := Classical.decEq _

abbrev RootComponent (G : SimpleGraph (Option O)) := {w : Option O // G.Reachable none w}

theorem shell_nonempty_of_component_card_gt_ball (G : SimpleGraph (Option O)) (k : ℕ)
    (hlarge : (BFS.ball G none k).card < Fintype.card (RootComponent G)) :
    Nonempty (BFS.Shell G none k) := by
  have hs : (BFS.shell G none (k + 1)).Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    have hc : Fintype.card (RootComponent G) ≤ Fintype.card (BFS.Inside G none k) := by
      apply Fintype.card_le_of_injective
        (fun w : RootComponent G =>
          (⟨w.val, BFS.reachable_mem_ball_of_shell_empty G none k he w.property⟩ : BFS.Inside G none k))
      intro u v huv
      exact Subtype.ext (congrArg (fun w : BFS.Inside G none k => w.val) huv)
    have hc' : Fintype.card (RootComponent G) ≤ (BFS.ball G none k).card := by
      simpa only [BFS.Inside, Fintype.card_coe] using hc
    omega
  obtain ⟨w, hw⟩ := hs
  exact ⟨⟨w, hw⟩⟩

theorem shell_nonempty_of_component_card_gt_geom [Fintype C]
    (I : PinningData (Option O) C) (Δ L : ℕ) (hd : I.DegreeBound Δ)
    (hlarge : (∑ j ∈ range (L + 1), Δ ^ j) < Fintype.card (RootComponent I.graph))
    (k : ℕ) (hk : k ≤ L) : Nonempty (BFS.Shell I.graph none k) := by
  apply shell_nonempty_of_component_card_gt_ball
  apply lt_of_le_of_lt _ hlarge
  apply (Finset.card_le_card (BFS.ball_mono I.graph none hk)).trans
  apply BFS.ball_card_le_geom
  intro w
  have hw := hd w
  unfold PinningData.constraintDegree at hw
  omega

theorem shell_nonempty_of_component_card_gt_bound [Fintype C]
    (I : PinningData (Option O) C) (Δ L B : ℕ) (hd : I.DegreeBound Δ)
    (hB : (∑ j ∈ range (L + 1), Δ ^ j) ≤ B)
    (hlarge : B < Fintype.card (RootComponent I.graph))
    (k : ℕ) (hk : k ≤ L) : Nonempty (BFS.Shell I.graph none k) :=
  shell_nonempty_of_component_card_gt_geom I Δ L hd (hB.trans_lt hlarge) k hk

theorem child_card_eq_sum (G : SimpleGraph (Option O)) (k : ℕ) :
    Fintype.card O = Fintype.card (Inside G k) +
      Fintype.card (BFS.Shell G none k) + Fintype.card (BFS.Outside G none k) := by
  have h := Fintype.card_congr (childEquiv G k)
  simpa only [Vertex, Separator.Vertex, Fintype.card_sum, Nat.add_assoc] using h

theorem outside_card_lt_parent (G : SimpleGraph (Option O)) (k : ℕ) :
    Fintype.card (BFS.Outside G none k) < Fintype.card (Option O) := by
  have h := child_card_eq_sum G k
  simp only [Fintype.card_option]
  omega

theorem outside_card_lt_child (G : SimpleGraph (Option O)) (k : ℕ)
    (hs : Nonempty (BFS.Shell G none k)) :
    Fintype.card (BFS.Outside G none k) < Fintype.card O := by
  have h := child_card_eq_sum G k
  have hS := Fintype.card_pos_iff.mpr hs
  omega

theorem unpinOutside_card_lt_parent (G : SimpleGraph (Option O)) (k : ℕ)
    (hs : Nonempty (BFS.Shell G none k)) :
    Fintype.card (Option (BFS.Outside G none k)) < Fintype.card (Option O) := by
  have h := outside_card_lt_child G k hs
  simp only [Fintype.card_option]
  omega

end
end ZeroFreeness.Potts.OptionBFS

end

section
set_option autoImplicit true

namespace ZeroFreeness

open Set Metric

noncomputable section

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI
attribute [local instance] Classical.propDecidable
noncomputable section

namespace Potts
variable {V C : Type*} [Fintype V] [Fintype C]

end Potts
end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts

open PottsCI Separator
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false

variable {V C R : Type*} [Fintype V] [Fintype C]

def pinningSameColour (σ : V → C) (e : Sym2 V) : Prop :=
  Sym2.lift ⟨fun u v => σ u = σ v, fun _ _ => propext eq_comm⟩ e

@[simp] lemma pinningSameColour_mk (σ : V → C) (u v : V) :
    pinningSameColour σ s(u, v) ↔ σ u = σ v := Iff.rfl

def pinningExponent (I : PinningData V C) (σ : V → C) : ℕ :=
  (∑ v : V, I.boundaryCount v (σ v)) + (I.graph.edgeFinset.filter (pinningSameColour σ)).card

lemma edgeWeight_eq_ite [CommSemiring R] (z : R) (σ : V → C) (e : Sym2 V) :
    edgeWeight z σ e = if pinningSameColour σ e then z else 1 := by
  induction e using Sym2.ind with
  | _ u v => rfl

theorem pinningProductWeight_eq_pow [CommSemiring R]
    (I : PinningData V C) (z : R) (σ : V → C) :
    pinningProductWeight I z σ = z ^ pinningExponent I σ := by
  unfold pinningProductWeight pinningExponent
  rw [pow_add, Finset.prod_pow_eq_pow_sum]
  congr 1
  simp only [edgeWeight_eq_ite, Finset.prod_ite, Finset.prod_const_one,
    mul_one, Finset.prod_const, Finset.card_eq_sum_ones]

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.Separator

open PottsCI
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false

variable {U S O C : Type*} [Fintype U] [Fintype S] [Fintype O] [Fintype C]

def unpinShellEmbedding (s : S) : Option O ↪ Vertex U S O where
  toFun
    | none => Sum.inr (Sum.inl s)
    | some o => Sum.inr (Sum.inr o)
  inj' := by intro u v he; cases u <;> cases v <;> simp_all

@[simp] lemma unpinShellEmbedding_none (s : S) :
    (unpinShellEmbedding s : Option O ↪ Vertex U S O) none = Sum.inr (Sum.inl s) := rfl

@[simp] lemma unpinShellEmbedding_some (s : S) (o : O) :
    (unpinShellEmbedding s : Option O ↪ Vertex U S O) (some o) = outsideEmbedding o := rfl

def unpinnedExteriorData (I : PinningData (Vertex U S O) C) (ξ : S → C) (s : S) :
    PinningData (Option O) C where
  graph := I.graph.comap (unpinShellEmbedding s)
  boundaryCount w c := I.boundaryCount (unpinShellEmbedding s w) c +
    ∑ t ∈ Finset.univ.erase s,
      if I.graph.Adj (Sum.inr (Sum.inl t)) (unpinShellEmbedding s w) ∧ ξ t = c then 1 else 0

lemma exterior_update_count (I : PinningData (Vertex U S O) C) (ξ : S → C)
    (s : S) (a c : C) (o : O) :
    (exteriorData I (Function.update ξ s a)).boundaryCount o c =
      (unpinnedExteriorData I ξ s).boundaryCount (some o) c +
        if I.graph.Adj (Sum.inr (Sum.inl s)) (outsideEmbedding o) ∧ c = a then 1 else 0 := by
  unfold exteriorData unpinnedExteriorData
  simp only [unpinShellEmbedding_some]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s)]
  have he : (∑ t ∈ Finset.univ.erase s,
      if I.graph.Adj (Sum.inr (Sum.inl t)) (outsideEmbedding o) ∧ Function.update ξ s a t = c
        then 1 else 0) =
      ∑ t ∈ Finset.univ.erase s,
        if I.graph.Adj (Sum.inr (Sum.inl t)) (outsideEmbedding o) ∧ ξ t = c then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [Function.update_of_ne (Finset.mem_erase.mp ht).1]
  rw [he, Function.update_self]
  simp only [eq_comm (a := a) (b := c)]
  rw [← Nat.add_assoc]
  congr 2

theorem optionChildData_unpinnedExterior (I : PinningData (Vertex U S O) C)
    (ξ : S → C) (s : S) (a : C) :
    optionChildData (unpinnedExteriorData I ξ s) a = exteriorData I (Function.update ξ s a) := by
  have hg : (optionChildData (unpinnedExteriorData I ξ s) a).graph =
      (exteriorData I (Function.update ξ s a)).graph := rfl
  have hb : (optionChildData (unpinnedExteriorData I ξ s) a).boundaryCount =
      (exteriorData I (Function.update ξ s a)).boundaryCount := by
    funext o c
    rw [optionChildData_count, exterior_update_count]
    rfl
  exact congrArg₂ PinningData.mk hg hb

lemma unpinnedExterior_boundary_sum (I : PinningData (Vertex U S O) C)
    (ξ : S → C) (s : S) (w : Option O) :
    (∑ c : C, (unpinnedExteriorData I ξ s).boundaryCount w c) =
      (∑ c : C, I.boundaryCount (unpinShellEmbedding s w) c) +
        ∑ t ∈ Finset.univ.erase s,
          if I.graph.Adj (Sum.inr (Sum.inl t)) (unpinShellEmbedding s w) then 1 else 0 := by
  simp only [unpinnedExteriorData, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  by_cases he : I.graph.Adj (Sum.inr (Sum.inl t)) (unpinShellEmbedding s w)
  · simp only [he, true_and, if_true]
    simp only [eq_comm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [he, false_and, if_false, Finset.sum_const_zero]

lemma unpinnedExterior_free_degree_le (I : PinningData (Vertex U S O) C)
    (ξ : S → C) (s : S) (w : Option O) :
    (unpinnedExteriorData I ξ s).graph.degree w +
        (∑ t ∈ Finset.univ.erase s,
          if I.graph.Adj (Sum.inr (Sum.inl t)) (unpinShellEmbedding s w) then 1 else 0) ≤
      I.graph.degree (unpinShellEmbedding s w) := by
  have hs := Finset.sum_erase_add Finset.univ
    (fun t : S => if I.graph.Adj (unpinShellEmbedding s w) (Sum.inr (Sum.inl t)) then 1 else 0)
    (Finset.mem_univ s)
  have he (t : S) :
      (if I.graph.Adj (Sum.inr (Sum.inl t)) (unpinShellEmbedding s w) then 1 else 0) =
      (if I.graph.Adj (unpinShellEmbedding s w) (Sum.inr (Sum.inl t)) then 1 else 0) := by
    rw [I.graph.adj_comm]
  simp only [he, graph_degree_eq_adj_sum, Fintype.sum_sum_type, Fintype.sum_option]
  change (if I.graph.Adj (unpinShellEmbedding s w) (Sum.inr (Sum.inl s)) then 1 else 0) +
      (∑ o : O, if I.graph.Adj (unpinShellEmbedding s w) (outsideEmbedding o) then 1 else 0) +
      (∑ t ∈ Finset.univ.erase s,
        if I.graph.Adj (unpinShellEmbedding s w) (Sum.inr (Sum.inl t)) then 1 else 0) ≤ _
  have hO : (∑ o : O,
      if I.graph.Adj (unpinShellEmbedding s w) (outsideEmbedding o) then 1 else 0) =
      ∑ o : O, if I.graph.Adj (unpinShellEmbedding s w) (Sum.inr (Sum.inr o)) then 1 else 0 := rfl
  omega

theorem unpinnedExterior_constraintDegree_le (I : PinningData (Vertex U S O) C)
    (ξ : S → C) (s : S) (w : Option O) :
    (unpinnedExteriorData I ξ s).constraintDegree w ≤
      I.constraintDegree (unpinShellEmbedding s w) := by
  rw [PinningData.constraintDegree, unpinnedExterior_boundary_sum, PinningData.constraintDegree]
  have hd := unpinnedExterior_free_degree_le I ξ s w
  omega

theorem unpinnedExterior_degreeBound (I : PinningData (Vertex U S O) C)
    {Δ : ℕ} (hdegree : I.DegreeBound Δ) (ξ : S → C) (s : S) :
    (unpinnedExteriorData I ξ s).DegreeBound Δ := by
  intro w
  exact (unpinnedExterior_constraintDegree_le I ξ s w).trans (hdegree _)

end
end ZeroFreeness.Potts.Separator

end

section
set_option autoImplicit true

namespace ZeroFreeness

open Set Metric Complex

noncomputable section

theorem exists_normalized_log_on_ball (f : ℂ → ℂ) {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    (hnz : ∀ z ∈ ball c r, f z ≠ 0) :
    ∃ L : ℂ → ℂ, L c = 0 ∧
      (∀ z ∈ ball c r, HasDerivAt L (deriv f z / f z) z) ∧
      ∀ z ∈ ball c r, exp (L z) = f z / f c := by
  have hc : c ∈ ball c r := mem_ball_self hr
  have hquot : DifferentiableOn ℂ (fun z => deriv f z / f z) (ball c r) :=
    (hf.deriv isOpen_ball).div hf hnz
  obtain ⟨L, hLc, hL⟩ := hquot.isExactOn_ball.with_val_at c 0
  refine ⟨L, hLc, hL, ?_⟩
  have hprod : ∀ z ∈ ball c r,
      HasDerivAt (fun w => f w * exp (-L w)) 0 z := by
    intro z hz
    have hd := (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.mul
      ((hL z hz).neg.cexp)
    convert hd using 1 <;> first | rfl | (field_simp [hnz z hz]; ring)
  intro z hz
  have heq : f z * exp (-L z) = f c * exp (-L c) :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected
      (fun w hw => (hprod w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hprod w hw).deriv) hz hc
  rw [hLc, neg_zero, exp_zero, mul_one, exp_neg, ← div_eq_mul_inv] at heq
  apply (eq_div_iff (hnz c hc)).mpr
  have hmul := (div_eq_iff (exp_ne_zero (L z))).mp heq
  simpa only [mul_comm] using hmul.symm

theorem logs_eq_on_ball_of_exp_eq {c : ℂ} {r : ℝ} (hr : 0 < r)
    (L M : ℂ → ℂ)
    (hL : DifferentiableOn ℂ L (ball c r))
    (hM : DifferentiableOn ℂ M (ball c r))
    (hexp : EqOn (fun z => exp (L z)) (fun z => exp (M z)) (ball c r))
    (hc : L c = M c) : EqOn L M (ball c r) := by
  apply isOpen_ball.eqOn_of_deriv_eq (convex_ball c r).isPreconnected hL hM
  · intro z hz
    have hDL := (hL.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.cexp
    have hDM := (hM.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.cexp
    have heq := hexp.deriv isOpen_ball hz
    rw [hDL.deriv, hDM.deriv] at heq
    have hexpz : exp (L z) = exp (M z) := hexp hz
    rw [hexpz] at heq
    exact mul_left_cancel₀ (exp_ne_zero (M z)) heq
  · exact mem_ball_self hr
  · exact hc

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

theorem exists_update_of_hamCard_eq_one {sigma eta : V → C}
    (h : hamCard sigma eta = 1) :
    ∃ u, eta = Function.update sigma u (eta u) := by
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h
  refine ⟨u, ?_⟩
  funext w
  by_cases hw : w = u
  · subst w
    simp only [Function.update_self]
  · have he : sigma w = eta w := by
      by_contra hn
      have hm : w ∈ Finset.univ.filter (fun t => sigma t ≠ eta t) := by simp only [ne_eq,
          Finset.mem_filter, Finset.mem_univ, hn, not_false_eq_true, and_self]
      rw [hu] at hm
      exact hw (Finset.mem_singleton.mp hm)
    simp only [ne_eq, hw, not_false_eq_true, Function.update_of_ne, he]

section Additive
variable {E : Type*} [SeminormedAddCommGroup E]

theorem norm_sub_le_ham_of_adjacent (f : (V → C) → E) {alpha : ℝ}
    (hstep : ∀ sigma eta, hamCard sigma eta = 1 → ‖f sigma - f eta‖ ≤ alpha)
    (sigma eta : V → C) : ‖f sigma - f eta‖ ≤ alpha * ham sigma eta := by
  have main : ∀ k : ℕ, ∀ sigma eta, hamCard sigma eta = k →
      ‖f sigma - f eta‖ ≤ alpha * k := by
    intro k
    induction k with
    | zero =>
      intro sigma eta he
      have heq := hamCard_eq_zero he
      simp only [heq, sub_self, norm_zero, CharP.cast_eq_zero, mul_zero, Std.le_refl]
    | succ k ih =>
      intro sigma eta he
      obtain ⟨mid, hfirst, hrest⟩ := exists_intermediate he
      calc
        ‖f sigma - f eta‖ = ‖(f sigma - f mid) + (f mid - f eta)‖ := by
          congr 1
          abel
        _ ≤ ‖f sigma - f mid‖ + ‖f mid - f eta‖ := norm_add_le _ _
        _ ≤ alpha + alpha * k := add_le_add (hstep sigma mid hfirst) (ih mid eta hrest)
        _ = alpha * (k + 1 : ℕ) := by push_cast; ring
  exact main (hamCard sigma eta) sigma eta rfl

theorem norm_sub_le_ham_of_coordinates (f : (V → C) → E) {alpha : ℝ}
    (hstep : ∀ sigma u c, ‖f (Function.update sigma u c) - f sigma‖ ≤ alpha)
    (sigma eta : V → C) : ‖f sigma - f eta‖ ≤ alpha * ham sigma eta := by
  apply norm_sub_le_ham_of_adjacent f _ sigma eta
  intro x y hxy
  obtain ⟨u, he⟩ := exists_update_of_hamCard_eq_one hxy
  rw [he, norm_sub_rev]
  exact hstep x u _

end Additive

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.Separator

open PottsCI
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false

variable {U S O C : Type*} [Fintype U] [Fintype S] [Fintype O] [Fintype C]

end
end ZeroFreeness.Potts.Separator

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI
open scoped BigOperators
noncomputable section

namespace Potts
attribute [local instance] Classical.propDecidable
variable {V C : Type*} [Fintype V] [Fintype C]

end Potts
end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.Separator
open PottsCI Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {U S O C R : Type*}

def insideEmbedding : U ⊕ S ↪ Vertex U S O where
  toFun := Sum.elim Sum.inl (fun s => Sum.inr (Sum.inl s))
  inj' := by intro a b h; cases a <;> cases b <;> simp_all

@[simp] lemma insideEmbedding_inl (u : U) :
    (insideEmbedding (Sum.inl u) : Vertex U S O) = Sum.inl u := rfl

@[simp] lemma insideEmbedding_inr (s : S) :
    (insideEmbedding (Sum.inr s) : Vertex U S O) = Sum.inr (Sum.inl s) := rfl

def insideData (I : PinningData (Vertex U S O) C) : PinningData (U ⊕ S) C where
  graph := I.graph.comap insideEmbedding
  boundaryCount u := I.boundaryCount (insideEmbedding u)

variable [Fintype U] [Fintype S] [Fintype O] [Fintype C]

omit [Fintype C] in
lemma insideEdges_eq_filter (I : PinningData (Vertex U S O) C) :
    (insideData I).graph.edgeFinset.map insideEmbedding.sym2Map =
      I.graph.edgeFinset.filter (fun e => ¬ touchesOutside e) := by
  ext e
  constructor
  · intro he
    obtain ⟨f, hf, rfl⟩ := mem_map.mp he
    induction f using Sym2.ind with
    | _ a b =>
      have ha : (insideData I).graph.Adj a b := SimpleGraph.mem_edgeFinset.mp hf
      refine mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ha, ?_⟩
      cases a <;> cases b <;> simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk,
          insideEmbedding_inl, touchesOutside_mk, isOutside, Sum.elim_inl, or_self,
          not_false_eq_true, insideEmbedding_inr, Sum.elim_inr]
  · intro he
    obtain ⟨he, hn⟩ := mem_filter.mp he
    induction e using Sym2.ind with
    | _ a b =>
      have ha : I.graph.Adj a b := SimpleGraph.mem_edgeFinset.mp he
      rcases a with u | s | o <;> rcases b with v | t | p
      all_goals simp_all only [touchesOutside_mk, isOutside, Sum.elim_inl,
        Sum.elim_inr, false_or, or_false, true_or, not_true_eq_false]
      · exact mem_map.mpr ⟨s(Sum.inl u, Sum.inl v), SimpleGraph.mem_edgeFinset.mpr ha, rfl⟩
      · exact mem_map.mpr ⟨s(Sum.inl u, Sum.inr t), SimpleGraph.mem_edgeFinset.mpr ha, rfl⟩
      · exact mem_map.mpr ⟨s(Sum.inr s, Sum.inl v), SimpleGraph.mem_edgeFinset.mpr ha, rfl⟩
      · exact mem_map.mpr ⟨s(Sum.inr s, Sum.inr t), SimpleGraph.mem_edgeFinset.mpr ha, rfl⟩

omit [Fintype C] in
theorem insideWeight_eq_pinningProductWeight [CommSemiring R]
    (I : PinningData (Vertex U S O) C) (z : R) (α : U → C) (ξ : S → C) :
    insideWeight I z α ξ = pinningProductWeight (insideData I) z (Sum.elim α ξ) := by
  have he (e : Sym2 (U ⊕ S)) :
      partialEdgeWeight z (insideColor (O := O) α ξ) (insideEmbedding.sym2Map e) =
        edgeWeight z (Sum.elim α ξ) e := by
    induction e using Sym2.ind with
    | _ a b =>
      cases a <;> cases b <;>
        simp only [insideColor, Function.Embedding.sym2Map_apply, Sym2.map_mk, insideEmbedding_inl,
            partialEdgeWeight_mk, Sum.elim_inl, eq_comm, Option.some.injEq, exists_eq_left,
            edgeWeight_mk, insideEmbedding_inr, Sum.elim_inr]
      all_goals split_ifs <;> simp_all
  unfold insideWeight pinningProductWeight
  rw [← insideEdges_eq_filter, prod_map]
  simp only [he, Fintype.prod_sum_type, insideData, insideEmbedding_inl, insideEmbedding_inr,
    Sum.elim_inl, Sum.elim_inr]

def insideExponent (I : PinningData (Vertex U S O) C) (α : U → C) (ξ : S → C) : ℕ :=
  pinningExponent (insideData I) (Sum.elim α ξ)

theorem insideWeight_eq_pow [CommSemiring R] (I : PinningData (Vertex U S O) C)
    (z : R) (α : U → C) (ξ : S → C) : insideWeight I z α ξ = z ^ insideExponent I α ξ := by
  rw [insideWeight_eq_pinningProductWeight, pinningProductWeight_eq_pow]
  rfl

theorem insideWeight_zero_eq [CommSemiring R] (I : PinningData (Vertex U S O) C)
    (α : U → C) (ξ : S → C) :
    insideWeight I (0 : R) α ξ = if insideExponent I α ξ = 0 then 1 else 0 := by
  rw [insideWeight_eq_pow]
  cases insideExponent I α ξ <;> simp only [pow_zero, ↓reduceIte, ne_eq, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, not_false_eq_true, zero_pow]

end
end ZeroFreeness.Potts.Separator

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts

open PottsCI Separator
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false

variable {O C R : Type*} [Fintype O] [Fintype C]

def optionSeparatorEquiv : Option O ≃ Vertex Empty Unit O where
  toFun
    | none => Sum.inr (Sum.inl ())
    | some o => Sum.inr (Sum.inr o)
  invFun
    | Sum.inl u => u.elim
    | Sum.inr (Sum.inl _) => none
    | Sum.inr (Sum.inr o) => some o
  left_inv w := by cases w <;> rfl
  right_inv w := by rcases w with u | s | o; exact u.elim; cases s; rfl; rfl

def optionSeparatorData (I : PinningData (Option O) C) : PinningData (Vertex Empty Unit O) C :=
  relabelData I optionSeparatorEquiv

theorem optionSeparatorData_separates (I : PinningData (Option O) C) :
    Separates (optionSeparatorData I) := by
  intro u
  exact u.elim

def unitColouringEquiv : (Unit → C) ≃ C where
  toFun ξ := ξ ()
  invFun a := fun _ => a
  left_inv ξ := by funext u; cases u; rfl
  right_inv _ := rfl

lemma optionSeparatorData_exterior (I : PinningData (Option O) C) (ξ : Unit → C) :
    exteriorData (optionSeparatorData I) ξ = optionChildData I (ξ ()) := by
  have hg : (exteriorData (optionSeparatorData I) ξ).graph =
      (optionChildData I (ξ ())).graph := rfl
  have hb : (exteriorData (optionSeparatorData I) ξ).boundaryCount =
      (optionChildData I (ξ ())).boundaryCount := by
    funext o c
    rw [optionChildData_count]
    change I.boundaryCount (some o) c +
      (∑ t : Unit, if I.graph.Adj none (some o) ∧ ξ t = c then 1 else 0) = _
    rw [Fintype.sum_unique]
    simp only [eq_comm (a := ξ ()) (b := c)]
  exact congrArg₂ PinningData.mk hg hb

variable [CommSemiring R]

lemma optionSeparator_insideWeight (I : PinningData (Option O) C) (z : R)
    (α : Empty → C) (ξ : Unit → C) :
    insideWeight (optionSeparatorData I) z α ξ = z ^ I.boundaryCount none (ξ ()) := by
  rw [insideWeight_eq_pinningProductWeight]
  have hu (u : Empty ⊕ Unit) : u = Sum.inr () := by
    rcases u with u | u
    · exact u.elim
    · cases u
      rfl
  have he : (insideData (optionSeparatorData I)).graph.edgeFinset = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, hu u, hu v]
      exact (insideData (optionSeparatorData I)).graph.loopless.irrefl _
  unfold pinningProductWeight
  rw [he, Finset.prod_empty, mul_one, Fintype.prod_sum_type]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fintype.prod_unique]
  rfl

lemma optionSeparator_insidePartition (I : PinningData (Option O) C) (z : R) (ξ : Unit → C) :
    insidePartition (optionSeparatorData I) z ξ = z ^ I.boundaryCount none (ξ ()) := by
  unfold insidePartition
  simp only [optionSeparator_insideWeight]
  simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul]

lemma optionSeparator_exteriorPartition (I : PinningData (Option O) C) (z : R) (ξ : Unit → C) :
    exteriorPartition (optionSeparatorData I) z ξ = pinningProductPartition (optionChildData I (ξ ())) z := by
  unfold exteriorPartition pinningProductPartition
  apply Finset.sum_congr rfl
  intro ζ _
  rw [exteriorWeight_eq_pinningProductWeight _ (optionSeparatorData_separates I),
    optionSeparatorData_exterior]

theorem option_parent_partition (I : PinningData (Option O) C) (z : R) :
    pinningProductPartition I z =
      ∑ a : C, z ^ I.boundaryCount none a * pinningProductPartition (optionChildData I a) z := by
  have hp : pinningProductPartition I z = partition (optionSeparatorData I) z := by
    rw [← pinningProductPartition_relabel I optionSeparatorEquiv]
    unfold pinningProductPartition partition pinningProductWeight weight optionSeparatorData
    congr 2
    exact Subsingleton.elim _ _
  rw [hp, partition_factorization _ (optionSeparatorData_separates I)]
  simp only [optionSeparator_insidePartition, optionSeparator_exteriorPartition]
  convert Fintype.sum_equiv unitColouringEquiv
    (fun ξ : Unit → C => z ^ I.boundaryCount none (ξ ()) *
      pinningProductPartition (optionChildData I (ξ ())) z)
    (fun a : C => z ^ I.boundaryCount none a * pinningProductPartition (optionChildData I a) z)
    (fun _ => rfl) using 1
  congr 2
  exact Subsingleton.elim _ _

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI Separator
noncomputable section
attribute [local instance] Classical.propDecidable

def HasSmallResponseLog (f g : ℂ → ℂ) (x : ℂ) (r alpha : ℝ) : Prop :=
  ∃ L : ℂ → ℂ, L x = 0 ∧ DifferentiableOn ℂ L (Metric.ball x r) ∧
    (∀ z ∈ Metric.ball x r, Complex.exp (L z) = (f z / f x) / (g z / g x)) ∧
    ∀ z ∈ Metric.ball x r, ‖L z‖ ≤ alpha

universe u v

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.OptionBFS
open PottsCI PottsCI.FinDist Separator
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v
variable {O : Type u} {C : Type v} [Fintype O] [Fintype C]
local instance (priority := 2000) : DecidableEq (Option O) := Classical.decEq _

theorem inside_shell_card_le_bound (I : PinningData (Option O) C) {Δ L B : ℕ}
    (hd : I.DegreeBound Δ) (hB : (∑ j ∈ Finset.range (L + 2), Δ ^ j) ≤ B)
    (k : ℕ) (hk : k ≤ L) :
    Fintype.card (Inside I.graph k) + Fintype.card (BFS.Shell I.graph none k) ≤ B := by
  apply (inside_shell_card_le_geom I k Δ hd).trans
  apply le_trans _ hB
  apply Finset.sum_le_sum_of_subset
  exact Finset.range_mono (by omega)

end
end ZeroFreeness.Potts.OptionBFS

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.Separator
open PottsCI PottsCI.FinDist
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
section Generic
variable {V W C : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype C] [DecidableEq C]

lemma real_weight_eq_product (I : PinningData V C) (x : ℝ) (σ : V → C) :
    I.weight x σ = pinningProductWeight I x σ := by
  unfold PinningData.weight pinningProductWeight
  apply congrArg₂ (· * ·)
  · rfl
  · apply Finset.prod_congr (by ext e; simp only [SimpleGraph.mem_edgeFinset])
    intro e _
    induction e using Sym2.ind with
    | _ u v =>
      rw [PinningData.edgeFactor_mk, edgeWeight_mk]
      split_ifs <;> rfl

lemma real_partition_eq_product (I : PinningData V C) (x : ℝ) :
    I.partition x = pinningProductPartition I x := by
  unfold PinningData.partition pinningProductPartition
  apply Finset.sum_congr (by ext σ; simp only [Finset.mem_univ])
  intro σ _
  exact real_weight_eq_product I x σ

theorem weight_relabel (I : PinningData V C) (e : V ≃ W) (x : ℝ) (τ : W → C) :
    (relabelData I e).weight x τ = I.weight x ((relabelColouring e).symm τ) := by
  rw [real_weight_eq_product, real_weight_eq_product]
  exact pinningProductWeight_relabel I e x τ

theorem partition_relabel (I : PinningData V C) (e : V ≃ W) (x : ℝ) :
    (relabelData I e).partition x = I.partition x := by
  rw [real_partition_eq_product, real_partition_eq_product]
  exact pinningProductPartition_relabel I e x

theorem partition_relabel_pos (I : PinningData V C) (e : V ≃ W) (x : ℝ)
    (hZ : 0 < I.partition x) : 0 < (relabelData I e).partition x := by
  rw [partition_relabel]
  exact hZ

theorem gibbs_relabel (I : PinningData V C) (e : V ≃ W) (x : ℝ) (hx : 0 ≤ x)
    (hZ : 0 < I.partition x) (hZ' : 0 < (relabelData I e).partition x) :
    (relabelData I e).gibbs x hx hZ' =
      mapLaw (I.gibbs x hx hZ) (relabelColouring (C := C) e) := by
  apply FinDist.ext
  funext τ
  rw [mapLaw_equiv_w]
  change (relabelData I e).weight x τ / (relabelData I e).partition x =
    I.weight x ((relabelColouring e).symm τ) / I.partition x
  rw [weight_relabel, partition_relabel]

theorem map_gibbs_relabel {T : Type*} [Fintype T]
    (I : PinningData V C) (e : V ≃ W) (x : ℝ) (hx : 0 ≤ x)
    (hZ : 0 < I.partition x) (hZ' : 0 < (relabelData I e).partition x)
    (p : (W → C) → T) :
    mapLaw ((relabelData I e).gibbs x hx hZ') p =
      mapLaw (I.gibbs x hx hZ) (fun σ => p (relabelColouring e σ)) := by
  rw [gibbs_relabel I e x hx hZ hZ', mapLaw_comp]

theorem coordinate_marginal_gibbs_relabel {A : Type*} [Fintype A]
    (I : PinningData V C) (e : V ≃ W) (x : ℝ) (hx : 0 ≤ x)
    (hZ : 0 < I.partition x) (hZ' : 0 < (relabelData I e).partition x)
    (j : A → W) :
    mapLaw ((relabelData I e).gibbs x hx hZ') (fun τ a => τ (j a)) =
      mapLaw (I.gibbs x hx hZ) (fun σ a => σ (e.symm (j a))) := by
  exact map_gibbs_relabel I e x hx hZ hZ' (fun τ a => τ (j a))

end Generic
variable {V C : Type*} [Fintype V] [Fintype C]

theorem shellMarginal_relabel {U S O : Type*} [Fintype U] [Fintype S] [Fintype O]
    (I : PinningData V C) (e : V ≃ Vertex U S O) (x : ℝ) (hx : 0 ≤ x)
    (hZ : 0 < I.partition x) (hZ' : 0 < (relabelData I e).partition x) :
    shellMarginal (relabelData I e) x hx hZ' =
      mapLaw (I.gibbs x hx hZ) (fun σ s => σ (e.symm (Sum.inr (Sum.inl s)))) := by
  exact coordinate_marginal_gibbs_relabel I e x hx hZ hZ' (fun s => Sum.inr (Sum.inl s))

end
end ZeroFreeness.Potts.Separator

end

section
set_option autoImplicit true

namespace ZeroFreeness

open scoped BigOperators
open PottsCI PottsCI.FinDist

noncomputable section

variable {V C ι : Type*} [Fintype V] [DecidableEq C] [DecidableEq ι]

variable [Fintype C] [DecidableEq V]

variable [Fintype ι]

end

end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness.BFS
open Finset PottsCI PottsCI.FinDist
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

def restrictSphere (G : SimpleGraph V) (v : V) (r : ℕ) (σ : V → C) :
    {w : V // w ∈ shell G v r} → C := fun w => σ w.val

def sphereMarginal (μ : FinDist (V → C)) (G : SimpleGraph V) (v : V) (r : ℕ) :
    FinDist ({w : V // w ∈ shell G v r} → C) :=
  mapLaw μ (restrictSphere G v r)

omit [DecidableEq V] [Fintype C] in
lemma ham_restrictSphere (G : SimpleGraph V) (v : V) (offset R : ℕ) (i : Fin R)
    (σ τ : V → C) :
    ham (restrictSphere G v (offset + i.val + 1) σ)
      (restrictSphere G v (offset + i.val + 1) τ) =
      shellHam (shellLabelFrom G v offset R) i σ τ := by
  classical
  unfold ham hamCard
  rw [natCast_card_filter]
  change (∑ w : {w : V // w ∈ shell G v (offset + i.val + 1)},
    if σ w.val ≠ τ w.val then (1 : ℝ) else 0) = _
  trans ∑ w ∈ shell G v (offset + i.val + 1), if σ w ≠ τ w then (1 : ℝ) else 0
  · exact (sum_subtype (p := fun w : V => w ∈ shell G v (offset + i.val + 1))
      (shell G v (offset + i.val + 1)) (fun _ => Iff.rfl)
      (fun w : V => if σ w ≠ τ w then (1 : ℝ) else 0)).symm
  unfold shell shellHam
  rw [sum_filter]
  apply sum_congr rfl
  intro w _
  simp only [shellLabelFrom_eq_some_iff, mem_shell]
  by_cases h : σ w = τ w <;> simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, ite_self,
      not_false_eq_true]

theorem W_sphereMarginal_le (μ ν : FinDist (V → C)) (G : SimpleGraph V)
    (v : V) (offset R : ℕ) (i : Fin R) :
    W ham (sphereMarginal μ G v (offset + i.val + 1))
      (sphereMarginal ν G v (offset + i.val + 1)) ≤
      W (shellHam (shellLabelFrom G v offset R) i) μ ν := by
  calc
    _ ≤ W (fun σ τ => ham (restrictSphere G v (offset + i.val + 1) σ)
        (restrictSphere G v (offset + i.val + 1) τ)) μ ν :=
      W_mapLaw_le _ _ ham ham_nonneg
    _ = _ := by
      congr 1
      funext σ τ
      exact ham_restrictSphere G v offset R i σ τ

theorem exists_low_W_sphereMarginal (μ ν : FinDist (V → C)) (G : SimpleGraph V)
    (v : V) {R : ℕ} (hR : 0 < R) {B : ℝ} (hCI : W ham μ ν ≤ B) :
    ∃ r : ℕ, 2 ≤ r ∧ r ≤ R + 1 ∧
      W ham (sphereMarginal μ G v r) (sphereMarginal ν G v r) ≤ B / R := by
  have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  obtain ⟨i, hi⟩ := exists_low_hamming_shell μ ν (shellLabelFrom G v 1 R) hCI
  refine ⟨1 + i.val + 1, by omega, by omega, ?_⟩
  exact (W_sphereMarginal_le μ ν G v 1 R i).trans (by simpa only [Fintype.card_fin] using hi)

end
end ZeroFreeness.BFS

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI PottsCI.FinDist Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
variable {O C : Type*} [Fintype O] [Fintype C]

def padRoot (a : C) (σ : O → C) : Option O → C := Option.elim' a σ

omit [Fintype C] in
theorem ham_padRoot (a : C) (σ τ : O → C) :
    ham (padRoot a σ) (padRoot a τ) = ham σ τ := by
  unfold ham hamCard
  rw [natCast_card_filter, natCast_card_filter, Fintype.sum_option]
  simp only [padRoot, Option.elim'_none, Option.elim'_some, ne_eq,
    not_true_eq_false, if_false, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp_all

def paddedRootLaw (μ : FinDist (O → C)) (a : C) : FinDist (Option O → C) :=
  mapLaw μ (padRoot a)

theorem W_paddedRootLaw_le (μ ν : FinDist (O → C)) (a : C) :
    W ham (paddedRootLaw μ a) (paddedRootLaw ν a) ≤ W ham μ ν := by
  have ht := W_mapLaw_le (μ := μ) (ν := ν) (padRoot a) (padRoot a) ham ham_nonneg
  simpa only [ham_padRoot, paddedRootLaw] using ht

theorem exists_low_root_sphere (I : PinningData (Option O) C)
    (μ ν : FinDist (O → C)) (a : C) {R : ℕ} (hR : 0 < R)
    {B : ℝ} (hCI : W ham μ ν ≤ B) :
    ∃ r : ℕ, 2 ≤ r ∧ r ≤ R + 1 ∧
      W ham (BFS.sphereMarginal (paddedRootLaw μ a) I.graph none r)
        (BFS.sphereMarginal (paddedRootLaw ν a) I.graph none r) ≤ B / R :=
  BFS.exists_low_W_sphereMarginal _ _ I.graph none hR ((W_paddedRootLaw_le μ ν a).trans hCI)

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace PottsCI.FinDist
noncomputable section

def reenumerate {A : Type*} {i : Fintype A} [j : Fintype A]
    (μ : @FinDist A i) : @FinDist A j where
  w := @FinDist.w A i μ
  nonneg := @FinDist.nonneg A i μ
  sum_one := by
    have he : i = j := Subsingleton.elim _ _
    cases he
    exact @FinDist.sum_one A i μ

@[simp] theorem reenumerate_w {A : Type*} {i : Fintype A} [j : Fintype A]
    (μ : @FinDist A i) (a : A) : (reenumerate μ).w a = @FinDist.w A i μ a := rfl

@[simp] theorem reenumerate_same {A : Type*} [i : Fintype A]
    (μ : FinDist A) : reenumerate μ = μ := by
  apply FinDist.ext
  rfl

theorem W_reenumerate {A : Type*} {i : Fintype A} [j : Fintype A]
    (μ ν : @FinDist A i) (d : A → A → ℝ) :
    W d (reenumerate μ) (reenumerate ν) = @W A A i i d μ ν := by
  have he : i = j := Subsingleton.elim _ _
  cases he
  rw [reenumerate_same, reenumerate_same]

theorem reenumerate_mapLaw {A B : Type*} [Fintype A]
    {i : Fintype B} [j : Fintype B] (μ : FinDist A) (f : A → B) :
    reenumerate (@ZeroFreeness.mapLaw A B _ i μ f) = ZeroFreeness.mapLaw μ f := by
  have he : i = j := Subsingleton.elim _ _
  cases he
  exact reenumerate_same _

end
end PottsCI.FinDist

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.OptionBFS
open PottsCI PottsCI.FinDist Separator
attribute [local instance] Classical.propDecidable
noncomputable section
variable {O C : Type*} [Fintype O] [Fintype C]
local instance (priority := 2000) optionBFSMarginalInsideFintype
    (G : SimpleGraph (Option O)) (k : ℕ) : Fintype (Inside G k) :=
  @Subtype.fintype O (fun o => some o ∈ BFS.ball G none k)
    (fun o => @Finset.decidableMem (Option O) (Classical.decEq _) (some o) (BFS.ball G none k))
    inferInstance
local instance (priority := 2000) optionBFSMarginalOutsideFintype
    (G : SimpleGraph (Option O)) (k : ℕ) : Fintype (BFS.Outside G none k) :=
  @Subtype.fintype (Option O) (fun w => w ∉ BFS.ball G none (k + 1))
    (fun w => @instDecidableNot (w ∈ BFS.ball G none (k + 1))
      (@Finset.decidableMem (Option O) (Classical.decEq _) w (BFS.ball G none (k + 1))))
    inferInstance
local instance (priority := 2000) optionBFSMarginalInsideEq (G : SimpleGraph (Option O)) (k : ℕ) :
    DecidableEq (Inside G k) := Classical.decEq _
local instance (priority := 2000) optionBFSMarginalShellEq (G : SimpleGraph (Option O)) (k : ℕ) :
    DecidableEq (BFS.Shell G none k) := Classical.decEq _
local instance (priority := 2000) optionBFSMarginalOutsideEq (G : SimpleGraph (Option O)) (k : ℕ) :
    DecidableEq (BFS.Outside G none k) := Classical.decEq _

theorem childSplit_shellMarginal_eq_sphere
    (I : PinningData (Option O) C) (a padding : C) (k : ℕ)
    (x : ℝ) (hx : 0 ≤ x)
    (hZ : 0 < (optionChildData I a).partition x)
    (hZ' : 0 < (childSplit I a k).partition x) :
    Separator.shellMarginal (childSplit I a k) x hx hZ' =
      reenumerate (BFS.sphereMarginal
        (paddedRootLaw ((optionChildData I a).gibbs x hx hZ) padding)
        I.graph none (k + 1)) := by
  unfold childSplit at hZ' ⊢
  rw [shellMarginal_relabel (optionChildData I a) (childEquiv I.graph k) x hx hZ hZ']
  unfold BFS.sphereMarginal paddedRootLaw
  rw [reenumerate_mapLaw, mapLaw_comp]
  congr 1
  funext σ s
  change σ ((childEquiv I.graph k).symm (Sum.inr (Sum.inl s))) = padRoot padding σ s.val
  rw [← some_childEquiv_symm_shell I.graph k s]
  rfl

def childGibbsShellLaw (I : PinningData (Option O) C) (a : C) (k : ℕ)
    (x : ℝ) (hx : 0 ≤ x) (hZ : 0 < (optionChildData I a).partition x) :
    FinDist (BFS.Shell I.graph none k → C) :=
  Separator.shellMarginal (childSplit I a k) x hx
    (partition_relabel_pos (optionChildData I a) (childEquiv I.graph k) x hZ)

theorem childGibbsShellLaw_eq_sphere
    (I : PinningData (Option O) C) (a padding : C) (k : ℕ)
    (x : ℝ) (hx : 0 ≤ x) (hZ : 0 < (optionChildData I a).partition x) :
    childGibbsShellLaw I a k x hx hZ =
      reenumerate (BFS.sphereMarginal
        (paddedRootLaw ((optionChildData I a).gibbs x hx hZ) padding)
        I.graph none (k + 1)) :=
  childSplit_shellMarginal_eq_sphere I a padding k x hx hZ _

theorem exists_low_childGibbsShellLaw_of_ci
    (I : PinningData (Option O) C) (a b : C) (x : ℝ) (hx : 0 ≤ x)
    (hZa : 0 < (optionChildData I a).partition x)
    (hZb : 0 < (optionChildData I b).partition x)
    {R : ℕ} (hR : 0 < R) {B : ℝ}
    (hCI : W ham ((optionChildData I a).gibbs x hx hZa)
      ((optionChildData I b).gibbs x hx hZb) ≤ B) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ R ∧
      W ham (childGibbsShellLaw I a k x hx hZa)
        (childGibbsShellLaw I b k x hx hZb) ≤ B / R := by
  obtain ⟨r, hr2, hrR, hr⟩ := exists_low_root_sphere I _ _ a hR hCI
  cases r with
  | zero => omega
  | succ k =>
    refine ⟨k, by omega, by omega, ?_⟩
    rw [childGibbsShellLaw_eq_sphere I a a, childGibbsShellLaw_eq_sphere I b a, W_reenumerate]
    exact hr

end
end ZeroFreeness.Potts.OptionBFS

end

section
set_option autoImplicit true

namespace ZeroFreeness

open scoped BigOperators
open PottsCI PottsCI.FinDist

noncomputable section

variable {S : Type*} [Fintype S]

def centeredAverageLogRatio (μ ν : FinDist S) (h η η' : S → ℂ) (anchor : S) : ℂ :=
  Complex.log (expectComplex μ (fun x => Complex.exp (h x - h anchor + η x))) -
    Complex.log (expectComplex ν (fun x => Complex.exp (h x - h anchor + η' x)))

theorem expectComplex_exp_center (μ : FinDist S) (h η : S → ℂ) (a : ℂ) :
    expectComplex μ (fun x => Complex.exp (h x + η x)) =
      Complex.exp a * expectComplex μ (fun x => Complex.exp (h x - a + η x)) := by
  have hc := complexAverage_exp_add_const μ.w (fun x => h x - a + η x) a
  change complexAverage μ.w (fun x => Complex.exp (h x + η x)) =
    Complex.exp a * complexAverage μ.w (fun x => Complex.exp (h x - a + η x))
  convert hc using 1
  congr 1
  funext x
  congr 1
  ring

theorem paper_complex_average_with_anchor (μ ν : FinDist S)
    (h η η' : S → ℂ) (d : S → S → ℝ) {A δ : ℝ}
    (hA : 0 ≤ A) (hδ : δ ∈ Set.Icc 0 (1 / 8 : ℝ))
    (hlip : ∀ x y, ‖h x - h y‖ ≤ A * d x y)
    (hosc : ∀ x y, ‖h x - h y‖ ≤ (1 / 8 : ℝ))
    (hη : ∀ x, ‖η x‖ ≤ δ) (hη' : ∀ x, ‖η' x‖ ≤ δ) (anchor : S) :
    expectComplex μ (fun x => Complex.exp (h x + η x)) ≠ 0 ∧
    expectComplex ν (fun x => Complex.exp (h x + η' x)) ≠ 0 ∧
    Complex.exp (centeredAverageLogRatio μ ν h η η' anchor) =
      expectComplex μ (fun x => Complex.exp (h x + η x)) /
        expectComplex ν (fun x => Complex.exp (h x + η' x)) ∧
    ‖centeredAverageLogRatio μ ν h η η' anchor‖ ≤ 2 * A * W d μ ν + 4 * δ := by
  have hu : ∀ x, ‖h x - h anchor + η x‖ ≤ (1 / 4 : ℝ) := by
    intro x
    have h := norm_add_le (h x - h anchor) (η x)
    have hh := hosc x anchor
    have he := hη x
    have hd := hδ.2
    linarith
  have hv : ∀ x, ‖h x - h anchor + η' x‖ ≤ (1 / 4 : ℝ) := by
    intro x
    have h := norm_add_le (h x - h anchor) (η' x)
    have hh := hosc x anchor
    have he := hη' x
    have hd := hδ.2
    linarith
  have hμ : expectComplex μ (fun x => Complex.exp (h x - h anchor + η x)) ≠ 0 :=
    complexAverage_exp_ne_zero μ.w μ.nonneg μ.sum_one _ hu
  have hν : expectComplex ν (fun x => Complex.exp (h x - h anchor + η' x)) ≠ 0 :=
    complexAverage_exp_ne_zero ν.w ν.nonneg ν.sum_one _ hv
  have hcμ := expectComplex_exp_center μ h η (h anchor)
  have hcν := expectComplex_exp_center ν h η' (h anchor)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcμ]
    exact mul_ne_zero (Complex.exp_ne_zero _) hμ
  · rw [hcν]
    exact mul_ne_zero (Complex.exp_ne_zero _) hν
  · rw [centeredAverageLogRatio, Complex.exp_sub, Complex.exp_log hμ, Complex.exp_log hν]
    rw [hcμ, hcν, mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
  · apply complex_average_comparison_W (μ := μ) (ν := ν)
      (fun x => h x - h anchor) η (fun x => h x - h anchor) η' d hA δ hδ.2
      (fun x => hosc x anchor) (fun x => hosc x anchor) hη hη'
    intro x y
    have heq : (h x - h anchor) - (h y - h anchor) = h x - h y := by ring
    rw [heq]
    exact hlip x y

end

end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.FinDist
noncomputable section
variable {S : Type*} [Fintype S]

def analyticCenteredLog (μ ν : FinDist S) (h η θ : S → ℂ → ℂ)
    (anchor : S) (z : ℂ) : ℂ :=
  centeredAverageLogRatio μ ν (fun i => h i z) (fun i => η i z) (fun i => θ i z) anchor

theorem analyticCenteredLog_differentiable (μ ν : FinDist S)
    (h η θ : S → ℂ → ℂ) (anchor : S) (D : Set ℂ)
    (hh : ∀ i, DifferentiableOn ℂ (h i) D)
    (hη : ∀ i, DifferentiableOn ℂ (η i) D)
    (hθ : ∀ i, DifferentiableOn ℂ (θ i) D)
    (hosc : ∀ z ∈ D, ∀ i j, ‖h i z - h j z‖ ≤ (1 / 8 : ℝ))
    (hbη : ∀ z ∈ D, ∀ i, ‖η i z‖ ≤ (1 / 8 : ℝ))
    (hbθ : ∀ z ∈ D, ∀ i, ‖θ i z‖ ≤ (1 / 8 : ℝ)) :
    DifferentiableOn ℂ (analyticCenteredLog μ ν h η θ anchor) D := by
  have ha (e : S → ℂ → ℂ) (he : ∀ i, DifferentiableOn ℂ (e i) D)
      (hb : ∀ z ∈ D, ∀ i, ‖e i z‖ ≤ (1 / 8 : ℝ)) (π : FinDist S) :
      DifferentiableOn ℂ (fun z => Complex.log
        (expectComplex π (fun i => Complex.exp (h i z - h anchor z + e i z)))) D := by
    apply differentiableOn_log_complexAverage_exp π.w π.nonneg π.sum_one
    · intro i
      exact ((hh i).sub (hh anchor)).add (he i)
    · intro z hz i
      have ht := norm_add_le (h i z - h anchor z) (e i z)
      have ho := hosc z hz i anchor
      have hb' := hb z hz i
      linarith
  exact (ha η hη hbη μ).sub (ha θ hθ hbθ ν)

theorem analyticCenteredLog_zero (μ ν : FinDist S) (h η θ : S → ℂ → ℂ)
    (anchor : S) (x : ℂ) (hh : ∀ i, h i x = 0) (hη : ∀ i, η i x = 0)
    (hθ : ∀ i, θ i x = 0) : analyticCenteredLog μ ν h η θ anchor x = 0 := by
  simp only [analyticCenteredLog, centeredAverageLogRatio, hh, hη, hθ,
    sub_self, add_zero]
  change Complex.log (complexAverage μ.w (fun _ => Complex.exp (0 : ℂ))) -
    Complex.log (complexAverage ν.w (fun _ => Complex.exp (0 : ℂ))) = 0
  rw [log_complexAverage_exp_zero μ.w μ.sum_one,
    log_complexAverage_exp_zero ν.w ν.sum_one, sub_self]

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.FinDist
noncomputable section
variable {S : Type*} [Fintype S]

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
noncomputable section

def principalResponseLog (f : ℂ → ℂ) (x z : ℂ) : ℂ := Complex.log (f z / f x)

theorem principalResponseLog_control (f : ℂ → ℂ) {x : ℂ} {r alpha : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball x r)) (hx : f x ≠ 0)
    (hbound : ∀ z ∈ Metric.ball x r,
      ‖f z / f x - 1‖ ≤ min (1 / 2 : ℝ) (alpha / 12)) :
    principalResponseLog f x x = 0 ∧
      DifferentiableOn ℂ (principalResponseLog f x) (Metric.ball x r) ∧
      (∀ z ∈ Metric.ball x r, Complex.exp (principalResponseLog f x z) = f z / f x) ∧
      ∀ z ∈ Metric.ball x r, ‖principalResponseLog f x z‖ ≤ alpha / 8 := by
  have hhalf (z : ℂ) (hz : z ∈ Metric.ball x r) :
      ‖f z / f x - 1‖ ≤ (1 / 2 : ℝ) := (hbound z hz).trans (min_le_left _ _)
  have hslit (z : ℂ) (hz : z ∈ Metric.ball x r) : f z / f x ∈ Complex.slitPlane := by
    have hs := Complex.mem_slitPlane_of_norm_lt_one ((hhalf z hz).trans_lt (by norm_num))
    simpa only [add_sub_cancel] using hs
  refine ⟨by simp only [principalResponseLog, ne_eq, hx, not_false_eq_true, div_self,
      Complex.log_one], ?_, ?_, ?_⟩
  · exact (hf.div_const _).clog hslit
  · intro z hz
    exact Complex.exp_log (Complex.slitPlane_ne_zero (hslit z hz))
  · intro z hz
    have hb := Complex.norm_log_one_add_half_le_self (hhalf z hz)
    simp only [add_sub_cancel] at hb
    have ha := (hbound z hz).trans (min_le_right _ _)
    change ‖Complex.log (f z / f x)‖ ≤ _
    linarith

namespace Potts.Separator
open PottsCI
attribute [local instance] Classical.propDecidable

end Potts.Separator
end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.Separator
open PottsCI PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
variable {U S O C : Type*} [Fintype U] [Fintype S] [Fintype O] [Fintype C] [Nonempty C]

end
end ZeroFreeness.Potts.Separator

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
section Generic
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
local instance hardCountConfigDecEq : DecidableEq (V → C) := Classical.decEq _

end Generic

variable {V C : Type*} [Fintype V] [Fintype C]

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {O C : Type*} [Fintype O] [Fintype C]

namespace Separator
variable {U S : Type*} [Fintype U] [Fintype S]

end Separator
end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section

section Configurations
variable {V C P : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [Fintype P]

end Configurations
end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.Separator
open PottsCI
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {U S O C : Type*} [Fintype U] [Fintype S] [Fintype O] [Fintype C]

end
end ZeroFreeness.Potts.Separator

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.Separator
open PottsCI PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
variable {U S O C : Type*} [Fintype U] [Fintype S] [Fintype O] [Fintype C]

end
end ZeroFreeness.Potts.Separator

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.Separator
open PottsCI
attribute [local instance] Classical.propDecidable
noncomputable section
variable {U S O C : Type*} [Fintype U] [Fintype S] [Fintype O] [Fintype C]

end
end ZeroFreeness.Potts.Separator

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI PottsCI.FinDist
noncomputable section
variable {S : Type*} [Fintype S]

end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.Separator
open PottsCI PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
variable {U S O C : Type*} [Fintype U] [Fintype S] [Fintype O] [Fintype C] [Nonempty C]

end
end ZeroFreeness.Potts.Separator

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
noncomputable section

theorem exists_geometric_transfer_scales (Delta : ℕ) (cost : ℝ) :
    ∃ L B : ℕ, 0 < L ∧ 64 * cost ≤ (L : ℝ) ∧
      (∑ j ∈ Finset.range (L + 2), Delta ^ j) ≤ B ∧
      ∃ alpha : ℝ, 0 < alpha ∧ alpha ≤ (1 / 16 : ℝ) ∧
        alpha * (B : ℝ) ≤ 1 / 16 := by
  obtain ⟨L, hL⟩ := exists_nat_gt (64 * max cost 1)
  have hmax : (1 : ℝ) ≤ max cost 1 := le_max_right _ _
  have hLpos : 0 < L := by exact_mod_cast (show (0 : ℝ) < L by linarith)
  let B : ℕ := ∑ j ∈ Finset.range (L + 2), Delta ^ j
  let alpha : ℝ := 1 / (32 * ((B : ℝ) + 1))
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have ha : 0 < alpha := by dsimp [alpha]; positivity
  have he : alpha * (32 * ((B : ℝ) + 1)) = 1 := by
    dsimp [alpha]
    exact div_mul_cancel₀ 1 (by positivity)
  refine ⟨L, B, hLpos, ?_, le_rfl, alpha, ha, ?_, ?_⟩
  · have hc := le_max_left cost 1
    linarith
  · linarith [mul_nonneg ha.le hB]
  · linarith

theorem positive_shell_budget_closes {L : ℕ} {cost alpha W delta : ℝ}
    (hL : 0 < L) (hcost : 64 * cost ≤ (L : ℝ)) (ha : 0 ≤ alpha)
    (hW : W ≤ cost / L) (hd : delta ≤ alpha / 8) :
    2 * alpha * W + 4 * delta ≤ alpha := by
  have hp : (0 : ℝ) < L := by exact_mod_cast hL
  have hc : cost / L ≤ (1 / 64 : ℝ) := by
    apply (div_le_iff₀ hp).mpr
    linarith
  have hbound := mul_le_mul_of_nonneg_left (hW.trans hc) (show 0 ≤ 2 * alpha by positivity)
  linarith

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.Component
open Finset PottsCI ZeroFreeness.Potts.Separator
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (priority := 3000) (A : Type*) : DecidableEq A := Classical.decEq A
variable {U O V C R : Type*}

def leftEmbedding : U ↪ U ⊕ O where
  toFun := Sum.inl
  inj' := Sum.inl_injective

def rightEmbedding : O ↪ U ⊕ O where
  toFun := Sum.inr
  inj' := Sum.inr_injective

def leftData (I : PinningData (U ⊕ O) C) : PinningData U C where
  graph := I.graph.comap leftEmbedding
  boundaryCount u := I.boundaryCount (Sum.inl u)

def rightData (I : PinningData (U ⊕ O) C) : PinningData O C where
  graph := I.graph.comap rightEmbedding
  boundaryCount o := I.boundaryCount (Sum.inr o)

def Separated (I : PinningData (U ⊕ O) C) : Prop :=
  ∀ u o, ¬ I.graph.Adj (Sum.inl u) (Sum.inr o)

section SumSplit
variable [Fintype U] [Fintype O]

variable [CommSemiring R]

def colouringEquiv : ((U ⊕ O) → C) ≃ (U → C) × (O → C) where
  toFun σ := (fun u => σ (Sum.inl u), fun o => σ (Sum.inr o))
  invFun p := Sum.elim p.1 p.2
  left_inv σ := by funext v; cases v <;> rfl
  right_inv p := by cases p; rfl

variable [Fintype C]

end SumSplit

def restrictData (I : PinningData V C) (p : V → Prop) : PinningData {v // p v} C where
  graph := I.graph.comap Subtype.val
  boundaryCount v := I.boundaryCount v.val

def cutEquiv (p : V → Prop) : V ≃ {v // p v} ⊕ {v // ¬ p v} where
  toFun v := if h : p v then Sum.inl ⟨v, h⟩ else Sum.inr ⟨v, h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv v := by dsimp only; split_ifs <;> rfl
  right_inv v := by rcases v with ⟨v, h⟩ | ⟨v, h⟩ <;> simp only [Sum.elim_inl, h, ↓reduceDIte,
      Sum.elim_inr]

section Cut
variable [Fintype V] [Fintype C]

theorem restrictData_degreeBound (I : PinningData V C) (p : V → Prop)
    (hclosed : ∀ u, p u → ∀ w, I.graph.Adj u w → p w)
    {Δ : ℕ} (hd : I.DegreeBound Δ) : (restrictData I p).DegreeBound Δ := by
  intro u
  have hg : (restrictData I p).graph.degree u = I.graph.degree u.val := by
    apply SimpleGraph.degree_induce_of_neighborSet_subset
    intro w hw
    exact hclosed u.val u.property w hw
  change (restrictData I p).graph.degree u + (∑ c : C, I.boundaryCount u.val c) ≤ Δ
  rw [hg]
  exact hd u.val

end Cut

abbrev RootComponent (G : SimpleGraph V) (v : V) := {w : V // G.Reachable v w}

variable [Fintype V] [Fintype C]

end
end ZeroFreeness.Potts.Component

end

section
set_option autoImplicit true

namespace ZeroFreeness
noncomputable section

namespace Potts
open PottsCI Separator
attribute [local instance] Classical.propDecidable

end Potts
end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.Component
open PottsCI ZeroFreeness.Potts.Separator
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {O C R : Type*} [Fintype O] [Fintype C]

def optionInRootComponent (I : PinningData (Option O) C) (o : O) : Prop :=
  I.graph.Reachable none (some o)

def optionComponentChildData (I : PinningData (Option O) C) (a : C) :
    PinningData {o : O // optionInRootComponent I o} C :=
  restrictData (optionChildData I a) (optionInRootComponent I)

def optionCommonRemainderData (I : PinningData (Option O) C) :
    PinningData {o : O // ¬ optionInRootComponent I o} C :=
  restrictData (optionMiddleData I) (fun o => ¬ optionInRootComponent I o)

lemma optionInRootComponent_closed (I : PinningData (Option O) C) (a : C)
    (u : O) (hu : optionInRootComponent I u) (w : O)
    (hadj : (optionChildData I a).graph.Adj u w) : optionInRootComponent I w :=
  hu.trans (show I.graph.Adj (some u) (some w) from hadj).reachable

lemma optionOutside_not_root_adj (I : PinningData (Option O) C) (o : O)
    (ho : ¬ optionInRootComponent I o) : ¬ I.graph.Adj none (some o) :=
  fun hadj => ho hadj.reachable

theorem optionChild_remainder_eq_common (I : PinningData (Option O) C) (a : C) :
    restrictData (optionChildData I a) (fun o => ¬ optionInRootComponent I o) =
      optionCommonRemainderData I := by
  unfold optionCommonRemainderData restrictData
  congr 1
  funext o c
  rw [optionChildData_count]
  simp only [optionOutside_not_root_adj I o.val o.property, false_and, ↓reduceIte, add_zero,
      optionMiddleData]

theorem optionComponentChildData_degreeBound (I : PinningData (Option O) C)
    {Δ : ℕ} (hd : I.DegreeBound Δ) (a : C) :
    (optionComponentChildData I a).DegreeBound Δ :=
  restrictData_degreeBound _ _ (optionInRootComponent_closed I a)
    (optionChildData_degreeBound I hd a)

theorem optionCommonRemainderData_degreeBound (I : PinningData (Option O) C)
    {Δ : ℕ} (hd : I.DegreeBound Δ) : (optionCommonRemainderData I).DegreeBound Δ := by
  have hm : (optionMiddleData I).DegreeBound Δ := by
    intro o
    have h := hd (some o)
    have hg := optionMiddleData_degree I o
    change (optionMiddleData I).graph.degree o +
      (∑ c : C, I.boundaryCount (some o) c) ≤ Δ
    unfold PinningData.constraintDegree at h
    omega
  have hc (u : O) (hu : ¬ optionInRootComponent I u) (w : O)
      (hadj : (optionMiddleData I).graph.Adj u w) : ¬ optionInRootComponent I w := by
    intro hw
    exact hu (hw.trans (show I.graph.Adj (some w) (some u) from hadj.symm).reachable)
  convert restrictData_degreeBound _ (fun o => ¬ optionInRootComponent I o) hc hm using 1
  rfl

theorem optionComponentChild_card_le (I : PinningData (Option O) C) :
    Fintype.card {o : O // optionInRootComponent I o} ≤
      Fintype.card (RootComponent I.graph none) := by
  apply Fintype.card_le_of_injective
    (fun o : {o : O // optionInRootComponent I o} =>
      (⟨some o.val, o.property⟩ : RootComponent I.graph none))
  intro u w he
  exact Subtype.ext (Option.some.inj (congrArg Subtype.val he))

theorem optionCommonRemainder_card_lt_parent (I : PinningData (Option O) C) :
    Fintype.card {o : O // ¬ optionInRootComponent I o} < Fintype.card (Option O) := by
  have h := Fintype.card_le_of_injective
    (Subtype.val : {o : O // ¬ optionInRootComponent I o} → O) Subtype.coe_injective
  rw [Fintype.card_option]
  omega

end
end ZeroFreeness.Potts.Component

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI Separator
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.OptionBFS
open PottsCI PottsCI.FinDist Separator
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v
variable {O : Type u} {C : Type v} [Fintype O] [Fintype C] [Nonempty C]
local instance (priority := 2000) : DecidableEq (Option O) := Classical.decEq _
attribute [local instance] optionBFSMarginalInsideEq optionBFSMarginalShellEq
  optionBFSMarginalOutsideEq optionBFSMarginalInsideFintype optionBFSMarginalOutsideFintype

end
end ZeroFreeness.Potts.OptionBFS

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI
open scoped BigOperators
noncomputable section

namespace Potts
attribute [local instance] Classical.propDecidable
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty C]

end Potts
end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness
open PottsCI
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section

namespace Potts
variable {V C : Type*} [Fintype V] [Fintype C]

end Potts
end
end ZeroFreeness

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI Separator
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {O C : Type*} [Fintype O] [Fintype C]

theorem option_exists_zero_root_boundary (I : PinningData (Option O) C)
    {Δ : ℕ} (hd : I.DegreeBound Δ) (hq : Δ + 1 ≤ Fintype.card C) :
    ∃ a : C, I.boundaryCount none a = 0 := by
  have hc := card_hardList_of_succ_le I hd hq none
  have hn : (I.hardList none).Nonempty := by
    rw [← Finset.card_pos]
    omega
  obtain ⟨a, ha⟩ := hn
  exact ⟨a, (Finset.mem_filter.mp ha).2⟩

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI Separator
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI Separator
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V C R : Type*} [Fintype V] [Fintype C]

def rootOptionEquiv (v : V) : V ≃ Option {w : V // w ≠ v} :=
  (Equiv.optionSubtypeNe v).symm

@[simp] theorem rootOptionEquiv_root (v : V) : rootOptionEquiv v v = none :=
  Equiv.optionSubtypeNe_symm_self v

@[simp] theorem rootOptionEquiv_symm_none (v : V) :
    (rootOptionEquiv v).symm none = v := rfl

@[simp] theorem rootOptionEquiv_symm_some (v : V) (w : {w : V // w ≠ v}) :
    (rootOptionEquiv v).symm (some w) = w.val := rfl

def rootOptionData (I : PinningData V C) (v : V) :
    PinningData (Option {w : V // w ≠ v}) C := relabelData I (rootOptionEquiv v)

theorem rootOptionData_degreeBound (I : PinningData V C) (v : V)
    {Δ : ℕ} (hd : I.DegreeBound Δ) : (rootOptionData I v).DegreeBound Δ :=
  relabelData_degreeBound I _ hd

theorem rootOptionData_card (v : V) :
    Fintype.card (Option {w : V // w ≠ v}) = Fintype.card V :=
  Fintype.card_congr (rootOptionEquiv v).symm

theorem rootDeletedData_card_lt (v : V) :
    Fintype.card {w : V // w ≠ v} < Fintype.card V := by
  rw [← rootOptionData_card v, Fintype.card_option]
  omega

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI Separator
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.OptionBFS
open PottsCI PottsCI.FinDist Separator
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] optionBFSMarginalInsideEq optionBFSMarginalShellEq
  optionBFSMarginalOutsideEq optionBFSMarginalInsideFintype optionBFSMarginalOutsideFintype
universe u v
variable {O : Type u} {C : Type v} [Fintype O] [Fintype C] [Nonempty C]

end
end ZeroFreeness.Potts.OptionBFS

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts

open PottsCI Metric

attribute [local instance] Classical.propDecidable

noncomputable section

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI Separator Set Metric
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI Set Metric
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CV
open PottsCI ZeroFreeness.Potts
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v
variable (C : Type v) [Fintype C] [Nonempty C]

end
end ZeroFreeness.Appendix.CV

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix

end ZeroFreeness.Appendix

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
universe u v
variable {V W T : Type u} {C : Type v} [Fintype V] [Fintype W]

theorem sum_composePinning_none (e : W ↪ V) (q : W → Option C)
    (g : V → Option C → ℕ) (hg : ∀ v, g v none = 0) :
    (∑ v : V, g v (composePinning e (fun _ => none) q v)) = ∑ w : W, g (e w) (q w) := by
  symm
  apply Finset.sum_of_injOn e e.injective.injOn (by intro w _; exact mem_univ _)
  · intro v _ hv
    have hn : v ∉ Set.range e := by
      rintro ⟨w, rfl⟩
      exact hv ⟨w, mem_univ _, rfl⟩
    rw [composePinning_of_not_mem_range e _ q v hn]
    exact hg v
  · intro w _
    rw [composePinning_apply]

theorem sum_composePinning (e : W ↪ V) (p : V → Option C) (q : W → Option C)
    (hp : ∀ w, p (e w) = none) (g : V → Option C → ℕ) (hg : ∀ v, g v none = 0) :
    (∑ v : V, g v (composePinning e p q v)) =
      (∑ v : V, g v (p v)) + ∑ w : W, g (e w) (q w) := by
  have he (v : V) : g v (composePinning e p q v) =
      g v (p v) + g v (composePinning e (fun _ => none) q v) := by
    by_cases hv : v ∈ Set.range e
    · obtain ⟨w, rfl⟩ := hv
      rw [composePinning_apply, composePinning_apply, hp, hg, zero_add]
    · rw [composePinning_of_not_mem_range e p q v hv,
        composePinning_of_not_mem_range e _ q v hv, hg, add_zero]
  simp_rw [he]
  rw [Finset.sum_add_distrib, sum_composePinning_none e q g hg]

theorem restrictPinningData_restrict (I : PinningData V C)
    (e : W ↪ V) (p : V → Option C) (f : T ↪ W) (q : W → Option C)
    (hp : ∀ w, p (e w) = none) :
    restrictPinningData (restrictPinningData I e p) f q =
      restrictPinningData I (f.trans e) (composePinning e p q) := by
  have hg : (restrictPinningData (restrictPinningData I e p) f q).graph =
      (restrictPinningData I (f.trans e) (composePinning e p q)).graph := rfl
  have hb : (restrictPinningData (restrictPinningData I e p) f q).boundaryCount =
      (restrictPinningData I (f.trans e) (composePinning e p q)).boundaryCount := by
    funext t c
    simp only [restrictPinningData_count]
    have hs := sum_composePinning e p q hp
      (fun v a => if I.graph.Adj (e (f t)) v ∧ a = some c then 1 else 0)
      (by intro v; simp only [reduceCtorEq, and_false, ↓reduceIte])
    change (I.boundaryCount (e (f t)) c +
      (∑ v : V, if I.graph.Adj (e (f t)) v ∧ p v = some c then 1 else 0)) +
      (∑ w : W, if I.graph.Adj (e (f t)) (e w) ∧ q w = some c then 1 else 0) =
      I.boundaryCount (e (f t)) c +
      ∑ v : V, if I.graph.Adj (e (f t)) v ∧ composePinning e p q v = some c then 1 else 0
    rw [hs, Nat.add_assoc]
  exact congrArg₂ PinningData.mk hg hb

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI Separator Component
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (priority := 3000) ambientRealizationDecEq (T : Type*) : DecidableEq T :=
  Classical.decEq T
set_option linter.unusedSectionVars false
universe u v w
variable {V : Type u} {A : Type v} {C : Type w}
  [Fintype V] [Fintype A] [Fintype C]

namespace AmbientRealization

end AmbientRealization

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI PottsCI.FinDist
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (priority := 3000) graphClassInputsDecEq (T : Type*) : DecidableEq T :=
  Classical.decEq T
universe u v

namespace GraphClass

end GraphClass
end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI PottsCI.FinDist Separator
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (priority := 3000) rootLawRelabelDecEq (T : Type*) : DecidableEq T :=
  Classical.decEq T
set_option linter.unusedSectionVars false
variable {O A C : Type*} [Fintype O] [Fintype A] [Fintype C]

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI PottsCI.FinDist Separator
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (priority := 3000) graphClassCouplingDecEq (T : Type*) : DecidableEq T :=
  Classical.decEq T
universe u v

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.PinningLeaves
open PottsCI Separator
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
universe u v
variable {V : Type u} {C : Type v} [Fintype V] [Fintype C]

end
end ZeroFreeness.Potts.PinningLeaves

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts

end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v

section Cited
local instance (priority := 3000) externalCriticalDecEq (T : Type*) : DecidableEq T :=
  Classical.decEq T

end Cited

end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix
open PottsCI ZeroFreeness.Potts
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v
variable (C : Type v) [Fintype C] [Nonempty C]

end
end ZeroFreeness.Appendix

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts ZeroFreeness.Appendix
noncomputable section
universe u v
variable (C : Type v) [Fintype C] [Nonempty C]

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang

open PottsCI ZeroFreeness.Potts
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V C : Type*} [Fintype V] [Fintype C]

def oneField : V → C → ℂ := fun _ _ => 1

def fieldWeight (I : PinningData V C) (ℓ : V → C → ℂ) (σ : V → C) : ℂ :=
  if I.HardAdmissible σ then ∏ v, ℓ v (σ v) else 0

def fieldPartition (I : PinningData V C) (ℓ : V → C → ℂ) : ℂ :=
  ∑ σ : V → C, fieldWeight I ℓ σ

@[simp] theorem oneField_apply (v : V) (c : C) : oneField v c = 1 := rfl

theorem fieldWeight_eq_hardWeight_mul (I : PinningData V C)
    (ℓ : V → C → ℂ) (σ : V → C) :
    fieldWeight I ℓ σ = (I.weight 0 σ : ℂ) * ∏ v, ℓ v (σ v) := by
  rw [I.weight_zero_eq]
  by_cases h : I.HardAdmissible σ <;> simp only [fieldWeight, h, ↓reduceIte, Complex.ofReal_one,
      one_mul, Complex.ofReal_zero, zero_mul]

@[simp] theorem fieldWeight_one (I : PinningData V C) (σ : V → C) :
    fieldWeight I oneField σ = (I.weight 0 σ : ℂ) := by
  simp only [fieldWeight_eq_hardWeight_mul, oneField_apply, Finset.prod_const_one, mul_one]

@[simp] theorem fieldPartition_one (I : PinningData V C) :
    fieldPartition I oneField = (I.partition 0 : ℂ) := by
  simp only [fieldPartition, fieldWeight_one, PinningData.partition, Complex.ofReal_sum]

theorem fieldPartition_one_ne_zero [Nonempty C] (I : PinningData V C) {Δ : ℕ}
    (hdegree : I.DegreeBound Δ) (hq : Δ + 1 ≤ Fintype.card C) :
    fieldPartition I oneField ≠ 0 := by
  rw [fieldPartition_one]
  exact_mod_cast (partition_zero_pos_of_succ_le I hdegree hq).ne'

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
noncomputable section
set_option linter.unusedSectionVars false
variable {V W T C : Type*}

def fieldPull (e : W → V) (ℓ : V → C → ℂ) : W → C → ℂ :=
  fun w c => ℓ (e w) c

def fieldLine (d : V → C → ℂ) (z : ℂ) : V → C → ℂ :=
  fun v c => 1 + z * d v c

def DirectionBound (d : V → C → ℂ) : Prop := ∀ v c, ‖d v c‖ ≤ 1

@[simp] theorem fieldPull_apply (e : W → V) (ℓ : V → C → ℂ) (w : W) (c : C) :
    fieldPull e ℓ w c = ℓ (e w) c := rfl

@[simp] theorem fieldLine_apply (d : V → C → ℂ) (z : ℂ) (v : V) (c : C) :
    fieldLine d z v c = 1 + z * d v c := rfl

@[simp] theorem fieldPull_id (ℓ : V → C → ℂ) : fieldPull id ℓ = ℓ := rfl

@[simp] theorem fieldPull_comp (e : W → V) (f : T → W) (ℓ : V → C → ℂ) :
    fieldPull f (fieldPull e ℓ) = fieldPull (e ∘ f) ℓ := rfl

@[simp] theorem fieldPull_oneField (e : W → V) :
    fieldPull e (oneField : V → C → ℂ) = oneField := rfl

@[simp] theorem fieldPull_fieldLine (e : W → V) (d : V → C → ℂ) (z : ℂ) :
    fieldPull e (fieldLine d z) = fieldLine (fieldPull e d) z := rfl

@[simp] theorem fieldLine_zero (d : V → C → ℂ) : fieldLine d 0 = oneField := by
  funext v c
  simp only [fieldLine, zero_mul, add_zero, oneField]

theorem DirectionBound.pull {d : V → C → ℂ} (hd : DirectionBound d) (e : W → V) :
    DirectionBound (fieldPull e d) := fun w c => hd (e w) c

theorem fieldLine_dist_one_le {d : V → C → ℂ} (hd : DirectionBound d)
    (z : ℂ) (v : V) (c : C) : ‖fieldLine d z v c - 1‖ ≤ ‖z‖ := by
  simp only [fieldLine, add_sub_cancel_left, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg z) (hd v c)

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V C : Type*} [Fintype V] [Fintype C]

def fieldCurve (I : PinningData V C) (d : V → C → ℂ) (z : ℂ) : ℂ :=
  fieldPartition I (fieldLine d z)

@[simp] theorem fieldCurve_zero (I : PinningData V C) (d : V → C → ℂ) :
    fieldCurve I d 0 = (I.partition 0 : ℂ) := by
  simp only [fieldCurve, fieldLine_zero, fieldPartition_one]

theorem fieldCurve_differentiable (I : PinningData V C) (d : V → C → ℂ) :
    Differentiable ℂ (fieldCurve I d) := by
  unfold fieldCurve fieldPartition fieldWeight
  apply Differentiable.fun_sum
  intro σ _
  split_ifs
  · apply Differentiable.fun_finsetProd
    intro v _
    exact (differentiable_const (1 : ℂ)).add (differentiable_id.mul_const (d v (σ v)))
  · exact differentiable_const _

def CurveNonzeroOn (I : PinningData V C) (d : V → C → ℂ) (r : ℝ) : Prop :=
  ∀ z ∈ Metric.ball 0 r, fieldCurve I d z ≠ 0

def CurveRootResponses (I : PinningData (Option V) C)
    (d : Option V → C → ℂ) (r α : ℝ) : Prop :=
  ∀ a b : C, HasSmallResponseLog
    (fieldCurve (optionChildData I a) (fieldPull some d))
    (fieldCurve (optionChildData I b) (fieldPull some d)) 0 r α

theorem exists_curve_response_log (I : PinningData V C) (d : V → C → ℂ)
    {r : ℝ} (hr : 0 < r) (hnz : CurveNonzeroOn I d r) :
    ∃ L : ℂ → ℂ, L 0 = 0 ∧ DifferentiableOn ℂ L (Metric.ball 0 r) ∧
      ∀ z ∈ Metric.ball 0 r, Complex.exp (L z) = fieldCurve I d z / fieldCurve I d 0 := by
  obtain ⟨L, h0, hd, he⟩ := exists_normalized_log_on_ball (fieldCurve I d) hr
    (fieldCurve_differentiable I d).differentiableOn hnz
  exact ⟨L, h0, fun z hz => (hd z hz).differentiableAt.differentiableWithinAt, he⟩

theorem fieldPartition_of_isEmpty [IsEmpty V] (I : PinningData V C)
    (ℓ : V → C → ℂ) : fieldPartition I ℓ = 1 := by
  have hadm (σ : V → C) : I.HardAdmissible σ :=
    ⟨fun v => isEmptyElim v, fun v => isEmptyElim v⟩
  simp only [fieldPartition, Finset.univ_unique, fieldWeight, hadm, ↓reduceIte,
      Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_const, Finset.card_singleton, one_smul]

theorem curveNonzeroOn_of_isEmpty [IsEmpty V] (I : PinningData V C)
    (d : V → C → ℂ) (r : ℝ) : CurveNonzeroOn I d r := by
  intro z _
  simp only [fieldCurve, fieldPartition_of_isEmpty, ne_eq, one_ne_zero, not_false_eq_true]

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts
open PottsCI Separator Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
universe u v
variable {V W U S O : Type u} {C : Type v}

theorem restrictPinningData_none [Fintype V] (I : PinningData V C) (e : W ↪ V) :
    restrictPinningData I e (fun _ => none) =
      ⟨I.graph.comap e, fun w c => I.boundaryCount (e w) c⟩ := by
  unfold restrictPinningData
  congr 1
  funext w c
  simp only [reduceCtorEq, and_false, ↓reduceIte, sum_const_zero, add_zero]

theorem restrictPinningData_id [Fintype V] (I : PinningData V C) :
    restrictPinningData I (Function.Embedding.refl V) (fun _ => none) = I := by
  rw [restrictPinningData_none]
  cases I
  rfl

theorem relabelData_eq_restrictPinningData [Fintype V]
    (I : PinningData V C) (e : V ≃ W) :
    relabelData I e = restrictPinningData I e.symm.toEmbedding (fun _ => none) := by
  rw [restrictPinningData_none]
  rfl

theorem cutData_eq_restrictPinningData [Fintype V]
    (I : PinningData V C) (p : V → Prop) :
    Component.restrictData I p =
      restrictPinningData I (Function.Embedding.subtype p) (fun _ => none) := by
  rw [restrictPinningData_none]
  rfl

def someEmbedding : O ↪ Option O := ⟨Option.some, Option.some_injective _⟩

def rootOnlyPinning (a : C) : Option O → Option C := Option.elim' (some a) (fun _ => none)

theorem optionMiddleData_eq_restrictPinningData [Fintype O]
    (I : PinningData (Option O) C) :
    optionMiddleData I = restrictPinningData I someEmbedding (fun _ => none) := by
  rw [restrictPinningData_none]
  rfl

theorem optionChildData_eq_restrictPinningData [Fintype O] [Fintype C]
    (I : PinningData (Option O) C) (a : C) :
    optionChildData I a = restrictPinningData I someEmbedding (rootOnlyPinning a) := by
  have hg : (optionChildData I a).graph =
      (restrictPinningData I someEmbedding (rootOnlyPinning a)).graph := rfl
  have hb : (optionChildData I a).boundaryCount =
      (restrictPinningData I someEmbedding (rootOnlyPinning a)).boundaryCount := by
    funext o c
    rw [optionChildData_count, restrictPinningData_count, Fintype.sum_option]
    simp only [eq_comm, someEmbedding, Function.Embedding.coeFn_mk, I.graph.adj_comm,
        rootOnlyPinning, Option.elim'_none, Option.some.injEq, Option.elim'_some, reduceCtorEq,
        and_false, ↓reduceIte, sum_const_zero, add_zero, Nat.add_left_cancel_iff]
  exact congrArg₂ PinningData.mk hg hb

def shellOnlyPinning (ξ : S → C) : Separator.Vertex U S O → Option C :=
  Sum.elim (fun _ => none) (Sum.elim (fun s => some (ξ s)) (fun _ => none))

theorem exteriorData_eq_restrictPinningData [Fintype U] [Fintype S] [Fintype O]
    (I : PinningData (Separator.Vertex U S O) C) (ξ : S → C) :
    exteriorData I ξ = restrictPinningData I outsideEmbedding (shellOnlyPinning ξ) := by
  have hg : (exteriorData I ξ).graph =
      (restrictPinningData I outsideEmbedding (shellOnlyPinning ξ)).graph := rfl
  have hb : (exteriorData I ξ).boundaryCount =
      (restrictPinningData I outsideEmbedding (shellOnlyPinning ξ)).boundaryCount := by
    funext o c
    simp only [exteriorData, restrictPinningData, Fintype.sum_sum_type,
      shellOnlyPinning, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, and_false,
      if_false, Finset.sum_const_zero, zero_add, add_zero, Option.some.injEq]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    simp only [I.graph.adj_comm]
  exact congrArg₂ PinningData.mk hg hb

def exceptShellPinning (ξ : S → C) (s : S) : Separator.Vertex U S O → Option C :=
  Sum.elim (fun _ => none)
    (Sum.elim (fun t => if t = s then none else some (ξ t)) (fun _ => none))

theorem unpinnedExteriorData_eq_restrictPinningData [Fintype U] [Fintype S] [Fintype O]
    (I : PinningData (Separator.Vertex U S O) C) (ξ : S → C) (s : S) :
    unpinnedExteriorData I ξ s = restrictPinningData I (unpinShellEmbedding s) (exceptShellPinning ξ s) := by
  have hg : (unpinnedExteriorData I ξ s).graph =
      (restrictPinningData I (unpinShellEmbedding s) (exceptShellPinning ξ s)).graph := rfl
  have hb : (unpinnedExteriorData I ξ s).boundaryCount =
      (restrictPinningData I (unpinShellEmbedding s) (exceptShellPinning ξ s)).boundaryCount := by
    funext w c
    simp only [unpinnedExteriorData, restrictPinningData, Fintype.sum_sum_type,
      exceptShellPinning, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, and_false,
      if_false, Finset.sum_const_zero, zero_add, add_zero]
    congr 1
    symm
    calc
      _ = ∑ t ∈ Finset.univ.erase s,
          if I.graph.Adj (unpinShellEmbedding s w) (Sum.inr (Sum.inl t)) ∧
            (if t = s then none else some (ξ t)) = some c then 1 else 0 := by
        symm
        apply Finset.sum_subset (Finset.erase_subset _ _)
        intro t ht hn
        have he : t = s := by simpa only [Finset.mem_erase, ht, and_true, not_not] using hn
        subst t
        simp only [↓reduceIte, reduceCtorEq, and_false]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro t ht
        simp only [if_neg (Finset.mem_erase.mp ht).1, Option.some.injEq, I.graph.adj_comm]
  exact congrArg₂ PinningData.mk hg hb

namespace PinningFamily
variable [Fintype C] (F : PinningFamily.{u, v} C)

theorem relabel_mem [Fintype V] [Fintype W] {I : PinningData V C}
    (hI : F.contains I) (e : V ≃ W) : F.contains (relabelData I e) := by
  rw [relabelData_eq_restrictPinningData]
  exact F.restrict_mem I _ _ (fun _ => rfl) hI

theorem cut_mem [Fintype V] {I : PinningData V C}
    (hI : F.contains I) (p : V → Prop) : F.contains (Component.restrictData I p) := by
  rw [cutData_eq_restrictPinningData]
  exact F.restrict_mem I _ _ (fun _ => rfl) hI

theorem optionMiddle_mem [Fintype O] {I : PinningData (Option O) C}
    (hI : F.contains I) : F.contains (optionMiddleData I) := by
  rw [optionMiddleData_eq_restrictPinningData]
  exact F.restrict_mem I _ _ (fun _ => rfl) hI

theorem optionChild_mem [Fintype O] {I : PinningData (Option O) C}
    (hI : F.contains I) (a : C) : F.contains (optionChildData I a) := by
  rw [optionChildData_eq_restrictPinningData]
  exact F.restrict_mem I _ _ (fun _ => rfl) hI

theorem exterior_mem [Fintype U] [Fintype S] [Fintype O]
    {I : PinningData (Separator.Vertex U S O) C} (hI : F.contains I) (ξ : S → C) :
    F.contains (exteriorData I ξ) := by
  rw [exteriorData_eq_restrictPinningData]
  exact F.restrict_mem I _ _ (fun _ => rfl) hI

theorem unpinnedExterior_mem [Fintype U] [Fintype S] [Fintype O]
    {I : PinningData (Separator.Vertex U S O) C} (hI : F.contains I) (ξ : S → C) (s : S) :
    F.contains (unpinnedExteriorData I ξ s) := by
  rw [unpinnedExteriorData_eq_restrictPinningData]
  apply F.restrict_mem I _ _ _ hI
  intro w
  cases w with
  | none => simp only [unpinShellEmbedding_none, exceptShellPinning,
      Sum.elim_inr, Sum.elim_inl, if_true]
  | some o => rfl

end PinningFamily
end
end ZeroFreeness.Potts

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts
noncomputable section
universe u v
variable {C : Type v} [Fintype C]

def SmallerCurvesNonzero (F : PinningFamily.{u, v} C) (Δ n : ℕ) (r : ℝ) : Prop :=
  ∀ {V : Type u} [Fintype V] (I : PinningData V C), F.contains I →
    I.DegreeBound Δ → Fintype.card V < n →
    ∀ d : V → C → ℂ, DirectionBound d → CurveNonzeroOn I d r

def SmallerCurveResponses (F : PinningFamily.{u, v} C) (Δ n : ℕ) (r α : ℝ) : Prop :=
  ∀ {V : Type u} [Fintype V] (I : PinningData (Option V) C), F.contains I →
    I.DegreeBound Δ → Fintype.card (Option V) < n →
    ∀ d : Option V → C → ℂ, DirectionBound d → CurveRootResponses I d r α

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts ZeroFreeness.Potts.Separator
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
universe u v
variable {V W T : Type u} {C : Type v} [Fintype V] [Fintype W] [Fintype T] [Fintype C]

theorem fieldWeight_relabel (I : PinningData V C) (e : V ≃ W)
    (ℓ : V → C → ℂ) (τ : W → C) :
    fieldWeight (relabelData I e) (fieldPull e.symm ℓ) τ = fieldWeight I ℓ (τ ∘ e) := by
  rw [fieldWeight_eq_hardWeight_mul, fieldWeight_eq_hardWeight_mul, weight_relabel]
  congr 1
  exact Fintype.prod_equiv e.symm _ _ (fun w => by simp only [fieldPull, Function.comp_apply,
      Equiv.apply_symm_apply])

theorem fieldPartition_relabel (I : PinningData V C) (e : V ≃ W) (ℓ : V → C → ℂ) :
    fieldPartition (relabelData I e) (fieldPull e.symm ℓ) = fieldPartition I ℓ := by
  unfold fieldPartition
  apply Fintype.sum_equiv (relabelColouring (C := C) e).symm
  intro τ
  exact fieldWeight_relabel I e ℓ τ

theorem fieldPartition_rootOption (I : PinningData V C) (v : V) (ℓ : V → C → ℂ) :
    fieldPartition (rootOptionData I v) (fieldPull (rootOptionEquiv v).symm ℓ) =
      fieldPartition I ℓ := fieldPartition_relabel I (rootOptionEquiv v) ℓ

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v
variable {C : Type v} [Fintype C]

theorem uniform_curve_induction (F : PinningFamily.{u, v} C) (Δ : ℕ) (r α : ℝ)
    (response_step : ∀ {V : Type u} [Fintype V] (I : PinningData (Option V) C),
      F.contains I → I.DegreeBound Δ →
      SmallerCurvesNonzero F Δ (Fintype.card (Option V)) r →
      SmallerCurveResponses F Δ (Fintype.card (Option V)) r α →
      ∀ d, DirectionBound d → CurveRootResponses I d r α)
    (parent_step : ∀ {V : Type u} [Fintype V] (I : PinningData (Option V) C),
      F.contains I → I.DegreeBound Δ → ∀ d, DirectionBound d →
      (∀ a : C, CurveNonzeroOn (optionChildData I a) (fieldPull some d) r) →
      CurveRootResponses I d r α → CurveNonzeroOn I d r) :
    (∀ {V : Type u} [Fintype V] (I : PinningData V C),
      F.contains I → I.DegreeBound Δ → ∀ d, DirectionBound d → CurveNonzeroOn I d r) ∧
    ∀ {V : Type u} [Fintype V] (I : PinningData (Option V) C),
      F.contains I → I.DegreeBound Δ → ∀ d, DirectionBound d → CurveRootResponses I d r α := by
  have hlevel : ∀ n : ℕ,
      (∀ {V : Type u} [Fintype V] (I : PinningData V C), F.contains I →
        I.DegreeBound Δ → Fintype.card V = n →
        ∀ d, DirectionBound d → CurveNonzeroOn I d r) ∧
      (∀ {V : Type u} [Fintype V] (I : PinningData (Option V) C), F.contains I →
        I.DegreeBound Δ → Fintype.card (Option V) = n →
        ∀ d, DirectionBound d → CurveRootResponses I d r α) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hsmallNZ : SmallerCurvesNonzero F Δ n r := by
        intro V _ I hI hd hn
        exact (ih (Fintype.card V) hn).1 I hI hd rfl
      have hsmallResponse : SmallerCurveResponses F Δ n r α := by
        intro V _ I hI hd hn
        exact (ih (Fintype.card (Option V)) hn).2 I hI hd rfl
      have hcurrentResponse {V : Type u} [Fintype V]
          (I : PinningData (Option V) C) (hI : F.contains I) (hd : I.DegreeBound Δ)
          (hn : Fintype.card (Option V) = n) :
          ∀ d, DirectionBound d → CurveRootResponses I d r α := by
        apply response_step I hI hd
        · intro W _ J hmJ hdJ hJ
          exact hsmallNZ J hmJ hdJ (hJ.trans_eq hn)
        · intro W _ J hmJ hdJ hJ
          exact hsmallResponse J hmJ hdJ (hJ.trans_eq hn)
      refine ⟨?_, fun I hI hd hn => hcurrentResponse I hI hd hn⟩
      intro V _ I hI hd hn d hdir
      cases isEmpty_or_nonempty V with
      | inl hEmpty =>
        let := hEmpty
        exact curveNonzeroOn_of_isEmpty I d r
      | inr hNonempty =>
        let := hNonempty
        let w : V := Classical.arbitrary V
        let d' := fieldPull (rootOptionEquiv w).symm d
        have hdir' : DirectionBound d' := hdir.pull _
        have hmOption : F.contains (rootOptionData I w) := F.relabel_mem hI (rootOptionEquiv w)
        have hdOption := rootOptionData_degreeBound I w hd
        have hcard : Fintype.card (Option {v : V // v ≠ w}) = n :=
          (rootOptionData_card w).trans hn
        have hchild (a : C) :
            CurveNonzeroOn (optionChildData (rootOptionData I w) a) (fieldPull some d') r := by
          exact hsmallNZ _ (F.optionChild_mem hmOption a) (optionChildData_degreeBound _ hdOption a)
            ((rootDeletedData_card_lt w).trans_eq hn) _ (hdir'.pull _)
        have hparent := parent_step (rootOptionData I w) hmOption hdOption d' hdir' hchild
          (hcurrentResponse _ hmOption hdOption hcard d' hdir')
        intro z hz
        have hp := hparent z hz
        change fieldPartition (rootOptionData I w)
          (fieldLine (fieldPull (rootOptionEquiv w).symm d) z) ≠ 0 at hp
        simpa only [← fieldPull_fieldLine, fieldPartition_rootOption, fieldCurve] using hp
  exact ⟨fun I hI hd => (hlevel _).1 I hI hd rfl,
    fun I hI hd => (hlevel _).2 I hI hd rfl⟩

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {A W C : Type*} [Fintype W]

def supportedFieldPartition (T : Finset A) (σ : A → W → C) (ℓ : W → C → ℂ) : ℂ :=
  ∑ a ∈ T, ∏ w, ℓ w (σ a w)

@[simp] theorem supportedFieldPartition_one (T : Finset A) (σ : A → W → C) :
    supportedFieldPartition T σ (fun _ _ => 1) = (T.card : ℂ) := by
  simp only [supportedFieldPartition, Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul,
      mul_one]

theorem supportedFieldPartition_zero_at_one_iff (T : Finset A) (σ : A → W → C) :
    supportedFieldPartition T σ (fun _ _ => 1) = 0 ↔ T = ∅ := by
  simp only [supportedFieldPartition_one, Nat.cast_eq_zero, Finset.card_eq_zero]

theorem supportedFieldPartition_zero_of_zero_at_one (T : Finset A) (σ : A → W → C)
    (hz : supportedFieldPartition T σ (fun _ _ => 1) = 0) (ℓ : W → C → ℂ) :
    supportedFieldPartition T σ ℓ = 0 := by
  rw [(supportedFieldPartition_zero_at_one_iff T σ).mp hz]
  simp only [supportedFieldPartition, Finset.sum_empty]

theorem supportedFieldPartition_one_ne_zero (T : Finset A) (σ : A → W → C)
    (hT : T.Nonempty) : supportedFieldPartition T σ (fun _ _ => 1) ≠ 0 := by
  simpa only [supportedFieldPartition_one, ne_eq, Nat.cast_eq_zero,
      Finset.card_eq_zero] using hT.ne_empty

theorem norm_prod_sub_one_le (s : Finset W) (f : W → ℂ) {θ : ℝ}
    (_hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hf : ∀ w ∈ s, ‖f w - 1‖ ≤ θ) :
    ‖(∏ w ∈ s, f w) - 1‖ ≤ ((2 : ℝ) ^ s.card - 1) * θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, sub_self, norm_zero, Finset.card_empty, pow_zero,
      zero_mul, Std.le_refl]
  | @insert w s hw ih =>
    have hwθ := hf w (Finset.mem_insert_self _ _)
    have hw2 : ‖f w‖ ≤ 2 := by
      have ht := norm_add_le (f w - 1) (1 : ℂ)
      simp only [sub_add_cancel, norm_one] at ht
      linarith
    have ih' := ih (fun v hv => hf v (Finset.mem_insert_of_mem hv))
    rw [Finset.prod_insert hw, Finset.card_insert_of_notMem hw]
    have he : f w * (∏ v ∈ s, f v) - 1 =
        f w * ((∏ v ∈ s, f v) - 1) + (f w - 1) := by ring
    rw [he]
    calc
      _ ≤ ‖f w * ((∏ v ∈ s, f v) - 1)‖ + ‖f w - 1‖ := norm_add_le _ _
      _ = ‖f w‖ * ‖(∏ v ∈ s, f v) - 1‖ + ‖f w - 1‖ := by rw [norm_mul]
      _ ≤ 2 * (((2 : ℝ) ^ s.card - 1) * θ) + θ :=
        add_le_add (mul_le_mul hw2 ih' (norm_nonneg _) (by norm_num)) hwθ
      _ = _ := by rw [pow_succ]; ring

theorem norm_local_monomial_sub_one_le (σ : W → C) (ℓ : W → C → ℂ)
    {B : ℕ} (hB : Fintype.card W ≤ B) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hℓ : ∀ w c, ‖ℓ w c - 1‖ ≤ θ) :
    ‖(∏ w, ℓ w (σ w)) - 1‖ ≤ (2 : ℝ)^B * θ := by
  have h := norm_prod_sub_one_le Finset.univ (fun w => ℓ w (σ w)) hθ hθ1
    (fun w _ => hℓ w (σ w))
  have hp : (2 : ℝ) ^ Fintype.card W ≤ (2 : ℝ)^B :=
    pow_le_pow_right₀ (by norm_num) hB
  simp only [Finset.card_univ] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hθ)

theorem supportedFieldPartition_error (T : Finset A) (σ : A → W → C)
    (ℓ : W → C → ℂ) {B : ℕ} (hB : Fintype.card W ≤ B)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hℓ : ∀ w c, ‖ℓ w c - 1‖ ≤ θ) :
    ‖supportedFieldPartition T σ ℓ - supportedFieldPartition T σ (fun _ _ => 1)‖ ≤
      (T.card : ℝ) * ((2 : ℝ)^B * θ) := by
  simp only [supportedFieldPartition, Finset.prod_const_one, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ T, ‖(∏ w, ℓ w (σ a w)) - 1‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ T, (2 : ℝ)^B * θ := Finset.sum_le_sum
      (fun a _ => norm_local_monomial_sub_one_le (σ a) ℓ hB hθ hθ1 hℓ)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

theorem supportedFieldPartition_relative (T : Finset A) (σ : A → W → C)
    (hT : T.Nonempty) (ℓ : W → C → ℂ) {B : ℕ} (hB : Fintype.card W ≤ B)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hℓ : ∀ w c, ‖ℓ w c - 1‖ ≤ θ) :
    ‖supportedFieldPartition T σ ℓ / supportedFieldPartition T σ (fun _ _ => 1) - 1‖ ≤
      (2 : ℝ)^B * θ := by
  rw [div_sub_one (supportedFieldPartition_one_ne_zero T σ hT), norm_div]
  have hbase : ‖supportedFieldPartition T σ (fun _ _ => 1)‖ = (T.card : ℝ) := by simp only [supportedFieldPartition_one,
      RCLike.norm_natCast]
  rw [hbase]
  apply (div_le_iff₀ (by exact_mod_cast hT.card_pos : (0 : ℝ) < T.card)).mpr
  simpa only [mul_comm] using supportedFieldPartition_error T σ ℓ hB hθ hθ1 hℓ

def localFieldRadius (B : ℕ) (α : ℝ) : ℝ :=
  min (1 / 2) (min (1 / 2) (α / 12) / (2 : ℝ)^B)

theorem localFieldRadius_pos (B : ℕ) {α : ℝ} (hα : 0 < α) :
    0 < localFieldRadius B α := by unfold localFieldRadius; positivity

theorem localFieldRadius_le_half (B : ℕ) (α : ℝ) : localFieldRadius B α ≤ 1 / 2 :=
  min_le_left _ _

theorem localFieldRadius_budget (B : ℕ) (α : ℝ) :
    (2 : ℝ)^B * localFieldRadius B α ≤ min (1 / 2) (α / 12) := by
  have h := min_le_right (1 / 2 : ℝ) (min (1 / 2) (α / 12) / (2 : ℝ)^B)
  simpa only [localFieldRadius, mul_comm] using
    (le_div_iff₀ (by positivity : (0 : ℝ) < 2^B)).mp h

theorem supportedFieldPartition_local_control (T : Finset A) (σ : A → W → C)
    (hT : T.Nonempty) {B : ℕ} (hB : Fintype.card W ≤ B) {α : ℝ} (hα : 0 < α)
    (ℓ : W → C → ℂ) (hℓ : ∀ w c, ‖ℓ w c - 1‖ ≤ localFieldRadius B α) :
    ‖supportedFieldPartition T σ ℓ / supportedFieldPartition T σ (fun _ _ => 1) - 1‖ ≤
      min (1 / 2) (α / 12) :=
  (supportedFieldPartition_relative T σ hT ℓ hB (localFieldRadius_pos B hα).le
    (le_trans (localFieldRadius_le_half B α) (by norm_num)) hℓ).trans (localFieldRadius_budget B α)

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open scoped BigOperators
open PottsCI ZeroFreeness.Potts ZeroFreeness.Potts.Separator
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {U S O C : Type*} [Fintype U] [Fintype S] [Fintype O] [Fintype C]

def insideField (ℓ : Vertex U S O → C → ℂ) : U ⊕ S → C → ℂ :=
  fun v => ℓ (insideEmbedding v)

def exteriorField (ℓ : Vertex U S O → C → ℂ) : O → C → ℂ :=
  fun o => ℓ (Sum.inr (Sum.inr o))

def insideFieldWeight (I : PinningData (Vertex U S O) C)
    (ℓ : Vertex U S O → C → ℂ) (α : U → C) (ξ : S → C) : ℂ :=
  ((insideWeight I (0 : ℝ) α ξ : ℝ) : ℂ) *
    ((∏ u, ℓ (Sum.inl u) (α u)) * ∏ s, ℓ (Sum.inr (Sum.inl s)) (ξ s))

def insideFieldPartition (I : PinningData (Vertex U S O) C)
    (ℓ : Vertex U S O → C → ℂ) (ξ : S → C) : ℂ :=
  ∑ α : U → C, insideFieldWeight I ℓ α ξ

theorem fieldWeight_join (I : PinningData (Vertex U S O) C) (hsep : Separates I)
    (ℓ : Vertex U S O → C → ℂ) (α : U → C) (ξ : S → C) (ζ : O → C) :
    fieldWeight I ℓ (join α ξ ζ) =
      insideFieldWeight I ℓ α ξ * fieldWeight (exteriorData I ξ) (exteriorField ℓ) ζ := by
  have hw : I.weight 0 (join α ξ ζ) =
      insideWeight I (0 : ℝ) α ξ * (exteriorData I ξ).weight 0 ζ := by
    rw [← weight_real, weight_join I hsep, exteriorWeight_eq_pinningProductWeight I hsep]
    rfl
  rw [fieldWeight_eq_hardWeight_mul, hw, Complex.ofReal_mul, fieldWeight_eq_hardWeight_mul]
  simp only [insideFieldWeight,
    Fintype.prod_sum_type, join, Sum.elim_inl, Sum.elim_inr, exteriorField]
  ring

theorem fieldPartition_separator (I : PinningData (Vertex U S O) C)
    (hsep : Separates I) (ℓ : Vertex U S O → C → ℂ) :
    fieldPartition I ℓ = ∑ ξ : S → C,
      insideFieldPartition I ℓ ξ * fieldPartition (exteriorData I ξ) (exteriorField ℓ) := by
  let : DecidableEq (Vertex U S O) := fun _ _ => Classical.propDecidable _
  unfold fieldPartition
  rw [Fintype.sum_equiv coloringEquiv (fun σ => fieldWeight I ℓ σ)
    (fun p : (S → C) × ((U → C) × (O → C)) => fieldWeight I ℓ (join p.2.1 p.1 p.2.2))
    (fun σ => by congr 1; exact (coloringEquiv.left_inv σ).symm)]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ξ _
  simp_rw [fieldWeight_join I hsep]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  rfl

@[simp] theorem insideField_one :
    insideField (oneField : Vertex U S O → C → ℂ) = oneField := rfl

@[simp] theorem exteriorField_one :
    exteriorField (oneField : Vertex U S O → C → ℂ) = oneField := rfl

@[simp] theorem insideFieldPartition_one (I : PinningData (Vertex U S O) C) (ξ : S → C) :
    insideFieldPartition I oneField ξ = ((insidePartition I (0 : ℝ) ξ : ℝ) : ℂ) := by
  simp only [insideFieldPartition, insideFieldWeight, oneField, Finset.prod_const_one, mul_one,
      insidePartition, Complex.ofReal_sum]

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open scoped BigOperators
open PottsCI ZeroFreeness.Potts ZeroFreeness.Potts.Separator
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

section Partition
variable {V C : Type*} [Fintype V] [Fintype C]

def fieldSupport (I : PinningData V C) : Finset (V → C) :=
  Finset.univ.filter I.HardAdmissible

theorem fieldPartition_eq_supported (I : PinningData V C) (ℓ : V → C → ℂ) :
    fieldPartition I ℓ = supportedFieldPartition (fieldSupport I) id ℓ := by
  simp only [fieldPartition, fieldWeight, supportedFieldPartition, fieldSupport, Finset.sum_filter,
    id_eq]

theorem fieldSupport_nonempty_of_base_ne_zero (I : PinningData V C)
    (hbase : fieldPartition I oneField ≠ 0) : (fieldSupport I).Nonempty := by
  apply Finset.nonempty_iff_ne_empty.mpr
  intro hz
  apply hbase
  rw [fieldPartition_eq_supported, hz]
  simp only [supportedFieldPartition, id_eq, oneField_apply, Finset.prod_const_one,
      Finset.sum_const, Finset.card_empty, zero_nsmul]

theorem fieldPartition_local_control (I : PinningData V C)
    (hbase : fieldPartition I oneField ≠ 0) {B : ℕ} (hB : Fintype.card V ≤ B)
    {α : ℝ} (hα : 0 < α) (ℓ : V → C → ℂ)
    (hℓ : ∀ v c, ‖ℓ v c - 1‖ ≤ localFieldRadius B α) :
    ‖fieldPartition I ℓ / fieldPartition I oneField - 1‖ ≤ min (1 / 2) (α / 12) := by
  simpa only [fieldPartition_eq_supported, supportedFieldPartition, id_eq, oneField,
      Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one, one_div, le_inf_iff] using
    supportedFieldPartition_local_control (fieldSupport I) id
      (fieldSupport_nonempty_of_base_ne_zero I hbase) hB hα ℓ hℓ

theorem fieldLine_local_bound {B : ℕ} {α r : ℝ} (hr : r ≤ localFieldRadius B α)
    {d : V → C → ℂ} (hd : DirectionBound d) {z : ℂ} (hz : z ∈ Metric.ball 0 r)
    (v : V) (c : C) : ‖fieldLine d z v c - 1‖ ≤ localFieldRadius B α := by
  have hz' : ‖z‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  exact (fieldLine_dist_one_le hd z v c).trans (hz'.le.trans hr)

theorem bounded_fieldCurve_log_control (I : PinningData V C)
    (hbase : fieldPartition I oneField ≠ 0) {B : ℕ} (hB : Fintype.card V ≤ B)
    {α r : ℝ} (hα : 0 < α) (hr : r ≤ localFieldRadius B α)
    (d : V → C → ℂ) (hd : DirectionBound d) :
    principalResponseLog (fieldCurve I d) 0 0 = 0 ∧
      DifferentiableOn ℂ (principalResponseLog (fieldCurve I d) 0) (Metric.ball 0 r) ∧
      (∀ z ∈ Metric.ball 0 r, Complex.exp (principalResponseLog (fieldCurve I d) 0 z) =
        fieldCurve I d z / fieldCurve I d 0) ∧
      ∀ z ∈ Metric.ball 0 r, ‖principalResponseLog (fieldCurve I d) 0 z‖ ≤ α / 8 := by
  apply principalResponseLog_control
  · exact (fieldCurve_differentiable I d).differentiableOn
  · simpa only [fieldCurve, fieldLine_zero] using hbase
  · intro z hz
    change ‖fieldPartition I (fieldLine d z) / fieldPartition I (fieldLine d 0) - 1‖ ≤ _
    rw [fieldLine_zero]
    apply fieldPartition_local_control I hbase hB hα
    intro v c
    have hz' : ‖z‖ ≤ localFieldRadius B α := (by simpa only [Metric.mem_ball,
        dist_zero_right] using hz : ‖z‖ < r).le.trans hr
    simp only [fieldLine, add_sub_cancel_left, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hd v c) (norm_nonneg z)).trans (by simpa only [mul_one] using hz')

end Partition

section Separator
variable {U S O C : Type*} [Fintype U] [Fintype S] [Fintype O] [Fintype C]

def insideFieldSupport (I : PinningData (Vertex U S O) C) (ξ : S → C) : Finset (U → C) :=
  Finset.univ.filter (fun α => insideExponent I α ξ = 0)

theorem insideFieldWeight_eq_ite (I : PinningData (Vertex U S O) C)
    (ℓ : Vertex U S O → C → ℂ) (α : U → C) (ξ : S → C) :
    insideFieldWeight I ℓ α ξ = if insideExponent I α ξ = 0 then
      ∏ v : U ⊕ S, insideField ℓ v (Sum.elim α ξ v) else 0 := by
  simp only [insideFieldWeight, insideWeight_zero_eq]
  split_ifs <;> simp only [Complex.ofReal_one, one_mul, insideField, Fintype.prod_sum_type,
      insideEmbedding_inl, Sum.elim_inl, insideEmbedding_inr, Sum.elim_inr, Complex.ofReal_zero,
      zero_mul]

theorem insideFieldPartition_eq_supported (I : PinningData (Vertex U S O) C)
    (ℓ : Vertex U S O → C → ℂ) (ξ : S → C) :
    insideFieldPartition I ℓ ξ = supportedFieldPartition (insideFieldSupport I ξ)
      (fun α => Sum.elim α ξ) (insideField ℓ) := by
  simp only [insideFieldPartition, supportedFieldPartition, insideFieldSupport, Finset.sum_filter,
    insideFieldWeight_eq_ite]

theorem insideFieldPartition_zero_of_zero_at_one (I : PinningData (Vertex U S O) C)
    (ξ : S → C) (hz : insideFieldPartition I oneField ξ = 0) (ℓ : Vertex U S O → C → ℂ) :
    insideFieldPartition I ℓ ξ = 0 := by
  rw [insideFieldPartition_eq_supported, insideField_one] at hz
  rw [insideFieldPartition_eq_supported]
  exact supportedFieldPartition_zero_of_zero_at_one _ _ hz _

theorem insideFieldSupport_nonempty_of_base_ne_zero (I : PinningData (Vertex U S O) C)
    (ξ : S → C) (hbase : insideFieldPartition I oneField ξ ≠ 0) :
    (insideFieldSupport I ξ).Nonempty := by
  apply Finset.nonempty_iff_ne_empty.mpr
  intro hz
  apply hbase
  rw [insideFieldPartition_eq_supported, hz]
  simp only [supportedFieldPartition, insideField_one, oneField_apply, Finset.prod_const_one,
      Finset.sum_const, Finset.card_empty, zero_nsmul]

theorem insideFieldPartition_local_control (I : PinningData (Vertex U S O) C)
    (ξ : S → C) (hbase : insideFieldPartition I oneField ξ ≠ 0)
    {B : ℕ} (hB : Fintype.card U + Fintype.card S ≤ B) {α : ℝ} (hα : 0 < α)
    (ℓ : Vertex U S O → C → ℂ)
    (hℓ : ∀ v c, ‖ℓ v c - 1‖ ≤ localFieldRadius B α) :
    ‖insideFieldPartition I ℓ ξ / insideFieldPartition I oneField ξ - 1‖ ≤
      min (1 / 2) (α / 12) := by
  rw [insideFieldPartition_eq_supported, insideFieldPartition_eq_supported, insideField_one]
  exact supportedFieldPartition_local_control _ _
    (insideFieldSupport_nonempty_of_base_ne_zero I ξ hbase)
    (by simpa only [Fintype.card_sum] using hB) hα _ (fun v c => hℓ (insideEmbedding v) c)

def insideFieldLog (I : PinningData (Vertex U S O) C)
    (ℓ : Vertex U S O → C → ℂ) (ξ : S → C) : ℂ :=
  if insideFieldPartition I oneField ξ = 0 then 0
  else Complex.log (insideFieldPartition I ℓ ξ / insideFieldPartition I oneField ξ)

@[simp] theorem insideFieldLog_one (I : PinningData (Vertex U S O) C) (ξ : S → C) :
    insideFieldLog I oneField ξ = 0 := by
  unfold insideFieldLog
  split_ifs with hz
  · rfl
  · simp only [insideFieldPartition_one, Complex.log_div_self]

theorem insideFieldLog_bound (I : PinningData (Vertex U S O) C) (ξ : S → C)
    {B : ℕ} (hB : Fintype.card U + Fintype.card S ≤ B) {α : ℝ} (hα : 0 < α)
    (ℓ : Vertex U S O → C → ℂ)
    (hℓ : ∀ v c, ‖ℓ v c - 1‖ ≤ localFieldRadius B α) :
    ‖insideFieldLog I ℓ ξ‖ ≤ α / 8 := by
  unfold insideFieldLog
  split_ifs with hz
  · simp only [norm_zero]
    positivity
  · have hc := insideFieldPartition_local_control I ξ hz hB hα ℓ hℓ
    have hl := Complex.norm_log_one_add_half_le_self (hc.trans (min_le_left _ _))
    simp only [add_sub_cancel] at hl
    have ha := hc.trans (min_le_right _ _)
    linarith

theorem insideFieldLog_exp_mul (I : PinningData (Vertex U S O) C) (ξ : S → C)
    {B : ℕ} (hB : Fintype.card U + Fintype.card S ≤ B) {α : ℝ} (hα : 0 < α)
    (ℓ : Vertex U S O → C → ℂ)
    (hℓ : ∀ v c, ‖ℓ v c - 1‖ ≤ localFieldRadius B α) :
    insideFieldPartition I oneField ξ * Complex.exp (insideFieldLog I ℓ ξ) =
      insideFieldPartition I ℓ ξ := by
  by_cases hz : insideFieldPartition I oneField ξ = 0
  · rw [hz, zero_mul, insideFieldPartition_zero_of_zero_at_one I ξ hz ℓ]
  · have hc := insideFieldPartition_local_control I ξ hz hB hα ℓ hℓ
    have hslit := Complex.mem_slitPlane_of_norm_lt_one
      ((hc.trans (min_le_left _ _)).trans_lt (by norm_num))
    simp only [add_sub_cancel] at hslit
    rw [insideFieldLog, if_neg hz, Complex.exp_log (Complex.slitPlane_ne_zero hslit)]
    exact mul_div_cancel₀ _ hz

theorem insideFieldPartition_curve_differentiable (I : PinningData (Vertex U S O) C)
    (d : Vertex U S O → C → ℂ) (ξ : S → C) :
    Differentiable ℂ (fun z => insideFieldPartition I (fieldLine d z) ξ) := by
  have he : (fun z => insideFieldPartition I (fieldLine d z) ξ) =
      (fun z => supportedFieldPartition (insideFieldSupport I ξ)
        (fun α => Sum.elim α ξ) (insideField (fieldLine d z))) :=
    funext (fun z => insideFieldPartition_eq_supported I _ ξ)
  rw [he]
  unfold supportedFieldPartition
  apply Differentiable.fun_sum
  intro a _
  apply Differentiable.fun_finsetProd
  intro v _
  exact (differentiable_const (1 : ℂ)).add
    (differentiable_id.mul_const (d (insideEmbedding v) (Sum.elim a ξ v)))

theorem insideFieldLog_curve_differentiableOn (I : PinningData (Vertex U S O) C)
    (ξ : S → C) {B : ℕ} (hB : Fintype.card U + Fintype.card S ≤ B)
    {α r : ℝ} (hα : 0 < α) (hr : r ≤ localFieldRadius B α)
    (d : Vertex U S O → C → ℂ) (hd : DirectionBound d) :
    DifferentiableOn ℂ (fun z => insideFieldLog I (fieldLine d z) ξ) (Metric.ball 0 r) := by
  unfold insideFieldLog
  split_ifs with hz
  · exact differentiableOn_const _
  · apply ((insideFieldPartition_curve_differentiable I d ξ).differentiableOn.div_const _).clog
    intro z hzr
    have hc := insideFieldPartition_local_control I ξ hz hB hα (fieldLine d z)
      (fieldLine_local_bound hr hd hzr)
    have hs := Complex.mem_slitPlane_of_norm_lt_one
      ((hc.trans (min_le_left _ _)).trans_lt (by norm_num))
    simpa only [add_sub_cancel] using hs

@[simp] theorem insideFieldLog_curve_zero (I : PinningData (Vertex U S O) C)
    (d : Vertex U S O → C → ℂ) (ξ : S → C) :
    insideFieldLog I (fieldLine d 0) ξ = 0 := by rw [fieldLine_zero, insideFieldLog_one]

theorem insideFieldLog_curve_bound (I : PinningData (Vertex U S O) C)
    (ξ : S → C) {B : ℕ} (hB : Fintype.card U + Fintype.card S ≤ B)
    {α r : ℝ} (hα : 0 < α) (hr : r ≤ localFieldRadius B α)
    (d : Vertex U S O → C → ℂ) (hd : DirectionBound d)
    {z : ℂ} (hz : z ∈ Metric.ball 0 r) :
    ‖insideFieldLog I (fieldLine d z) ξ‖ ≤ α / 8 :=
  insideFieldLog_bound I ξ hB hα _ (fieldLine_local_bound hr hd hz)

theorem insideFieldLog_curve_exp_mul (I : PinningData (Vertex U S O) C)
    (ξ : S → C) {B : ℕ} (hB : Fintype.card U + Fintype.card S ≤ B)
    {α r : ℝ} (hα : 0 < α) (hr : r ≤ localFieldRadius B α)
    (d : Vertex U S O → C → ℂ) (hd : DirectionBound d)
    {z : ℂ} (hz : z ∈ Metric.ball 0 r) :
    insideFieldPartition I oneField ξ * Complex.exp (insideFieldLog I (fieldLine d z) ξ) =
      insideFieldPartition I (fieldLine d z) ξ :=
  insideFieldLog_exp_mul I ξ hB hα _ (fieldLine_local_bound hr hd hz)

end Separator
end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.PinningFamily
open PottsCI
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v
variable {C : Type v} [Fintype C]

theorem commonRemainder_mem (F : PinningFamily.{u, v} C)
    {O : Type u} [Fintype O] {I : PinningData (Option O) C} (hI : F.contains I) :
    F.contains (Component.optionCommonRemainderData I) := by
  convert F.cut_mem (F.optionMiddle_mem hI) (fun o => ¬ Component.optionInRootComponent I o) using 1
  congr 1

end
end ZeroFreeness.Potts.PinningFamily

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts ZeroFreeness.Potts.Component
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (priority := 3000) (A : Type*) : DecidableEq A := Classical.decEq A
set_option linter.unusedSectionVars false
universe u v
variable {U O : Type u} {C : Type v} [Fintype U] [Fintype O] [Fintype C]

theorem hardAdmissible_sum (I : PinningData (U ⊕ O) C) (hsep : Separated I)
    (σ : U → C) (τ : O → C) :
    I.HardAdmissible (Sum.elim σ τ) ↔
      (leftData I).HardAdmissible σ ∧ (rightData I).HardAdmissible τ := by
  constructor
  · intro h
    exact ⟨⟨fun u v huv => h.1 (.inl u) (.inl v) huv, fun u => h.2 (.inl u)⟩,
      ⟨fun u v huv => h.1 (.inr u) (.inr v) huv, fun u => h.2 (.inr u)⟩⟩
  · rintro ⟨hσ, hτ⟩
    refine ⟨?_, ?_⟩
    · intro u v huv
      rcases u with u | u <;> rcases v with v | v
      · exact hσ.1 u v huv
      · exact (hsep u v huv).elim
      · exact (hsep v u huv.symm).elim
      · exact hτ.1 u v huv
    · intro u
      rcases u with u | u
      · exact hσ.2 u
      · exact hτ.2 u

theorem sum_fieldWeight (I : PinningData (U ⊕ O) C) (hsep : Separated I)
    (ℓ : U ⊕ O → C → ℂ) (σ : U → C) (τ : O → C) :
    fieldWeight I ℓ (Sum.elim σ τ) =
      fieldWeight (leftData I) (fieldPull Sum.inl ℓ) σ *
        fieldWeight (rightData I) (fieldPull Sum.inr ℓ) τ := by
  unfold fieldWeight
  rw [hardAdmissible_sum I hsep]
  by_cases hσ : (leftData I).HardAdmissible σ <;>
    by_cases hτ : (rightData I).HardAdmissible τ <;>
    simp only [hσ, hτ, and_self, ↓reduceIte, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
        fieldPull, and_false, mul_zero, and_true, zero_mul]

theorem sum_fieldPartition (I : PinningData (U ⊕ O) C) (hsep : Separated I)
    (ℓ : U ⊕ O → C → ℂ) :
    fieldPartition I ℓ = fieldPartition (leftData I) (fieldPull Sum.inl ℓ) *
      fieldPartition (rightData I) (fieldPull Sum.inr ℓ) := by
  unfold fieldPartition
  trans ∑ p : (U → C) × (O → C), fieldWeight I ℓ (Sum.elim p.1 p.2)
  · exact Fintype.sum_equiv colouringEquiv _ _
      (fun σ => by congr 1; exact (colouringEquiv.left_inv σ).symm)
  simp only [Fintype.sum_prod_type, sum_fieldWeight I hsep]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]

theorem cut_fieldPartition {V : Type u} [Fintype V]
    (I : PinningData V C) (p : V → Prop)
    (hclosed : ∀ u, p u → ∀ w, I.graph.Adj u w → p w) (ℓ : V → C → ℂ) :
    fieldPartition I ℓ = fieldPartition (restrictData I p) (fieldPull Subtype.val ℓ) *
      fieldPartition (restrictData I (fun v => ¬ p v)) (fieldPull Subtype.val ℓ) := by
  rw [← fieldPartition_relabel I (cutEquiv p)]
  apply sum_fieldPartition
  intro u o hadj
  exact o.property (hclosed u.val u.property o.val hadj)

theorem optionChild_field_factorization (I : PinningData (Option O) C) (a : C)
    (ℓ : O → C → ℂ) :
    fieldPartition (optionChildData I a) ℓ =
      fieldPartition (optionComponentChildData I a) (fieldPull Subtype.val ℓ) *
        fieldPartition (optionCommonRemainderData I) (fieldPull Subtype.val ℓ) := by
  rw [cut_fieldPartition _ _ (optionInRootComponent_closed I a),
    optionChild_remainder_eq_common]
  rfl

theorem optionChild_curve_factorization (I : PinningData (Option O) C) (a : C)
    (d : O → C → ℂ) (z : ℂ) :
    fieldCurve (optionChildData I a) d z =
      fieldCurve (optionComponentChildData I a) (fieldPull Subtype.val d) z *
        fieldCurve (optionCommonRemainderData I) (fieldPull Subtype.val d) z :=
  optionChild_field_factorization I a (fieldLine d z)

theorem small_component_curve_response [Nonempty C]
    (F : PinningFamily.{u, v} C) (I : PinningData (Option O) C) (hI : F.contains I)
    {Δ B : ℕ} (hd : I.DegreeBound Δ) (hq : Δ + 1 ≤ Fintype.card C)
    (hB : Fintype.card (Component.RootComponent I.graph none) ≤ B)
    {α r : ℝ} (hα : 0 < α) (hr : 0 < r) (hrB : r ≤ localFieldRadius B α)
    (hNZ : SmallerCurvesNonzero F Δ (Fintype.card (Option O)) r)
    (d : Option O → C → ℂ) (hdir : DirectionBound d) : CurveRootResponses I d r α := by
  let d' := fieldPull some d
  have hE : CurveNonzeroOn (optionCommonRemainderData I) (fieldPull Subtype.val d') r :=
    hNZ _ (F.commonRemainder_mem hI) (optionCommonRemainderData_degreeBound I hd)
      (optionCommonRemainder_card_lt_parent I) _ ((hdir.pull some).pull _)
  have hlocal (a : C) := bounded_fieldCurve_log_control (optionComponentChildData I a)
    (fieldPartition_one_ne_zero _ (optionComponentChildData_degreeBound I hd a) hq)
    ((optionComponentChild_card_le I).trans hB) hα hrB
    (fieldPull Subtype.val d') ((hdir.pull some).pull _)
  let L (a : C) := principalResponseLog
    (fieldCurve (optionComponentChildData I a) (fieldPull Subtype.val d')) 0
  intro a b
  refine ⟨fun z => L a z - L b z, ?_, (hlocal a).2.1.sub (hlocal b).2.1, ?_, ?_⟩
  · simp only [L, (hlocal a).1, (hlocal b).1, sub_self]
  · intro z hz
    rw [Complex.exp_sub, (hlocal a).2.2.1 z hz, (hlocal b).2.2.1 z hz]
    simp only [optionChild_curve_factorization]
    rw [mul_div_mul_comm, mul_div_mul_comm]
    exact (mul_div_mul_right _ _ (div_ne_zero (hE z hz) (hE 0 (Metric.mem_ball_self hr)))).symm
  · intro z hz
    exact (norm_sub_le _ _).trans (by linarith [(hlocal a).2.2.2 z hz, (hlocal b).2.2.2 z hz])

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {O C : Type*} [Fintype O] [Fintype C]

def optionJoin (a : C) (σ : O → C) : Option O → C := Option.elim' a σ

def optionColouringEquiv : (Option O → C) ≃ C × (O → C) where
  toFun σ := (σ none, fun o => σ (some o))
  invFun p := optionJoin p.1 p.2
  left_inv σ := by funext o; cases o <;> rfl
  right_inv _ := rfl

theorem hardAdmissible_optionJoin (I : PinningData (Option O) C) (a : C) (σ : O → C) :
    I.HardAdmissible (optionJoin a σ) ↔
      I.boundaryCount none a = 0 ∧ (optionChildData I a).HardAdmissible σ := by
  constructor
  · intro h
    refine ⟨h.2 none, ⟨?_, ?_⟩⟩
    · intro u v huv
      exact h.1 (some u) (some v) huv
    · intro o
      rw [optionChildData_count]
      have hb := h.2 (some o)
      change I.boundaryCount (some o) (σ o) = 0 at hb
      rw [hb, zero_add]
      exact if_neg (fun hh => (h.1 none (some o) hh.1) hh.2.symm)
  · rintro ⟨hroot, hchild⟩
    have hb (o : O) : I.boundaryCount (some o) (σ o) = 0 := by
      have h := hchild.2 o
      rw [optionChildData_count] at h
      omega
    have hc (o : O) (hadj : I.graph.Adj none (some o)) : a ≠ σ o := by
      intro he
      have h := hchild.2 o
      rw [optionChildData_count, if_pos ⟨hadj, he.symm⟩] at h
      omega
    refine ⟨?_, ?_⟩
    · intro u v huv
      cases u with
      | none =>
        cases v with
        | none => exact (I.graph.loopless.irrefl none huv).elim
        | some v => exact hc v huv
      | some u =>
        cases v with
        | none => exact (hc u huv.symm).symm
        | some v => exact hchild.1 u v huv
    · intro o
      cases o with
      | none => exact hroot
      | some o => exact hb o

theorem option_fieldWeight (I : PinningData (Option O) C)
    (ℓ : Option O → C → ℂ) (a : C) (σ : O → C) :
    fieldWeight I ℓ (optionJoin a σ) =
      (if I.boundaryCount none a = 0 then ℓ none a else 0) *
        fieldWeight (optionChildData I a) (fun o => ℓ (some o)) σ := by
  unfold fieldWeight
  rw [hardAdmissible_optionJoin]
  by_cases hr : I.boundaryCount none a = 0 <;>
    by_cases hc : (optionChildData I a).HardAdmissible σ <;>
    simp only [hr, hc, and_self, ↓reduceIte, optionJoin, Fintype.prod_option, Option.elim'_none,
        Option.elim'_some, and_false, mul_zero, and_true, zero_mul]

theorem option_parent_fieldPartition (I : PinningData (Option O) C)
    (ℓ : Option O → C → ℂ) :
    fieldPartition I ℓ =
      ∑ a : C, (if I.boundaryCount none a = 0 then ℓ none a else 0) *
        fieldPartition (optionChildData I a) (fun o => ℓ (some o)) := by
  unfold fieldPartition
  have he : (∑ σ : Option O → C, fieldWeight I ℓ σ) =
      ∑ p : C × (O → C), fieldWeight I ℓ (optionJoin p.1 p.2) := by
    exact Fintype.sum_equiv (optionColouringEquiv (O := O) (C := C))
      (fun σ => fieldWeight I ℓ σ)
      (fun p => fieldWeight I ℓ (optionJoin p.1 p.2))
      (fun σ => by congr 1; exact (optionColouringEquiv.left_inv σ).symm)
  have hp : (∑ p : C × (O → C), fieldWeight I ℓ (optionJoin p.1 p.2)) =
      ∑ a : C, (if I.boundaryCount none a = 0 then ℓ none a else 0) *
        ∑ σ : O → C, fieldWeight (optionChildData I a) (fun o => ℓ (some o)) σ := by
    rw [Fintype.sum_prod_type]
    simp_rw [option_fieldWeight, Finset.mul_sum]
  convert he.trans hp using 1
  congr 2
  exact Subsingleton.elim _ _

theorem option_parent_fieldPartition_allowed (I : PinningData (Option O) C)
    (ℓ : Option O → C → ℂ) :
    fieldPartition I ℓ =
      ∑ a ∈ Finset.univ.filter (fun a => I.boundaryCount none a = 0),
        ℓ none a * fieldPartition (optionChildData I a) (fun o => ℓ (some o)) := by
  rw [option_parent_fieldPartition, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp_all

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

theorem field_mul_exp_re_pos (ℓ L : ℂ)
    (hfield : ‖ℓ - 1‖ < (1 / 2 : ℝ)) (hlog : ‖L‖ ≤ (1 / 4 : ℝ)) :
    0 < (ℓ * Complex.exp L).re := by
  have he := ZeroFreeness.norm_exp_sub_one_le_third L hlog
  have hn : ‖Complex.exp L‖ ≤ (4 / 3 : ℝ) := by
    calc
      ‖Complex.exp L‖ = ‖(Complex.exp L - 1) + 1‖ := by congr 1; ring
      _ ≤ ‖Complex.exp L - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 4 / 3 := by norm_num at *; linarith
  have hdist : ‖ℓ * Complex.exp L - 1‖ < 1 := by
    calc
      ‖ℓ * Complex.exp L - 1‖ =
          ‖(ℓ - 1) * Complex.exp L + (Complex.exp L - 1)‖ := by congr 1; ring
      _ ≤ ‖ℓ - 1‖ * ‖Complex.exp L‖ + ‖Complex.exp L - 1‖ := by
        simpa only [norm_mul] using norm_add_le ((ℓ - 1) * Complex.exp L) (Complex.exp L - 1)
      _ ≤ ‖ℓ - 1‖ * (4 / 3) + 1 / 3 :=
        add_le_add (mul_le_mul_of_nonneg_left hn (norm_nonneg _)) he
      _ < 1 := by linarith
  have hre := Complex.re_le_norm (1 - ℓ * Complex.exp L)
  rw [norm_sub_rev] at hre
  simp only [Complex.sub_re, Complex.one_re] at hre
  linarith

variable {O C : Type*} [Fintype O] [Fintype C] [Nonempty C]

theorem option_field_nonzero_of_child_logs (I : PinningData (Option O) C)
    {Δ : ℕ} (hd : I.DegreeBound Δ) (hq : Δ + 1 ≤ Fintype.card C)
    (ℓ : Option O → C → ℂ)
    (hfield : ∀ c, ‖ℓ none c - 1‖ < (1 / 2 : ℝ))
    (hchild : ∀ c, fieldPartition (optionChildData I c) (fun o => ℓ (some o)) ≠ 0)
    (hlogs : ∀ a b : C, ∃ L : ℂ,
      Complex.exp L =
        (fieldPartition (optionChildData I a) (fun o => ℓ (some o)) /
          fieldPartition (optionChildData I a) oneField) /
        (fieldPartition (optionChildData I b) (fun o => ℓ (some o)) /
          fieldPartition (optionChildData I b) oneField) ∧ ‖L‖ ≤ (1 / 4 : ℝ)) :
    fieldPartition I ℓ ≠ 0 := by
  obtain ⟨anchor, hanchor⟩ := option_exists_zero_root_boundary I hd hq
  choose L hexp hnorm using fun c => hlogs c anchor
  let Z (c : C) : ℝ := (optionChildData I c).partition 0
  have hZ (c : C) : 0 < Z c :=
    partition_zero_pos_of_succ_le _ (optionChildData_degreeBound I hd c) hq
  have hZne (c : C) : (Z c : ℂ) ≠ 0 := by exact_mod_cast (hZ c).ne'
  dsimp [Z] at hZne
  let A := fieldPartition (optionChildData I anchor) (fun o => ℓ (some o)) / (Z anchor : ℂ)
  have hA : A ≠ 0 := div_ne_zero (hchild anchor) (hZne anchor)
  have hr (c : C) : fieldPartition (optionChildData I c) (fun o => ℓ (some o)) =
      A * ((Z c : ℂ) * Complex.exp (L c)) := by
    rw [hexp c]
    simp only [fieldPartition_one]
    dsimp [A, Z]
    field_simp [(hZne c), (hZne anchor), hchild anchor]
  let S := Finset.univ.filter (fun c => I.boundaryCount none c = 0)
  let Q : ℂ := ∑ c ∈ S, (Z c : ℂ) * (ℓ none c * Complex.exp (L c))
  have hQre : 0 < Q.re := by
    dsimp [Q]
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    apply Finset.sum_pos
    · intro c _
      exact mul_pos (hZ c) (field_mul_exp_re_pos _ _ (hfield c) (hnorm c))
    · exact ⟨anchor, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hanchor⟩⟩
  have hQ : Q ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hQre
    exact (lt_irrefl 0) hQre
  have he : fieldPartition I ℓ = A * Q := by
    rw [option_parent_fieldPartition_allowed]
    dsimp [Q, S]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [hr c]
    ring
  rw [he]
  exact mul_ne_zero hA hQ

theorem curveNonzeroOn_of_child_responses (I : PinningData (Option O) C)
    {Δ : ℕ} (hd : I.DegreeBound Δ) (hq : Δ + 1 ≤ Fintype.card C)
    (d : Option O → C → ℂ) (hdir : DirectionBound d)
    {r α : ℝ} (hr : r ≤ 1 / 2) (hα : α ≤ 1 / 16)
    (hchild : ∀ c, CurveNonzeroOn (optionChildData I c) (fieldPull some d) r)
    (hresponse : CurveRootResponses I d r α) : CurveNonzeroOn I d r := by
  intro z hz
  have hz' : ‖z‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  apply option_field_nonzero_of_child_logs I hd hq (fieldLine d z)
  · intro c
    exact (fieldLine_dist_one_le hdir z none c).trans_lt (hz'.trans_le hr)
  · intro c
    exact hchild c z hz
  · intro a b
    obtain ⟨L, _, _, he, hL⟩ := hresponse a b
    refine ⟨L z, ?_, (hL z hz).trans (by linarith)⟩
    convert he z hz using 1
    simp only [fieldCurve, fieldLine_zero]
    congr 3

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.Separator
open PottsCI
noncomputable section
attribute [local instance] Classical.propDecidable
variable {U S O C : Type*} [Fintype U] [Fintype S] [Fintype O] [Fintype C]

end
end ZeroFreeness.Potts.Separator

namespace ZeroFreeness.Potts.PinningFamily
open PottsCI PottsCI.FinDist Separator OptionBFS
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] optionBFSMarginalInsideEq optionBFSMarginalShellEq
  optionBFSMarginalOutsideEq optionBFSMarginalInsideFintype optionBFSMarginalOutsideFintype
universe u v
variable {O : Type u} {C : Type v} [Fintype O] [Fintype C] [Nonempty C]
local instance (priority := 2000) : DecidableEq (Option O) := Classical.decEq _

omit [Nonempty C] in

theorem childSplit_mem (F : PinningFamily.{u, v} C)
    {I : PinningData (Option O) C} (hI : F.contains I) (a : C) (k : ℕ) :
    F.contains (childSplit I a k) :=
  F.relabel_mem (F.optionChild_mem hI a) (childEquiv I.graph k)

end
end ZeroFreeness.Potts.PinningFamily

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts ZeroFreeness.Potts.Separator ZeroFreeness.Potts.OptionBFS
noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] optionBFSMarginalInsideEq optionBFSMarginalShellEq
  optionBFSMarginalOutsideEq optionBFSMarginalInsideFintype optionBFSMarginalOutsideFintype
set_option linter.unusedSectionVars false
universe u v
variable {O : Type u} {C : Type v} [Fintype O] [Fintype C]
local instance (priority := 2000) : DecidableEq (Option O) := Classical.decEq _

theorem fieldPull_childEquiv_symm (I : PinningData (Option O) C) (k : ℕ)
    (ℓ : Option O → C → ℂ) :
    fieldPull (childEquiv I.graph k).symm (fieldPull some ℓ) =
      fieldPull (parentValue I.graph k) ℓ := by
  funext w c
  change ℓ (some ((childEquiv I.graph k).symm w)) c = _
  rw [some_childEquiv_symm, unsplit_parentEmbedding]
  rfl

theorem fieldPartition_childSplit (I : PinningData (Option O) C) (a : C) (k : ℕ)
    (ℓ : Option O → C → ℂ) :
    fieldPartition (childSplit I a k) (fieldPull (parentValue I.graph k) ℓ) =
      fieldPartition (optionChildData I a) (fieldPull some ℓ) := by
  rw [← fieldPull_childEquiv_symm]
  exact fieldPartition_relabel (optionChildData I a) (childEquiv I.graph k) _

theorem fieldCurve_childSplit (I : PinningData (Option O) C) (a : C) (k : ℕ)
    (d : Option O → C → ℂ) (z : ℂ) :
    fieldCurve (childSplit I a k) (fieldPull (parentValue I.graph k) d) z =
      fieldCurve (optionChildData I a) (fieldPull some d) z :=
  fieldPartition_childSplit I a k (fieldLine d z)

@[simp] theorem exteriorField_fieldLine {U S : Type*} [Fintype U] [Fintype S]
    (d : Separator.Vertex U S O → C → ℂ) (z : ℂ) :
    exteriorField (fieldLine d z) = fieldLine (exteriorField d) z := rfl

theorem fieldCurve_unpinnedExterior {U S : Type*} [Fintype U] [Fintype S]
    (I : PinningData (Separator.Vertex U S O) C) (d : Separator.Vertex U S O → C → ℂ)
    (ξ : S → C) (s : S) (a : C) (z : ℂ) :
    fieldCurve (optionChildData (unpinnedExteriorData I ξ s) a)
        (fieldPull some (fieldPull (unpinShellEmbedding s) d)) z =
      fieldCurve (exteriorData I (Function.update ξ s a)) (exteriorField d) z := by
  rw [optionChildData_unpinnedExterior]
  rfl

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts ZeroFreeness.Potts.Separator ZeroFreeness.Potts.OptionBFS
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {U S O C : Type*} [Fintype U] [Fintype S] [Fintype O] [Fintype C]

theorem exterior_logs_lipschitz_of_actual_repinning_responses
    (I : PinningData (Separator.Vertex U S O) C)
    (d : Separator.Vertex U S O → C → ℂ)
    {r α : ℝ} (hr : 0 < r) (h : (S → C) → ℂ → ℂ)
    (hzero : ∀ ξ, h ξ 0 = 0)
    (hdiff : ∀ ξ, DifferentiableOn ℂ (h ξ) (Metric.ball 0 r))
    (hexp : ∀ ξ, ∀ z ∈ Metric.ball 0 r,
      Complex.exp (h ξ z) = fieldCurve (exteriorData I ξ) (exteriorField d) z /
        fieldCurve (exteriorData I ξ) (exteriorField d) 0)
    (hroot : ∀ (ξ : S → C) (s : S), CurveRootResponses
      (unpinnedExteriorData I ξ s) (fieldPull (unpinShellEmbedding s) d) r α) :
    ∀ z ∈ Metric.ball 0 r, ∀ ξ ξ' : S → C,
      ‖h ξ z - h ξ' z‖ ≤ α * ham ξ ξ' := by
  have hstep (ξ : S → C) (s : S) (a : C) :
      ∀ z ∈ Metric.ball 0 r, ‖h (Function.update ξ s a) z - h ξ z‖ ≤ α := by
    obtain ⟨L, hLzero, hLdiff, hLexp, hLbound⟩ := hroot ξ s a (ξ s)
    have hEq : Set.EqOn (fun z => h (Function.update ξ s a) z - h ξ z) L (Metric.ball 0 r) := by
      apply logs_eq_on_ball_of_exp_eq hr _ L ((hdiff _).sub (hdiff ξ)) hLdiff
      · intro z hz
        change Complex.exp (h (Function.update ξ s a) z - h ξ z) = Complex.exp (L z)
        rw [Complex.exp_sub, hexp _ z hz, hexp _ z hz, hLexp z hz]
        simp only [fieldCurve_unpinnedExterior, Function.update_eq_self]
      · change h (Function.update ξ s a) 0 - h ξ 0 = L 0
        rw [hzero, hzero, sub_self, hLzero]
    intro z hz
    rw [show h (Function.update ξ s a) z - h ξ z = L z from hEq hz]
    exact hLbound z hz
  intro z hz ξ ξ'
  exact norm_sub_le_ham_of_coordinates (fun η => h η z) (fun η s a => hstep η s a z hz) ξ ξ'

end
end ZeroFreeness.LeeYang

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts ZeroFreeness.Potts.Separator ZeroFreeness.Potts.OptionBFS
noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] optionBFSMarginalInsideEq optionBFSMarginalShellEq
  optionBFSMarginalOutsideEq optionBFSMarginalInsideFintype optionBFSMarginalOutsideFintype
universe u v
variable {O : Type u} {C : Type v} [Fintype O] [Fintype C]
local instance (priority := 2000) : DecidableEq (Option O) := Classical.decEq _

theorem childSplit_exterior_response_logs (F : PinningFamily.{u, v} C)
    (I : PinningData (Option O) C) (hI : F.contains I) (a : C)
    (d : Option O → C → ℂ) (hdir : DirectionBound d)
    {Δ : ℕ} (hd : I.DegreeBound Δ) (k : ℕ)
    (hs : Nonempty (BFS.Shell I.graph none k))
    {r α : ℝ} (hr : 0 < r)
    (hNZ : SmallerCurvesNonzero F Δ (Fintype.card (Option O)) r)
    (hRoot : SmallerCurveResponses F Δ (Fintype.card (Option O)) r α) :
    ∃ h : (BFS.Shell I.graph none k → C) → ℂ → ℂ,
      (∀ ξ, h ξ 0 = 0) ∧
      (∀ ξ, DifferentiableOn ℂ (h ξ) (Metric.ball 0 r)) ∧
      (∀ ξ, ∀ z ∈ Metric.ball 0 r, Complex.exp (h ξ z) =
        fieldCurve (exteriorData (childSplit I a k) ξ) (fieldPull Subtype.val d) z /
          fieldCurve (exteriorData (childSplit I a k) ξ) (fieldPull Subtype.val d) 0) ∧
      ∀ z ∈ Metric.ball 0 r, ∀ ξ ξ', ‖h ξ z - h ξ' z‖ ≤ α * ham ξ ξ' := by
  have hm := F.childSplit_mem hI a k
  have hsep := childSplit_separates I a k
  have hdegree := childSplit_degreeBound I a k hd
  have hnz (ξ : BFS.Shell I.graph none k → C) :
      CurveNonzeroOn (exteriorData (childSplit I a k) ξ) (fieldPull Subtype.val d) r :=
    hNZ _ (F.exterior_mem hm ξ) (exteriorData_degreeBound _ hsep hdegree ξ)
      (outside_card_lt_parent I.graph k) _ (hdir.pull Subtype.val)
  choose h hzero hdiff hexp using fun ξ => exists_curve_response_log _ _ hr (hnz ξ)
  refine ⟨h, hzero, hdiff, hexp, ?_⟩
  apply exterior_logs_lipschitz_of_actual_repinning_responses (childSplit I a k)
    (fieldPull (parentValue I.graph k) d) hr h hzero hdiff hexp
  intro ξ s
  exact hRoot (unpinnedExteriorData (childSplit I a k) ξ s) (F.unpinnedExterior_mem hm ξ s)
    (unpinnedExterior_degreeBound _ hdegree ξ s) (unpinOutside_card_lt_parent I.graph k hs)
    _ ((hdir.pull _).pull _)

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open scoped BigOperators
open PottsCI PottsCI.FinDist ZeroFreeness.Potts ZeroFreeness.Potts.Separator
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {U S O C : Type*} [Fintype U] [Fintype S] [Fintype O] [Fintype C]

theorem field_response_eq_exp_average (I : PinningData (Vertex U S O) C)
    (hi : Separates I) (hZ : 0 < I.partition 0) (ℓ : Vertex U S O → C → ℂ)
    (h eta : (S → C) → ℂ)
    (he : ∀ ξ, fieldPartition (exteriorData I ξ) oneField * Complex.exp (h ξ) =
      fieldPartition (exteriorData I ξ) (exteriorField ℓ))
    (hd : ∀ ξ, insideFieldPartition I oneField ξ * Complex.exp (eta ξ) =
      insideFieldPartition I ℓ ξ) :
    fieldPartition I ℓ / fieldPartition I oneField =
      expectComplex (ZeroFreeness.Potts.Separator.shellMarginal I 0 le_rfl hZ) (fun ξ => Complex.exp (h ξ + eta ξ)) := by
  rw [fieldPartition_separator I hi, fieldPartition_one, Finset.sum_div]
  unfold expectComplex
  apply Finset.sum_congr rfl
  intro ξ _
  rw [shellMarginal_apply I hi, exteriorPartition_eq_real_partition I hi]
  rw [← hd ξ, ← he ξ, insideFieldPartition_one, fieldPartition_one]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.exp_add]
  ring_nf
  congr!

theorem field_separator_control [Nonempty C]
    (I J : PinningData (Vertex U S O) C) (hi : Separates I) (hj : Separates J)
    (hcommon : ∀ ξ, exteriorData I ξ = exteriorData J ξ)
    (hZI : 0 < I.partition 0) (hZJ : 0 < J.partition 0)
    {B : ℕ} (hB : Fintype.card U + Fintype.card S ≤ B)
    {α r : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hr : r ≤ localFieldRadius B α)
    (d : Vertex U S O → C → ℂ) (hd : DirectionBound d)
    (h : (S → C) → ℂ → ℂ)
    (hh : ∀ ξ, DifferentiableOn ℂ (h ξ) (Metric.ball 0 r)) (hh0 : ∀ ξ, h ξ 0 = 0)
    (hexp : ∀ z ∈ Metric.ball 0 r, ∀ ξ, Complex.exp (h ξ z) =
      fieldCurve (exteriorData I ξ) (fieldPull outsideEmbedding d) z /
        fieldCurve (exteriorData I ξ) (fieldPull outsideEmbedding d) 0)
    (hlip : ∀ z ∈ Metric.ball 0 r, ∀ ξ ξ', ‖h ξ z - h ξ' z‖ ≤ α * ham ξ ξ')
    (hosc : ∀ z ∈ Metric.ball 0 r, ∀ ξ ξ', ‖h ξ z - h ξ' z‖ ≤ (1 / 8 : ℝ)) :
    let μ := ZeroFreeness.Potts.Separator.shellMarginal I 0 le_rfl hZI
    let ν := ZeroFreeness.Potts.Separator.shellMarginal J 0 le_rfl hZJ
    (CurveNonzeroOn I d r ∧ CurveNonzeroOn J d r) ∧
      HasSmallResponseLog (fieldCurve I d) (fieldCurve J d) 0 r
        (2 * α * W ham μ ν + α / 2) := by
  dsimp only
  let μ := ZeroFreeness.Potts.Separator.shellMarginal I 0 le_rfl hZI
  let ν := ZeroFreeness.Potts.Separator.shellMarginal J 0 le_rfl hZJ
  let eta : (S → C) → ℂ → ℂ := fun ξ z => insideFieldLog I (fieldLine d z) ξ
  let theta : (S → C) → ℂ → ℂ := fun ξ z => insideFieldLog J (fieldLine d z) ξ
  let anchor : S → C := fun _ => Classical.choice (inferInstance : Nonempty C)
  have hdelta : α / 8 ∈ Set.Icc (0 : ℝ) (1 / 8) := by constructor <;> linarith
  have heta (ξ : S → C) : DifferentiableOn ℂ (eta ξ) (Metric.ball 0 r) :=
    insideFieldLog_curve_differentiableOn I ξ hB hα hr d hd
  have htheta (ξ : S → C) : DifferentiableOn ℂ (theta ξ) (Metric.ball 0 r) :=
    insideFieldLog_curve_differentiableOn J ξ hB hα hr d hd
  have heta0 (ξ : S → C) : eta ξ 0 = 0 := insideFieldLog_curve_zero I d ξ
  have htheta0 (ξ : S → C) : theta ξ 0 = 0 := insideFieldLog_curve_zero J d ξ
  have hbeta (z : ℂ) (hz : z ∈ Metric.ball 0 r) (ξ : S → C) : ‖eta ξ z‖ ≤ α / 8 :=
    insideFieldLog_curve_bound I ξ hB hα hr d hd hz
  have hbtheta (z : ℂ) (hz : z ∈ Metric.ball 0 r) (ξ : S → C) : ‖theta ξ z‖ ≤ α / 8 :=
    insideFieldLog_curve_bound J ξ hB hα hr d hd hz
  have heI (z : ℂ) (hz : z ∈ Metric.ball 0 r) (ξ : S → C) :
      fieldPartition (exteriorData I ξ) oneField * Complex.exp (h ξ z) =
        fieldPartition (exteriorData I ξ) (exteriorField (fieldLine d z)) := by
    have he := hexp z hz ξ
    simp only [fieldCurve, fieldLine_zero] at he
    change Complex.exp (h ξ z) =
      fieldPartition (exteriorData I ξ) (exteriorField (fieldLine d z)) /
        fieldPartition (exteriorData I ξ) oneField at he
    have hn : fieldPartition (exteriorData I ξ) oneField ≠ 0 := by
      intro hz0
      rw [hz0, div_zero] at he
      exact Complex.exp_ne_zero _ he
    rw [he]
    exact mul_div_cancel₀ _ hn
  have heJ (z : ℂ) (hz : z ∈ Metric.ball 0 r) (ξ : S → C) :
      fieldPartition (exteriorData J ξ) oneField * Complex.exp (h ξ z) =
        fieldPartition (exteriorData J ξ) (exteriorField (fieldLine d z)) := by
    simpa only [hcommon ξ] using heI z hz ξ
  have hri (z : ℂ) (hz : z ∈ Metric.ball 0 r) :
      fieldCurve I d z / fieldCurve I d 0 =
        expectComplex μ (fun ξ => Complex.exp (h ξ z + eta ξ z)) := by
    simpa only [fieldCurve, fieldLine_zero] using
      field_response_eq_exp_average I hi hZI (fieldLine d z) (fun ξ => h ξ z) (fun ξ => eta ξ z)
        (heI z hz) (fun ξ => insideFieldLog_curve_exp_mul I ξ hB hα hr d hd hz)
  have hrj (z : ℂ) (hz : z ∈ Metric.ball 0 r) :
      fieldCurve J d z / fieldCurve J d 0 =
        expectComplex ν (fun ξ => Complex.exp (h ξ z + theta ξ z)) := by
    simpa only [fieldCurve, fieldLine_zero] using
      field_response_eq_exp_average J hj hZJ (fieldLine d z) (fun ξ => h ξ z) (fun ξ => theta ξ z)
        (heJ z hz) (fun ξ => insideFieldLog_curve_exp_mul J ξ hB hα hr d hd hz)
  have hp (z : ℂ) (hz : z ∈ Metric.ball 0 r) :=
    paper_complex_average_with_anchor μ ν (fun ξ => h ξ z) (fun ξ => eta ξ z)
      (fun ξ => theta ξ z) ham hα.le hdelta (hlip z hz) (hosc z hz)
      (hbeta z hz) (hbtheta z hz) anchor
  refine ⟨⟨?_, ?_⟩, analyticCenteredLog μ ν h eta theta anchor, ?_, ?_, ?_, ?_⟩
  · intro z hz hz0
    have hn := (hp z hz).1
    rw [← hri z hz, hz0, zero_div] at hn
    exact hn rfl
  · intro z hz hz0
    have hn := (hp z hz).2.1
    rw [← hrj z hz, hz0, zero_div] at hn
    exact hn rfl
  · exact analyticCenteredLog_zero μ ν h eta theta anchor 0 hh0 heta0 htheta0
  · exact analyticCenteredLog_differentiable μ ν h eta theta anchor _ hh heta htheta hosc
      (fun z hz ξ => (hbeta z hz ξ).trans hdelta.2)
      (fun z hz ξ => (hbtheta z hz ξ).trans hdelta.2)
  · intro z hz
    rw [hri z hz, hrj z hz]
    exact (hp z hz).2.2.1
  · intro z hz
    simpa only [analyticCenteredLog, μ, ν, show 4 * (α / 8) = α / 2 by ring] using
      (hp z hz).2.2.2

theorem exists_field_separator_quotient_log [Nonempty C]
    (I J : PinningData (Vertex U S O) C) (hi : Separates I) (hj : Separates J)
    (hcommon : ∀ ξ, exteriorData I ξ = exteriorData J ξ)
    (hZI : 0 < I.partition 0) (hZJ : 0 < J.partition 0)
    {B : ℕ} (hB : Fintype.card U + Fintype.card S ≤ B)
    {α r : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hr : r ≤ localFieldRadius B α)
    (d : Vertex U S O → C → ℂ) (hd : DirectionBound d)
    (h : (S → C) → ℂ → ℂ)
    (hh : ∀ ξ, DifferentiableOn ℂ (h ξ) (Metric.ball 0 r)) (hh0 : ∀ ξ, h ξ 0 = 0)
    (hexp : ∀ z ∈ Metric.ball 0 r, ∀ ξ, Complex.exp (h ξ z) =
      fieldCurve (exteriorData I ξ) (fieldPull outsideEmbedding d) z /
        fieldCurve (exteriorData I ξ) (fieldPull outsideEmbedding d) 0)
    (hlip : ∀ z ∈ Metric.ball 0 r, ∀ ξ ξ', ‖h ξ z - h ξ' z‖ ≤ α * ham ξ ξ')
    (hosc : ∀ z ∈ Metric.ball 0 r, ∀ ξ ξ', ‖h ξ z - h ξ' z‖ ≤ (1 / 8 : ℝ)) :
    HasSmallResponseLog (fieldCurve I d) (fieldCurve J d) 0 r
      (2 * α * W ham (ZeroFreeness.Potts.Separator.shellMarginal I 0 le_rfl hZI) (ZeroFreeness.Potts.Separator.shellMarginal J 0 le_rfl hZJ) + α / 2) :=
  (field_separator_control I J hi hj hcommon hZI hZJ hB hα hα1 hr d hd h hh hh0 hexp hlip hosc).2

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI PottsCI.FinDist ZeroFreeness.Potts ZeroFreeness.Potts.Separator ZeroFreeness.Potts.OptionBFS
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] optionBFSMarginalInsideEq optionBFSMarginalShellEq
  optionBFSMarginalOutsideEq optionBFSMarginalInsideFintype optionBFSMarginalOutsideFintype
universe u v
variable {O : Type u} {C : Type v} [Fintype O] [Fintype C] [Nonempty C]
local instance (priority := 2000) : DecidableEq (Option O) := Classical.decEq _

theorem bfs_curve_response_step (F : PinningFamily.{u, v} C)
    (I : PinningData (Option O) C) (hI : F.contains I) (a b : C)
    {Δ L B : ℕ} (hd : I.DegreeBound Δ) (hq : Δ + 1 ≤ Fintype.card C) (hL : 0 < L)
    (hB : (∑ j ∈ Finset.range (L + 2), Δ ^ j) ≤ B)
    (hlarge : B < Fintype.card (RootComponent I.graph))
    {r α cost : ℝ} (hr : 0 < r) (hrB : r ≤ localFieldRadius B α)
    (ha : 0 < α) (ha1 : α ≤ 1) (haB : α * (B : ℝ) ≤ 1 / 8)
    (hcost : 64 * cost ≤ (L : ℝ))
    (hCI : W ham
      ((optionChildData I a).gibbs 0 le_rfl
        (partition_zero_pos_of_succ_le _ (optionChildData_degreeBound I hd a) hq))
      ((optionChildData I b).gibbs 0 le_rfl
        (partition_zero_pos_of_succ_le _ (optionChildData_degreeBound I hd b) hq)) ≤ cost)
    (hNZ : SmallerCurvesNonzero F Δ (Fintype.card (Option O)) r)
    (hRoot : SmallerCurveResponses F Δ (Fintype.card (Option O)) r α)
    (d : Option O → C → ℂ) (hdir : DirectionBound d) :
    HasSmallResponseLog (fieldCurve (optionChildData I a) (fieldPull some d))
      (fieldCurve (optionChildData I b) (fieldPull some d)) 0 r α := by
  obtain ⟨k, hk, hkL, hW⟩ := exists_low_childGibbsShellLaw_of_ci I a b 0 le_rfl _ _ hL hCI
  have hs := shell_nonempty_of_component_card_gt_bound I Δ (L + 1) B hd
    (by simpa only [Nat.add_assoc] using hB) hlarge k (by omega)
  have hcard := inside_shell_card_le_bound I hd hB k hkL
  have hda := childSplit_degreeBound I a k hd
  have hdb := childSplit_degreeBound I b k hd
  have hsa := childSplit_separates I a k
  have hsb := childSplit_separates I b k
  obtain ⟨h, hzero, hdiff, hexp, hlip⟩ :=
    childSplit_exterior_response_logs F I hI a d hdir hd k hs hr hNZ hRoot
  have hosc (z : ℂ) (hz : z ∈ Metric.ball 0 r)
      (ξ ξ' : BFS.Shell I.graph none k → C) : ‖h ξ z - h ξ' z‖ ≤ (1 / 8 : ℝ) := by
    apply (hlip z hz ξ ξ').trans
    apply le_trans (mul_le_mul_of_nonneg_left (ham_le_card ξ ξ') ha.le)
    have hsB : Fintype.card (BFS.Shell I.graph none k) ≤ B := by omega
    have hsB' : (Fintype.card (BFS.Shell I.graph none k) : ℝ) ≤ B := by exact_mod_cast hsB
    exact (mul_le_mul_of_nonneg_left hsB' ha.le).trans haB
  have hcommon (ξ : BFS.Shell I.graph none k → C) :
      exteriorData (childSplit I a k) ξ = exteriorData (childSplit I b k) ξ := by
    rw [childSplit_exterior_eq_parent, childSplit_exterior_eq_parent]
  have hZA := partition_zero_pos_of_succ_le (childSplit I a k) hda hq
  have hZB := partition_zero_pos_of_succ_le (childSplit I b k) hdb hq
  obtain ⟨H, hH0, hHD, hHE, hHB⟩ := exists_field_separator_quotient_log
    (childSplit I a k) (childSplit I b k) hsa hsb hcommon hZA hZB hcard
    ha ha1 hrB (fieldPull (parentValue I.graph k) d) (hdir.pull _) h
    hdiff hzero (fun z hz ξ => hexp ξ z hz) hlip hosc
  refine ⟨H, hH0, hHD, ?_, ?_⟩
  · intro z hz
    simpa only [fieldCurve_childSplit] using hHE z hz
  · intro z hz
    apply (hHB z hz).trans
    have hw := positive_shell_budget_closes hL hcost ha.le hW (le_refl (α / 8))
    simpa only [childGibbsShellLaw, show 4 * (α / 8) = α / 2 by ring] using hw

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v
variable {C : Type v} [Fintype C] [Nonempty C]

theorem uniform_curve_transfer (F : PinningFamily.{u, v} C)
    (Δ : ℕ) (hq : Δ + 1 ≤ Fintype.card C) (cost : ℝ)
    (hCI : F.RootCouplingBound Δ hq PinningData.hardParameter cost) :
    ∃ r > 0, ∀ {V : Type u} [Fintype V] (I : PinningData V C),
      F.contains I → I.DegreeBound Δ → ∀ d, DirectionBound d → CurveNonzeroOn I d r := by
  obtain ⟨L, B, hL, hcost, hB, α, ha, ha1, haB⟩ := exists_geometric_transfer_scales Δ cost
  let r := localFieldRadius B α
  have hr : 0 < r := localFieldRadius_pos B ha
  have hbase := uniform_curve_induction F Δ r α
    (fun I hI hd hNZ hRoot d hdir => by
      by_cases hsmall : Fintype.card (Component.RootComponent I.graph none) ≤ B
      · exact small_component_curve_response F I hI hd hq hsmall ha hr le_rfl hNZ d hdir
      · intro a b
        exact bfs_curve_response_step F I hI a b hd hq hL hB (Nat.lt_of_not_ge hsmall)
          hr le_rfl ha (by linarith) (by linarith) hcost (hCI I hI hd a b) hNZ hRoot d hdir)
    (fun I _ hd d hdir hchildren hresponses =>
      curveNonzeroOn_of_child_responses I hd hq d hdir
        (localFieldRadius_le_half B α) ha1 hchildren hresponses)
  exact ⟨r, hr, hbase.1⟩

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

def scaledFieldDirection (ℓ : V → C → ℂ) (θ : ℝ) : V → C → ℂ :=
  fun v c => (ℓ v c - 1) / (θ : ℂ)

theorem scaledFieldDirection_bound (ℓ : V → C → ℂ) {θ : ℝ} (hθ : 0 < θ)
    (hℓ : ∀ v c, ‖ℓ v c - 1‖ ≤ θ) : DirectionBound (scaledFieldDirection ℓ θ) := by
  intro v c
  simp only [scaledFieldDirection, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hθ]
  exact (div_le_one hθ).mpr (hℓ v c)

theorem fieldLine_scaledFieldDirection (ℓ : V → C → ℂ) {θ : ℝ} (hθ : 0 < θ) :
    fieldLine (scaledFieldDirection ℓ θ) (θ : ℂ) = ℓ := by
  have ht : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ.ne'
  funext v c
  simp only [fieldLine, scaledFieldDirection]
  rw [mul_div_cancel₀ _ ht]
  ring

theorem fieldPartition_ne_zero_of_all_curves (I : PinningData V C)
    {r θ : ℝ} (hθ : 0 < θ) (hθr : θ < r)
    (hNZ : ∀ d, DirectionBound d → CurveNonzeroOn I d r)
    (ℓ : V → C → ℂ) (hℓ : ∀ v c, ‖ℓ v c - 1‖ ≤ θ) : fieldPartition I ℓ ≠ 0 := by
  have hz : (θ : ℂ) ∈ Metric.ball 0 r := by
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hθ] using hθr
  have hn := hNZ (scaledFieldDirection ℓ θ) (scaledFieldDirection_bound ℓ hθ hℓ) (θ : ℂ) hz
  simpa only [fieldCurve, fieldLine_scaledFieldDirection ℓ hθ] using hn

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V C : Type*} [Fintype V] [Fintype C]

def normalizedFieldPartition (tau : PartialColouring V C) (G : SimpleGraph V)
    (ℓ : V → C → ℂ) : ℂ :=
  ∑ σ : tau.FreeVertex → C,
    if tau.boundaryConflictCount G σ + tau.freeConflictCount G σ = 0
    then ∏ v : tau.FreeVertex, ℓ v.val (σ v) else 0

def fullFieldPartition (tau : PartialColouring V C) (G : SimpleGraph V)
    (ℓ : V → C → ℂ) : ℂ :=
  ∑ σ : tau.FreeVertex → C,
    if tau.fullConflictCount G σ = 0 then ∏ v : V, ℓ v (tau.extend σ v) else 0

def pinnedFieldProduct (tau : PartialColouring V C) (ℓ : V → C → ℂ) : ℂ :=
  ∏ v : tau.domain, ℓ v.val (tau.colour v)

def ProperPinning (tau : PartialColouring V C) (G : SimpleGraph V) : Prop :=
  tau.pinnedConflictCount G = 0

theorem hardAdmissible_toPinningData_iff (tau : PartialColouring V C)
    (G : SimpleGraph V) (σ : tau.FreeVertex → C) :
    (tau.toPinningData G).HardAdmissible σ ↔
      tau.boundaryConflictCount G σ + tau.freeConflictCount G σ = 0 := by
  have h := tau.childWeight_eq_pow G (0 : ℝ) σ
  rw [(tau.toPinningData G).weight_zero_eq, ← pow_add] at h
  by_cases ha : (tau.toPinningData G).HardAdmissible σ <;>
    by_cases hz : tau.boundaryConflictCount G σ + tau.freeConflictCount G σ = 0 <;>
    simp_all

theorem normalizedFieldPartition_eq (tau : PartialColouring V C) (G : SimpleGraph V)
    (ℓ : V → C → ℂ) :
    normalizedFieldPartition tau G ℓ =
      fieldPartition (tau.toPinningData G) (fun v => ℓ v.val) := by
  unfold normalizedFieldPartition fieldPartition fieldWeight
  simp_rw [hardAdmissible_toPinningData_iff]
  congr 2
  exact Subsingleton.elim _ _

theorem properPinning_iff (tau : PartialColouring V C) (G : SimpleGraph V) :
    ProperPinning tau G ↔
      ∀ u v : tau.domain, G.Adj u.val v.val → tau.colour u ≠ tau.colour v := by
  unfold ProperPinning PartialColouring.pinnedConflictCount
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h u v huv heq
    apply h s(u.val, v.val)
    simp only [PartialColouring.pinnedConflictEdges, Finset.mem_filter,
      SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      PartialColouring.pinnedSameColour_mk]
    exact ⟨huv, u.property, v.property, heq⟩
  · intro h e he
    induction e using Sym2.ind with
    | _ u v =>
      simp only [PartialColouring.pinnedConflictEdges, Finset.mem_filter,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        PartialColouring.pinnedSameColour_mk] at he
      obtain ⟨huv, hu, hv, hc⟩ := he
      exact h ⟨u, hu⟩ ⟨v, hv⟩ huv hc

theorem fullConflictCount_zero_iff (tau : PartialColouring V C) (G : SimpleGraph V)
    (σ : tau.FreeVertex → C) :
    tau.fullConflictCount G σ = 0 ↔
      ∀ u v, G.Adj u v → tau.extend σ u ≠ tau.extend σ v := by
  unfold PartialColouring.fullConflictCount
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h u v huv heq
    apply h s(u, v)
    simp only [PartialColouring.fullConflictEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, huv, PartialColouring.fullSameColour_mk, heq, and_self]
  · intro h e he
    induction e using Sym2.ind with
    | _ u v =>
      simp only [PartialColouring.fullConflictEdges, Finset.mem_filter,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        PartialColouring.fullSameColour_mk] at he
      exact h u v he.1 he.2

theorem fullFieldPartition_eq_proper_extensions (tau : PartialColouring V C)
    (G : SimpleGraph V) (ℓ : V → C → ℂ) :
    fullFieldPartition tau G ℓ =
      ∑ σ : {σ : V → C // tau.Extends σ},
        if (∀ u v, G.Adj u v → σ.val u ≠ σ.val v)
        then ∏ v, ℓ v (σ.val v) else 0 := by
  unfold fullFieldPartition
  simp_rw [fullConflictCount_zero_iff]
  exact Fintype.sum_equiv tau.extensionEquiv _ _ (fun _ => rfl)

theorem fieldProduct_extend (tau : PartialColouring V C) (ℓ : V → C → ℂ)
    (σ : tau.FreeVertex → C) :
    (∏ v : V, ℓ v (tau.extend σ v)) =
      pinnedFieldProduct tau ℓ * ∏ v : tau.FreeVertex, ℓ v.val (σ v) := by
  let e : tau.domain ⊕ tau.FreeVertex ≃ V := Equiv.sumCompl (fun v => v ∈ tau.domain)
  have h : (∏ v : V, ℓ v (tau.extend σ v)) =
      ∏ v : tau.domain ⊕ tau.FreeVertex,
        Sum.elim (fun u => ℓ u.val (tau.colour u)) (fun u => ℓ u.val (σ u)) v := by
    symm
    apply Fintype.prod_equiv e
    intro v
    cases v with
    | inl v => exact (congrArg (ℓ v.val) (tau.extend_of_mem σ v.property)).symm
    | inr v => exact (congrArg (ℓ v.val) (tau.extend_of_not_mem σ v.property)).symm
  rw [Fintype.prod_sum_type] at h
  convert h using 1
  congr 2

theorem fullFieldPartition_eq (tau : PartialColouring V C) (G : SimpleGraph V)
    (ℓ : V → C → ℂ) :
    fullFieldPartition tau G ℓ =
      if ProperPinning tau G then pinnedFieldProduct tau ℓ *
        normalizedFieldPartition tau G ℓ else 0 := by
  unfold fullFieldPartition normalizedFieldPartition
  by_cases hp : ProperPinning tau G
  · rw [if_pos hp, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [tau.fullConflictCount_add]
    have hpin : tau.pinnedConflictCount G = 0 := hp
    rw [hpin, zero_add, fieldProduct_extend]
    split_ifs <;> simp only [mul_zero]
  · rw [if_neg hp]
    apply Finset.sum_eq_zero
    intro σ _
    have hn : tau.fullConflictCount G σ ≠ 0 := by
      rw [tau.fullConflictCount_add]
      unfold ProperPinning at hp
      omega
    exact if_neg hn

theorem fullFieldPartition_of_proper (tau : PartialColouring V C) (G : SimpleGraph V)
    (ℓ : V → C → ℂ) (hp : ProperPinning tau G) :
    fullFieldPartition tau G ℓ =
      pinnedFieldProduct tau ℓ * normalizedFieldPartition tau G ℓ := by
  rw [fullFieldPartition_eq, if_pos hp]

theorem fullFieldPartition_of_improper (tau : PartialColouring V C) (G : SimpleGraph V)
    (ℓ : V → C → ℂ) (hp : ¬ ProperPinning tau G) :
    fullFieldPartition tau G ℓ = 0 := by
  rw [fullFieldPartition_eq, if_neg hp]

theorem fullFieldPartition_ne_zero_of_proper (tau : PartialColouring V C)
    (G : SimpleGraph V) (ℓ : V → C → ℂ) (hp : ProperPinning tau G)
    (hpin : ∀ v : tau.domain, ℓ v.val (tau.colour v) ≠ 0)
    (hn : normalizedFieldPartition tau G ℓ ≠ 0) :
    fullFieldPartition tau G ℓ ≠ 0 := by
  rw [fullFieldPartition_of_proper tau G ℓ hp]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ => hpin v) hn

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
universe u v
variable {C : Type v} [Fintype C] [Nonempty C]

theorem fullFieldPartition_ne_zero_iff_proper {V : Type u} [Fintype V]
    (tau : PartialColouring V C) (G : SimpleGraph V) (ℓ : V → C → ℂ)
    (hpin : ∀ v : tau.domain, ℓ v.val (tau.colour v) ≠ 0)
    (hn : normalizedFieldPartition tau G ℓ ≠ 0) :
    fullFieldPartition tau G ℓ ≠ 0 ↔ ProperPinning tau G := by
  constructor
  · intro h
    by_contra hp
    exact h (fullFieldPartition_of_improper tau G ℓ hp)
  · intro hp
    exact fullFieldPartition_ne_zero_of_proper tau G ℓ hp hpin hn

theorem uniform_field_transfer_closed (F : PinningFamily.{u, v} C) (Δ : ℕ)
    (hq : Δ + 1 ≤ Fintype.card C) (cost : ℝ)
    (hCI : F.RootCouplingBound Δ hq PinningData.hardParameter cost) :
    ∃ θ > 0, θ ≤ (1 / 2 : ℝ) ∧
      ∀ {V : Type u} [Fintype V] (I : PinningData V C), F.contains I →
        I.DegreeBound Δ → ∀ ℓ : V → C → ℂ,
        (∀ v c, ‖ℓ v c - 1‖ ≤ θ) → fieldPartition I ℓ ≠ 0 := by
  obtain ⟨r, hr, hnz⟩ := uniform_curve_transfer F Δ hq cost hCI
  let θ : ℝ := min (r / 2) (1 / 2)
  have hθ : 0 < θ := lt_min (by positivity) (by norm_num)
  have hθr : θ < r := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨θ, hθ, min_le_right _ _, ?_⟩
  intro V _ I hI hd ℓ hℓ
  exact fieldPartition_ne_zero_of_all_curves I hθ hθr (hnz I hI hd) ℓ hℓ

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts ZeroFreeness.Appendix
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v

variable (C : Type v) [Fintype C] [Nonempty C]

end
end ZeroFreeness.LeeYang

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open Finset

set_option linter.unusedSectionVars false

noncomputable section

variable {C D : Type*} [Fintype C] [Fintype D]

def MessageDomain (s : ℝ) (m : C → ℝ) : Prop :=
  (∀ c, 0 ≤ m c ∧ m c ≤ 1 / 4) ∧ ∑ c, m c ≤ s

def paletteWeight (x : ℝ) (b : C → ℕ) (c : C) : ℝ := x ^ b c

def messageWeight (a : C → ℝ) (m : D → C → ℝ) (c : C) : ℝ :=
  a c * ∏ i, (1 - m i c)

def messagePartition (a : C → ℝ) (m : D → C → ℝ) : ℝ :=
  ∑ c, messageWeight a m c

def messageMarginal (a : C → ℝ) (m : D → C → ℝ) (c : C) : ℝ :=
  messageWeight a m c / messagePartition a m

theorem paletteWeight_nonneg {x : ℝ} (hx : 0 ≤ x) (b : C → ℕ) (c : C) :
    0 ≤ paletteWeight x b c := pow_nonneg hx _

theorem paletteWeight_le_one {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (b : C → ℕ) (c : C) : paletteWeight x b c ≤ 1 := by
  exact pow_le_one₀ hx hx1

theorem palette_mass_lower {x : ℝ} (hx : 0 ≤ x) (b : C → ℕ) :
    (Fintype.card C : ℝ) - (1 - x) * ∑ c, (b c : ℝ) ≤
      ∑ c, paletteWeight x b c := by
  calc
    (Fintype.card C : ℝ) - (1 - x) * ∑ c, (b c : ℝ) =
        ∑ c, (1 + (b c : ℝ) * (x - 1)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, mul_one, ← Finset.sum_mul]
          ring
    _ ≤ ∑ c, paletteWeight x b c := by
      exact Finset.sum_le_sum fun c _ => one_add_mul_sub_le_pow (by linarith) (b c)

theorem one_sub_sum_le_prod {ι : Type*} (t : Finset ι) (y : ι → ℝ)
    (hy : ∀ i ∈ t, 0 ≤ y i ∧ y i ≤ 1) :
    1 - ∑ i ∈ t, y i ≤ ∏ i ∈ t, (1 - y i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [sum_empty, sub_zero, prod_empty, Std.le_refl]
  | @insert i t hi ih =>
    have hit := hy i (Finset.mem_insert_self _ _)
    have hyt : ∀ j ∈ t, 0 ≤ y j ∧ y j ≤ 1 :=
      fun j hj => hy j (Finset.mem_insert_of_mem hj)
    have hsum : 0 ≤ ∑ j ∈ t, y j := Finset.sum_nonneg fun j hj => (hyt j hj).1
    have hmul := mul_le_mul_of_nonneg_left (ih hyt) (sub_nonneg.mpr hit.2)
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    linarith [mul_nonneg hit.1 hsum]

theorem messageWeight_nonneg {a : C → ℝ} {m : D → C → ℝ}
    (ha : ∀ c, 0 ≤ a c) (hm : ∀ i c, m i c ≤ 1) (c : C) :
    0 ≤ messageWeight a m c := by
  exact mul_nonneg (ha c) (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hm i c))

theorem messageWeight_le_one {a : C → ℝ} {m : D → C → ℝ}
    (ha : ∀ c, 0 ≤ a c ∧ a c ≤ 1)
    (hm : ∀ i c, 0 ≤ m i c ∧ m i c ≤ 1) (c : C) :
    messageWeight a m c ≤ 1 := by
  have hprod : (∏ i, (1 - m i c)) ≤ 1 :=
    Finset.prod_le_one (fun i _ => sub_nonneg.mpr (hm i c).2)
      (fun i _ => by linarith [(hm i c).1])
  exact mul_le_one₀ (ha c).2
    (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hm i c).2) hprod

theorem messagePartition_lower {a : C → ℝ} {m : D → C → ℝ} {s : ℝ}
    (ha : ∀ c, 0 ≤ a c ∧ a c ≤ 1)
    (hm : ∀ i c, 0 ≤ m i c ∧ m i c ≤ 1)
    (hmass : ∀ i, ∑ c, m i c ≤ s) :
    (∑ c, a c) - (Fintype.card D : ℝ) * s ≤ messagePartition a m := by
  have hpoint (c : C) : a c - ∑ i, m i c ≤ messageWeight a m c := by
    have hp := one_sub_sum_le_prod (Finset.univ : Finset D) (fun i => m i c)
      (fun i _ => hm i c)
    have hsum : 0 ≤ ∑ i, m i c := Finset.sum_nonneg fun i _ => (hm i c).1
    have hmul := mul_le_mul_of_nonneg_left hp (ha c).1
    have hloss := mul_le_mul_of_nonneg_right (ha c).2 hsum
    dsimp [messageWeight]
    linarith
  have hmass' : (∑ c, ∑ i, m i c) ≤ (Fintype.card D : ℝ) * s := by
    rw [Finset.sum_comm]
    simpa only [sum_const, card_univ,
        nsmul_eq_mul] using Finset.sum_le_sum (s := (Finset.univ : Finset D)) (fun i _ => hmass i)
  calc
    (∑ c, a c) - (Fintype.card D : ℝ) * s ≤ (∑ c, a c) - ∑ c, ∑ i, m i c := by
      linarith
    _ = ∑ c, (a c - ∑ i, m i c) := by rw [Finset.sum_sub_distrib]
    _ ≤ messagePartition a m := Finset.sum_le_sum fun c _ => hpoint c

theorem messagePartition_ge_four {a : C → ℝ} {m : D → C → ℝ} {s A : ℝ}
    (ha : ∀ c, 0 ≤ a c ∧ a c ≤ 1) (hA : A ≤ ∑ c, a c)
    (hs : s ≤ 1) (hm : ∀ i, MessageDomain s (m i))
    (hslack : 4 ≤ A - (Fintype.card D : ℝ)) :
    4 ≤ messagePartition a m := by
  have hlow := messagePartition_lower ha
    (fun i c => ⟨(hm i).1 c |>.1, by linarith [(hm i).1 c |>.2]⟩)
    (fun i => (hm i).2)
  have hds := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (Fintype.card D) :
    (0 : ℝ) ≤ Fintype.card D)
  linarith

theorem sum_messageMarginal {a : C → ℝ} {m : D → C → ℝ}
    (hZ : messagePartition a m ≠ 0) : ∑ c, messageMarginal a m c = 1 := by
  simp only [messageMarginal, ← Finset.sum_div]
  exact div_self hZ

def messageLaw (a : C → ℝ) (m : D → C → ℝ)
    (hw : ∀ c, 0 ≤ messageWeight a m c) (hZ : 0 < messagePartition a m) :
    PottsCI.FinDist C where
  w := messageMarginal a m
  nonneg c := div_nonneg (hw c) hZ.le
  sum_one := sum_messageMarginal hZ.ne'

@[simp] theorem messageLaw_apply (a : C → ℝ) (m : D → C → ℝ)
    (hw : ∀ c, 0 ≤ messageWeight a m c) (hZ : 0 < messagePartition a m) (c : C) :
    (messageLaw a m hw hZ).w c = messageMarginal a m c := rfl

theorem messageMarginal_pos {a : C → ℝ} {m : D → C → ℝ}
    (ha : ∀ c, 0 < a c) (hm : ∀ i c, m i c < 1)
    (hZ : 0 < messagePartition a m) (c : C) : 0 < messageMarginal a m c := by
  exact div_pos (mul_pos (ha c) (Finset.prod_pos fun i _ => sub_pos.mpr (hm i c))) hZ

theorem nonroot_four_slack {q Δ d k : ℕ} {s : ℝ}
    (hcol : Δ + 3 ≤ q) (hbudget : d + k + 1 ≤ Δ)
    (hs : s ≤ 1) : 4 ≤ (q : ℝ) - s * k - d := by
  have hk := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have hn : d + k + 4 ≤ q := by omega
  have hn' : (d : ℝ) + k + 4 ≤ q := by exact_mod_cast hn
  linarith

theorem root_three_slack {q Δ d k : ℕ} {s : ℝ}
    (hcol : Δ + 3 ≤ q) (hbudget : d + k ≤ Δ)
    (hs : s ≤ 1) : 3 ≤ (q : ℝ) - s * k - d := by
  have hk := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have hn : d + k + 3 ≤ q := by omega
  have hn' : (d : ℝ) + k + 3 ≤ q := by exact_mod_cast hn
  linarith

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open Finset

noncomputable section

variable {C D : Type*} [Fintype C] [Fintype D]

theorem log_one_sub_chord {B y : ℝ} (hB0 : 0 < B) (hB1 : B < 1)
    (hy0 : 0 ≤ y) (hyB : y ≤ B) :
    (Real.log (1 - B) / B) * y ≤ Real.log (1 - y) := by
  have ht0 : 0 ≤ y / B := div_nonneg hy0 hB0.le
  have ht1 : y / B ≤ 1 := (div_le_one hB0).mpr hyB
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show 1 - B ∈ Set.Ioi 0 by simpa only [Set.mem_Ioi] using sub_pos.mpr hB1)
    (show 0 ≤ 1 - y / B by linarith) ht0 (by ring : 1 - y / B + y / B = 1)
  have hid : (1 - y / B) * 1 + (y / B) * (1 - B) = 1 - y := by
    field_simp
    ring
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, hid] at h
  calc
    (Real.log (1 - B) / B) * y = (y / B) * Real.log (1 - B) := by ring
    _ ≤ Real.log (1 - y) := h

theorem weighted_log_lower {B : ℝ} (hB0 : 0 < B) (hB1 : B < 1)
    (a y : C → ℝ) (ha : ∀ c, 0 ≤ a c ∧ a c ≤ 1)
    (hy0 : ∀ c, 0 ≤ y c) (hyB : ∀ c, y c ≤ B)
    (hmass : ∑ c, y c ≤ 1) :
    Real.log (1 - B) / B ≤ ∑ c, a c * Real.log (1 - y c) := by
  have hcoef : Real.log (1 - B) / B ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (by linarith) (by linarith)) hB0.le
  have hmass' : ∑ c, a c * y c ≤ 1 := by
    exact (Finset.sum_le_sum fun c _ =>
      (mul_le_mul_of_nonneg_right (ha c).2 (hy0 c)).trans_eq (one_mul _)).trans hmass
  calc
    _ ≤ (Real.log (1 - B) / B) * ∑ c, a c * y c := by nlinarith
    _ = ∑ c, a c * ((Real.log (1 - B) / B) * y c) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ ≤ _ := Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (log_one_sub_chord hB0 hB1 (hy0 c) (hyB c)) (ha c).1

theorem occupancy_numerator_le (y : D → ℝ) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    (∑ i, y i) * (∏ i, (1 - y i)) ≤ Real.exp (-1) := by
  have hs : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ => (hy i).1
  have hp : (∏ i, (1 - y i)) ≤ Real.exp (-(∑ i, y i)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro i _
      exact sub_nonneg.mpr (hy i).2
    · intro i _
      have h := Real.add_one_le_exp (-(y i))
      linarith
  have he : (∑ i, y i) ≤ Real.exp ((∑ i, y i) - 1) := by
    have h := Real.add_one_le_exp ((∑ i, y i) - 1)
    linarith
  calc
    _ ≤ (∑ i, y i) * Real.exp (-(∑ i, y i)) := mul_le_mul_of_nonneg_left hp hs
    _ ≤ Real.exp ((∑ i, y i) - 1) * Real.exp (-(∑ i, y i)) :=
      mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring

theorem weighted_messagePartition_lower (a : C → ℝ) (m : D → C → ℝ) (B : D → ℝ)
    (ha : ∀ c, 0 ≤ a c ∧ a c ≤ 1) (hA : 0 < ∑ c, a c)
    (hB : ∀ i, 0 < B i ∧ B i < 1)
    (hm : ∀ i c, 0 ≤ m i c ∧ m i c ≤ B i)
    (hmass : ∀ i, ∑ c, m i c ≤ 1) :
    (∑ c, a c) * Real.exp ((∑ i, Real.log (1 - B i) / B i) / (∑ c, a c)) ≤
      messagePartition a m := by
  let A : ℝ := ∑ c, a c
  let z : C → ℝ := fun c => ∏ i, (1 - m i c)
  have hz (c : C) : 0 < z c := Finset.prod_pos fun i _ => by
    have hb := (hB i).2
    have hmi := (hm i c).2
    linarith
  have hw : ∀ c ∈ (Finset.univ : Finset C), 0 ≤ a c / A :=
    fun c _ => div_nonneg (ha c).1 hA.le
  have hw1 : ∑ c, a c / A = 1 := by rw [← Finset.sum_div]; exact div_self hA.ne'
  have hj := convexOn_exp.map_sum_le hw hw1
    (fun c _ => show Real.log (z c) ∈ Set.univ from Set.mem_univ _)
  simp only [smul_eq_mul] at hj
  simp_rw [Real.exp_log (hz _)] at hj
  have hl : (∑ i, Real.log (1 - B i) / B i) / A ≤ ∑ c, (a c / A) * Real.log (z c) := by
    have hinner (i : D) := weighted_log_lower (hB i).1 (hB i).2 a (m i) ha
      (fun c => (hm i c).1) (fun c => (hm i c).2) (hmass i)
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset D)) (fun i _ => hinner i)
    have hdiv := div_le_div_of_nonneg_right hsum hA.le
    have hid : (∑ i, ∑ c, a c * Real.log (1 - m i c)) / A =
        ∑ c, (a c / A) * Real.log (z c) := by
      rw [Finset.sum_comm, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro c _
      dsimp [z]
      rw [Real.log_prod (fun i _ => (show 0 < 1 - m i c by linarith [(hm i c).2, (hB i).2]).ne'),
        ← Finset.mul_sum]
      ring
    exact hdiv.trans_eq hid
  have he := (Real.exp_le_exp.mpr hl).trans hj
  have hmul := mul_le_mul_of_nonneg_left he hA.le
  calc
    _ ≤ A * ∑ c, (a c / A) * z c := hmul
    _ = messagePartition a m := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      change A * (a c / A * z c) = a c * z c
      field_simp [show A ≠ 0 from hA.ne']

theorem weighted_messagePartition_lower_of_palette_bound
    (a : C → ℝ) (m : D → C → ℝ) (B : D → ℝ) {A : ℝ}
    (ha : ∀ c, 0 ≤ a c ∧ a c ≤ 1) (hA0 : 0 < A) (hA : A ≤ ∑ c, a c)
    (hB : ∀ i, 0 < B i ∧ B i < 1)
    (hm : ∀ i c, 0 ≤ m i c ∧ m i c ≤ B i)
    (hmass : ∀ i, ∑ c, m i c ≤ 1) :
    A * Real.exp (-(∑ i, -Real.log (1 - B i) / B i) / A) ≤
      messagePartition a m := by
  let H : ℝ := ∑ i, -Real.log (1 - B i) / B i
  have hH : 0 ≤ H := Finset.sum_nonneg fun i _ =>
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos (by linarith [(hB i).2])
      (by linarith [(hB i).1]))) (hB i).1.le
  have hsum : (∑ i, Real.log (1 - B i) / B i) = -H := by
    simp only [H, neg_div, Finset.sum_neg_distrib, neg_neg]
  have hden := weighted_messagePartition_lower a m B ha (hA0.trans_le hA) hB hm hmass
  rw [hsum] at hden
  have hratio := div_le_div_of_nonneg_left hH hA0 hA
  have he : Real.exp (-H / A) ≤ Real.exp (-H / (∑ c, a c)) :=
    Real.exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg hratio)
  exact (mul_le_mul hA he (Real.exp_pos _).le (hA0.trans_le hA).le).trans hden

theorem message_occupancy_bound
    (a : C → ℝ) (m : D → C → ℝ) (B : D → ℝ) {A : ℝ}
    (ha : ∀ c, 0 ≤ a c ∧ a c ≤ 1) (hA0 : 0 < A) (hA : A ≤ ∑ c, a c)
    (hB : ∀ i, 0 < B i ∧ B i < 1)
    (hm : ∀ i c, 0 ≤ m i c ∧ m i c ≤ B i)
    (hmass : ∀ i, ∑ c, m i c ≤ 1) (c : C) :
    messageMarginal a m c * (∑ i, m i c) ≤
      Real.exp (-1 + (∑ i, -Real.log (1 - B i) / B i) / A) / A := by
  let H : ℝ := ∑ i, -Real.log (1 - B i) / B i
  have hlow := weighted_messagePartition_lower_of_palette_bound a m B ha hA0 hA hB hm hmass
  have hlpos : 0 < A * Real.exp (-H / A) := mul_pos hA0 (Real.exp_pos _)
  have hZ : 0 < messagePartition a m := hlpos.trans_le hlow
  have hm1 : ∀ i, 0 ≤ m i c ∧ m i c ≤ 1 :=
    fun i => ⟨(hm i c).1, (hm i c).2.trans (hB i).2.le⟩
  have hnum := occupancy_numerator_le (fun i => m i c) hm1
  have hn0 : 0 ≤ (∑ i, m i c) * ∏ i, (1 - m i c) :=
    mul_nonneg (Finset.sum_nonneg fun i _ => (hm i c).1)
      (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hm1 i).2)
  have hnum' : messageWeight a m c * (∑ i, m i c) ≤ Real.exp (-1) := by
    have hmul := mul_le_mul_of_nonneg_right (ha c).2 hn0
    calc
      _ = a c * ((∑ i, m i c) * ∏ i, (1 - m i c)) := by unfold messageWeight; ring
      _ ≤ 1 * ((∑ i, m i c) * ∏ i, (1 - m i c)) := hmul
      _ ≤ Real.exp (-1) := by simpa only [one_mul] using hnum
  have he : 1 / Real.exp (-H / A) = Real.exp (H / A) := by
    rw [one_div, ← Real.exp_neg]
    congr 1
    ring
  calc
    messageMarginal a m c * (∑ i, m i c) =
        (messageWeight a m c * (∑ i, m i c)) / messagePartition a m := by
      unfold messageMarginal
      ring
    _ ≤ Real.exp (-1) / messagePartition a m := div_le_div_of_nonneg_right hnum' hZ.le
    _ ≤ Real.exp (-1) / (A * Real.exp (-H / A)) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le hlpos hlow
    _ = (Real.exp (-1) / A) * (1 / Real.exp (-H / A)) := by ring
    _ = Real.exp (-1 + H / A) / A := by rw [he, Real.exp_add]; ring

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open Set

noncomputable section

private theorem nonneg_on_interval_of_derivative (f f' : ℝ → ℝ) {b : ℝ}
    (hb : 0 ≤ b) (hd : ∀ x ∈ Icc 0 b, HasDerivAt f (f' x) x)
    (hd0 : ∀ x ∈ Icc 0 b, 0 ≤ f' x) (h0 : 0 ≤ f 0)
    {x : ℝ} (hx : x ∈ Icc 0 b) : 0 ≤ f x := by
  have hmon := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) b)
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => hd0 y (interior_subset hy))
  exact h0.trans (hmon ⟨le_rfl, hb⟩ hx hx.1)

def entropyCorrection (y : ℝ) : ℝ := ((1 + y) / y) * Real.log (1 + y) - 1

private def entropyAux (y : ℝ) : ℝ :=
  1 - Real.log (1 + y) - (1 - y / 2) * Real.exp (-y / 2)

private def entropyGap (y : ℝ) : ℝ :=
  2 * y - (1 + y) * Real.log (1 + y) - y * Real.exp (-y / 2)

private theorem entropyAux_derivative {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt entropyAux
      (-(1 / (1 + y)) + (1 - y / 4) * Real.exp (-y / 2)) y := by
  have hlog := ((hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)).log
    (by linarith : 1 + y ≠ 0)
  have he := (((hasDerivAt_id y).neg).div_const 2).exp
  have hl := (hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id y).div_const 2)
  have hd := ((hasDerivAt_const y (1 : ℝ)).sub hlog).sub (hl.mul he)
  change HasDerivAt entropyAux
    (0 - (0 + 1) / (1 + y) -
      ((0 - 1 / 2) * Real.exp (-y / 2) +
        (1 - y / 2) * (Real.exp (-y / 2) * (-1 / 2)))) y at hd
  exact hd.congr_deriv (by ring)

private theorem entropyGap_derivative {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt entropyGap (entropyAux y) y := by
  have hlog := ((hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)).log
    (by linarith : 1 + y ≠ 0)
  have he := (((hasDerivAt_id y).neg).div_const 2).exp
  have hlinear := (hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)
  have hd := ((hasDerivAt_id y).const_mul 2).sub (hlinear.mul hlog)
  have hfinal := hd.sub ((hasDerivAt_id y).mul he)
  change HasDerivAt entropyGap
    (2 * 1 - ((0 + 1) * Real.log (1 + y) + (1 + y) * ((0 + 1) / (1 + y))) -
      (1 * Real.exp (-y / 2) + y * (Real.exp (-y / 2) * (-1 / 2)))) y at hfinal
  apply hfinal.congr_deriv
  unfold entropyAux
  field_simp [show 1 + y ≠ 0 by linarith]
  ring

private theorem entropyAux_derivative_nonneg {y : ℝ} (hy : y ∈ Icc (0 : ℝ) (1 / 3)) :
    0 ≤ -(1 / (1 + y)) + (1 - y / 4) * Real.exp (-y / 2) := by
  have hy1 : 0 < 1 + y := by linarith [hy.1]
  have he : 1 - y / 2 ≤ Real.exp (-y / 2) := by
    have h := Real.add_one_le_exp (-y / 2)
    linarith
  have hlin : 0 ≤ 1 - y / 4 := by linarith [hy.2]
  have hp := mul_le_mul_of_nonneg_left he hlin
  have hpoly : 0 ≤ y * (2 - 5 * y + y ^ 2) :=
    mul_nonneg hy.1 (by linarith [hy.2, sq_nonneg y])
  have hrat : 1 / (1 + y) ≤ (1 - y / 4) * (1 - y / 2) := by
    apply (div_le_iff₀ hy1).mpr
    linarith
  have h := hrat.trans hp
  linarith

private theorem entropyAux_nonneg {y : ℝ} (hy : y ∈ Icc (0 : ℝ) (1 / 3)) :
    0 ≤ entropyAux y := by
  apply nonneg_on_interval_of_derivative entropyAux
    (fun t => -(1 / (1 + t)) + (1 - t / 4) * Real.exp (-t / 2)) (by norm_num)
    (fun t ht => entropyAux_derivative ht.1) (fun _ ht => entropyAux_derivative_nonneg ht)
    (by simp only [entropyAux, add_zero, Real.log_one, sub_zero, zero_div, neg_zero, Real.exp_zero,
        mul_one, sub_self, Std.le_refl]) hy

private theorem entropyGap_nonneg {y : ℝ} (hy : y ∈ Icc (0 : ℝ) (1 / 3)) :
    0 ≤ entropyGap y := by
  apply nonneg_on_interval_of_derivative entropyGap entropyAux (by norm_num)
    (fun t ht => entropyGap_derivative ht.1) (fun _ ht => entropyAux_nonneg ht)
    (by simp only [entropyGap, mul_zero, add_zero, Real.log_one, sub_self, neg_zero, zero_div,
        Real.exp_zero, mul_one, Std.le_refl]) hy

theorem entropyCorrection_nonneg {y : ℝ} (hy : 0 < y) :
    0 ≤ entropyCorrection y := by
  have hy1 : 0 < 1 + y := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hy1
  have hmul := mul_le_mul_of_nonneg_left hlog hy1.le
  have hcancel : (1 + y) * (1 - (1 + y)⁻¹) = y := by field_simp [hy1.ne']; ring
  rw [hcancel] at hmul
  have hdiv : 1 ≤ ((1 + y) * Real.log (1 + y)) / y :=
    (le_div_iff₀ hy).mpr (by simpa only [one_mul] using hmul)
  unfold entropyCorrection
  have hid : (1 + y) / y * Real.log (1 + y) =
      ((1 + y) * Real.log (1 + y)) / y := by ring
  rw [hid]
  linarith

theorem entropyCorrection_exp_bound {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1 / 3) :
    Real.exp (-y / 2) ≤ 1 - entropyCorrection y := by
  have hg := entropyGap_nonneg ⟨hy0.le, hy1⟩
  unfold entropyGap at hg
  calc
    Real.exp (-y / 2) ≤ (2 * y - (1 + y) * Real.log (1 + y)) / y := by
      apply (le_div_iff₀ hy0).mpr
      linarith
    _ = 1 - entropyCorrection y := by
      unfold entropyCorrection
      field_simp [hy0.ne']
      ring

theorem entropyCorrection_lt_one {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1 / 3) :
    entropyCorrection y < 1 := by
  have h := (Real.exp_pos (-y / 2)).trans_le (entropyCorrection_exp_bound hy0 hy1)
  linarith

theorem entropy_weight_inverse_bound {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1 / 3) :
    1 / (1 - entropyCorrection y) ≤ Real.exp (y / 2) := by
  have h := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num)
    (Real.exp_pos (-y / 2)) (entropyCorrection_exp_bound hy0 hy1)
  have he : 1 / Real.exp (-y / 2) = Real.exp (y / 2) := by
    rw [one_div, ← Real.exp_neg]
    congr 1
    ring
  exact h.trans_eq he

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open Set

noncomputable section

def messageXi (d : ℕ) (A : ℝ) : ℝ :=
  Real.exp ((4 * d / (A - 1)) * Real.log (4 / 3))

def messageOddsBound (d : ℕ) (A : ℝ) : ℝ := messageXi d A / (A - 1)

def messageCap (d : ℕ) (A : ℝ) : ℝ :=
  messageOddsBound d A / (1 + messageOddsBound d A)

theorem log_four_thirds_bounds : (1 / 4 : ℝ) ≤ Real.log (4 / 3) ∧
    Real.log (4 / 3) ≤ 1 / 3 := by
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
    norm_num at h ⊢
    exact h
  · have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
    norm_num at h ⊢
    exact h

private def capCertificate (t : ℝ) : ℝ :=
  Real.log ((t + 3) / 3) - (4 * t / (t + 3)) * Real.log (4 / 3)

private theorem capCertificate_derivative {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt capCertificate
      ((t + 3 - 12 * Real.log (4 / 3)) / (t + 3) ^ 2) t := by
  have hden : t + 3 ≠ 0 := by linarith
  have hlog := (((hasDerivAt_id t).add_const 3).div_const 3).log
    (by positivity : (t + 3) / 3 ≠ 0)
  have hrat := (((hasDerivAt_id t).const_mul 4).div ((hasDerivAt_id t).add_const 3) hden).mul_const
    (Real.log (4 / 3))
  have hd := hlog.sub hrat
  change HasDerivAt capCertificate
    ((1 / 3) / ((t + 3) / 3) -
      ((4 * 1 * (t + 3) - (4 * t) * 1) / (t + 3) ^ 2) * Real.log (4 / 3)) t at hd
  apply hd.congr_deriv
  field_simp
  ring

private theorem capCertificate_nonneg {t : ℝ} (ht : 1 ≤ t) : 0 ≤ capCertificate t := by
  have hmon := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (1 : ℝ))
    (fun x hx => (capCertificate_derivative hx).continuousAt.continuousWithinAt)
    (fun x hx => (capCertificate_derivative (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => show 0 ≤ (x + 3 - 12 * Real.log (4 / 3)) / (x + 3) ^ 2 from
      div_nonneg (by have h := log_four_thirds_bounds.2; have hx' : (1 : ℝ) ≤ x := interior_subset hx; linarith)
        (sq_nonneg _))
  have hz : capCertificate 1 = 0 := by norm_num [capCertificate]
  have h := hmon (show (1 : ℝ) ∈ Ici 1 by norm_num) ht ht
  simpa only [hz] using h

theorem messageOddsBound_pos {d : ℕ} {A : ℝ} (hA : (d : ℝ) + 4 ≤ A) :
    0 < messageOddsBound d A := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  exact div_pos (Real.exp_pos _) (by linarith)

theorem messageOddsBound_le_third {d : ℕ} {A : ℝ} (hA : (d : ℝ) + 4 ≤ A) :
    messageOddsBound d A ≤ 1 / 3 := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA1 : 0 < A - 1 := by linarith
  by_cases hd0 : d = 0
  · subst d
    unfold messageOddsBound messageXi
    simp only [Nat.cast_zero, mul_zero, zero_div, zero_mul, Real.exp_zero]
    apply (div_le_iff₀ hA1).mpr
    norm_num at hA
    linarith
  · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd0
    have hcap := capCertificate_nonneg hd1
    unfold capCertificate at hcap
    have hc : Real.exp ((4 * (d : ℝ) / (d + 3)) * Real.log (4 / 3)) ≤ (d + 3) / 3 := by
      have h := Real.exp_le_exp.mpr (show (4 * (d : ℝ) / (d + 3)) * Real.log (4 / 3) ≤
        Real.log ((d + 3) / 3) by linarith)
      rw [Real.exp_log (by positivity)] at h
      exact h
    have hL : 0 ≤ Real.log (4 / 3) := le_trans (by norm_num) log_four_thirds_bounds.1
    have hdiv := div_le_div_of_nonneg_left
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hd) hL)
      (show (0 : ℝ) < d + 3 by positivity) (show (d : ℝ) + 3 ≤ A - 1 by linarith)
    have he : messageXi d A ≤ Real.exp ((4 * (d : ℝ) / (d + 3)) * Real.log (4 / 3)) := by
      apply Real.exp_le_exp.mpr
      simpa only [div_mul_eq_mul_div] using hdiv
    unfold messageOddsBound
    apply (div_le_iff₀ hA1).mpr
    have hh := he.trans hc
    linarith

theorem messageCap_bounds {d : ℕ} {A : ℝ} (hA : (d : ℝ) + 4 ≤ A) :
    0 < messageCap d A ∧ messageCap d A ≤ 1 / 4 := by
  have hy0 := messageOddsBound_pos hA
  have hy1 := messageOddsBound_le_third hA
  unfold messageCap
  constructor
  · exact div_pos hy0 (by linarith)
  · apply (div_le_iff₀ (show 0 < 1 + messageOddsBound d A by linarith)).mpr
    linarith

theorem cap_log_eq_entropy {d : ℕ} {A : ℝ} (hA : (d : ℝ) + 4 ≤ A) :
    -Real.log (1 - messageCap d A) / messageCap d A =
      entropyCorrection (messageOddsBound d A) + 1 := by
  let y := messageOddsBound d A
  have hy : 0 < y := messageOddsBound_pos hA
  have hid : 1 - y / (1 + y) = (1 + y)⁻¹ := by field_simp; ring
  change -Real.log (1 - y / (1 + y)) / (y / (1 + y)) = entropyCorrection y + 1
  rw [hid, Real.log_inv]
  unfold entropyCorrection
  field_simp
  ring

theorem messageXi_palette_ratio_le {d : ℕ} {A : ℝ} (hA : (d : ℝ) + 4 ≤ A) :
    messageXi d A * (A / (A - 1)) ≤ 256 / 81 := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA1 : 0 < A - 1 := by linarith
  have hL : 0 ≤ Real.log (4 / 3) := le_trans (by norm_num) log_four_thirds_bounds.1
  have hexponent : (4 * (d : ℝ) / (A - 1)) * Real.log (4 / 3) ≤
      4 * Real.log (4 / 3) - 12 * Real.log (4 / 3) / (A - 1) := by
    calc
      _ = (d : ℝ) * (4 * Real.log (4 / 3) / (A - 1)) := by ring
      _ ≤ (A - 4) * (4 * Real.log (4 / 3) / (A - 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by field_simp; ring
  have hratio : A / (A - 1) ≤ Real.exp (12 * Real.log (4 / 3) / (A - 1)) := by
    calc
      A / (A - 1) = 1 / (A - 1) + 1 := by field_simp; ring
      _ ≤ Real.exp (1 / (A - 1)) := Real.add_one_le_exp _
      _ ≤ Real.exp (12 * Real.log (4 / 3) / (A - 1)) := by
        apply Real.exp_le_exp.mpr
        apply div_le_div_of_nonneg_right _ hA1.le
        have h := log_four_thirds_bounds.1
        linarith
  have hpow : Real.exp (4 * Real.log (4 / 3)) = (256 / 81 : ℝ) := by
    have h := Real.exp_nat_mul (Real.log (4 / 3)) 4
    norm_num [Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3)] at h
    exact h
  calc
    _ ≤ Real.exp (4 * Real.log (4 / 3) - 12 * Real.log (4 / 3) / (A - 1)) *
        Real.exp (12 * Real.log (4 / 3) / (A - 1)) :=
      mul_le_mul (Real.exp_le_exp.mpr hexponent) hratio
        (div_nonneg (by linarith) hA1.le) (Real.exp_pos _).le
    _ = Real.exp (4 * Real.log (4 / 3)) := by rw [← Real.exp_add]; congr 1; ring
    _ = 256 / 81 := hpow

theorem contraction_exponent_margin {d : ℕ} {A q : ℝ}
    (hA : (d : ℝ) + 4 ≤ A) (hAq : A ≤ q) :
    (5 / 2 : ℝ) * messageOddsBound d A - 8 / A ≤ -8 / (81 * q) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA0 : 0 < A := by linarith
  have hq0 : 0 < q := hA0.trans_le hAq
  have hratio := messageXi_palette_ratio_le hA
  have hyA : messageOddsBound d A * A ≤ 256 / 81 := by
    simpa only [messageOddsBound, div_mul_eq_mul_div, mul_div_assoc] using hratio
  have hy := (le_div_iff₀ hA0).mpr hyA
  have hfirst : (5 / 2 : ℝ) * messageOddsBound d A - 8 / A ≤ -8 / (81 * A) := by
    have hid : ((5 / 2 : ℝ) * messageOddsBound d A - 8 / A) * A =
        (5 / 2 : ℝ) * (messageOddsBound d A * A) - 8 := by
      field_simp
    calc
      _ ≤ (-8 / 81) / A := by
        apply (le_div_iff₀ hA0).mpr
        rw [hid]
        linarith [hyA]
      _ = _ := by ring
  have hmono : -8 / (81 * A) ≤ -8 / (81 * q) := by
    have hh := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 8)
      (show 0 < 81 * A by positivity) (show 81 * A ≤ 81 * q by linarith)
    simpa only [neg_div] using neg_le_neg hh
  exact hfirst.trans hmono

theorem weighted_amortization {A d S y T : ℝ} (hA : 0 < A) (hd : d + 4 ≤ A)
    (hT : 0 ≤ T) :
    Real.exp (y / 2) * Real.exp (2 * y) *
      (Real.exp (-1 + (S + d) / A) / A) * (T * (d - S)) ≤
      Real.exp ((5 / 2 : ℝ) * y - 8 / A) * T := by
  have hlin : (d - S) / A ≤ 1 - (4 + S) / A := by
    apply (div_le_iff₀ hA).mpr
    have hid : (1 - (4 + S) / A) * A = A - (4 + S) := by field_simp
    rw [hid]
    linarith
  have hfactor : (d - S) / A ≤ Real.exp (-(4 + S) / A) := by
    have h := Real.add_one_le_exp (-(4 + S) / A)
    have hlin' : 1 - (4 + S) / A ≤ Real.exp (-(4 + S) / A) := by
      simpa only [neg_div, sub_eq_add_neg, add_comm] using h
    exact hlin.trans hlin'
  have hbase : -1 + d / A ≤ -(4 / A) := by
    have hd' : d / A ≤ (A - 4) / A := div_le_div_of_nonneg_right (by linarith) hA.le
    have hid : (A - 4) / A = 1 - 4 / A := by field_simp
    rw [hid] at hd'
    linarith
  calc
    _ = T * Real.exp ((5 / 2 : ℝ) * y - 1 + (S + d) / A) * ((d - S) / A) := by
      have he : Real.exp (y / 2) * Real.exp (2 * y) * Real.exp (-1 + (S + d) / A) =
          Real.exp ((5 / 2 : ℝ) * y - 1 + (S + d) / A) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      calc
        _ = T * (Real.exp (y / 2) * Real.exp (2 * y) * Real.exp (-1 + (S + d) / A)) *
            ((d - S) / A) := by ring
        _ = _ := by rw [he]
    _ ≤ T * Real.exp ((5 / 2 : ℝ) * y - 1 + (S + d) / A) * Real.exp (-(4 + S) / A) :=
      mul_le_mul_of_nonneg_left hfactor (mul_nonneg hT (Real.exp_pos _).le)
    _ = T * Real.exp ((5 / 2 : ℝ) * y - 1 + d / A - 4 / A) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 1
      congr 1
      ring
    _ ≤ T * Real.exp ((5 / 2 : ℝ) * y - 8 / A) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        rw [show 8 / A = 4 / A + 4 / A by ring]
        linarith)) hT
    _ = _ := mul_comm _ _

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open Finset

noncomputable section

variable {C D : Type*} [Fintype C] [Fintype D] [DecidableEq C]

theorem sum_excluding_eq (f : C → ℝ) (c : C) :
    (∑ b : {b : C // b ≠ c}, f b.1) = (∑ b, f b) - f c := by
  have h := Fintype.sum_eq_add_sum_subtype_ne f c
  linarith

theorem quarter_log_loss : -Real.log (1 - (1 / 4 : ℝ)) / (1 / 4 : ℝ) =
    4 * Real.log (4 / 3) := by
  have h := Real.log_inv (4 / 3 : ℝ)
  norm_num at h ⊢
  rw [h]
  ring

theorem sharp_message_marginal (a : C → ℝ) (m : D → C → ℝ) {A : ℝ}
    (ha : ∀ c, 0 ≤ a c ∧ a c ≤ 1) (hA : A ≤ ∑ c, a c)
    (hslack : (Fintype.card D : ℝ) + 4 ≤ A)
    (hm : ∀ i c, 0 ≤ m i c ∧ m i c ≤ 1 / 4)
    (hmass : ∀ i, ∑ c, m i c ≤ 1) (c : C) :
    0 ≤ messageMarginal a m c ∧ messageMarginal a m c < 1 ∧
      messageMarginal a m c / (1 - messageMarginal a m c) ≤
        messageOddsBound (Fintype.card D) A ∧
      messageMarginal a m c ≤ messageCap (Fintype.card D) A := by
  let offA : {b : C // b ≠ c} → ℝ := fun b => a b.1
  let offM : D → {b : C // b ≠ c} → ℝ := fun i b => m i b.1
  let offZ : ℝ := messagePartition offA offM
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  have hA1 : 0 < A - 1 := by linarith
  have hmass' (i : D) : ∑ b : {b : C // b ≠ c}, offM i b ≤ 1 := by
    rw [show (∑ b : {b : C // b ≠ c}, offM i b) =
      (∑ b : {b : C // b ≠ c}, m i b.1) from rfl, sum_excluding_eq]
    linarith [(hm i c).1, hmass i]
  have hpalette : A - 1 ≤ ∑ b : {b : C // b ≠ c}, offA b := by
    rw [show (∑ b : {b : C // b ≠ c}, offA b) =
      (∑ b : {b : C // b ≠ c}, a b.1) from rfl, sum_excluding_eq]
    linarith [(ha c).2]
  have hlow := weighted_messagePartition_lower_of_palette_bound offA offM
    (fun _ : D => (1 / 4 : ℝ)) (fun b => ha b.1) hA1 hpalette
    (fun _ => by norm_num) (fun i b => hm i b.1) hmass'
  have hsum : (∑ _i : D, -Real.log (1 - (1 / 4 : ℝ)) / (1 / 4 : ℝ)) =
      4 * (Fintype.card D : ℝ) * Real.log (4 / 3) := by
    rw [quarter_log_loss]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hsum] at hlow
  have hlow' : (A - 1) * Real.exp (-(4 * (Fintype.card D : ℝ) * Real.log (4 / 3)) / (A - 1)) ≤
      offZ := hlow
  have hlowpos : 0 < (A - 1) *
      Real.exp (-(4 * (Fintype.card D : ℝ) * Real.log (4 / 3)) / (A - 1)) :=
    mul_pos hA1 (Real.exp_pos _)
  have hoffpos : 0 < offZ := hlowpos.trans_le hlow'
  have hoff : offZ = messagePartition a m - messageWeight a m c := by
    change (∑ b : {b : C // b ≠ c}, messageWeight a m b.1) = _
    exact sum_excluding_eq (messageWeight a m) c
  have hw0 : 0 ≤ messageWeight a m c := messageWeight_nonneg (fun b => (ha b).1)
    (fun i b => by linarith [(hm i b).2]) c
  have hw1 : messageWeight a m c ≤ 1 := messageWeight_le_one ha
    (fun i b => ⟨(hm i b).1, by linarith [(hm i b).2]⟩) c
  have hZ : 0 < messagePartition a m := by linarith
  have hp0 : 0 ≤ messageMarginal a m c := div_nonneg hw0 hZ.le
  have hp1 : messageMarginal a m c < 1 := by
    apply (div_lt_one hZ).mpr
    linarith
  have hidentity : messageMarginal a m c / (1 - messageMarginal a m c) =
      messageWeight a m c / offZ := by
    unfold messageMarginal
    rw [hoff]
    field_simp
  have hrecip : 1 / ((A - 1) *
      Real.exp (-(4 * (Fintype.card D : ℝ) * Real.log (4 / 3)) / (A - 1))) =
      messageOddsBound (Fintype.card D) A := by
    have he : 1 / Real.exp (-(4 * (Fintype.card D : ℝ) * Real.log (4 / 3)) / (A - 1)) =
        messageXi (Fintype.card D) A := by
      rw [one_div, ← Real.exp_neg]
      unfold messageXi
      congr 1
      ring
    calc
      _ = (1 / Real.exp (-(4 * (Fintype.card D : ℝ) * Real.log (4 / 3)) / (A - 1))) /
          (A - 1) := by rw [one_div, mul_inv_rev]; ring
      _ = _ := by rw [he]; rfl
  have hodds : messageMarginal a m c / (1 - messageMarginal a m c) ≤
      messageOddsBound (Fintype.card D) A := by
    rw [hidentity]
    calc
      _ ≤ 1 / offZ := div_le_div_of_nonneg_right hw1 hoffpos.le
      _ ≤ 1 / ((A - 1) *
          Real.exp (-(4 * (Fintype.card D : ℝ) * Real.log (4 / 3)) / (A - 1))) :=
        div_le_div_of_nonneg_left zero_le_one hlowpos hlow'
      _ = _ := hrecip
  have hy0 := messageOddsBound_pos hslack
  refine ⟨hp0, hp1, hodds, ?_⟩
  unfold messageCap
  apply (le_div_iff₀ (show 0 < 1 + messageOddsBound (Fintype.card D) A by linarith)).mpr
  have hh := (div_le_iff₀ (sub_pos.mpr hp1)).mp hodds
  linarith

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open Finset PottsCI

noncomputable section

variable {S C : Type*} [Fintype S] [Fintype C]

def covariance (μ : FinDist S) (f g : S → ℝ) : ℝ :=
  expectReal μ (fun t => (f t - expectReal μ f) * (g t - expectReal μ g))

def variance (μ : FinDist S) (f : S → ℝ) : ℝ :=
  expectReal μ (fun t => (f t - expectReal μ f) ^ 2)

theorem covariance_self (μ : FinDist S) (f : S → ℝ) :
    covariance μ f f = variance μ f := by
  simp only [covariance, variance, pow_two]

theorem variance_nonneg (μ : FinDist S) (f : S → ℝ) : 0 ≤ variance μ f :=
  Finset.sum_nonneg fun t _ => mul_nonneg (μ.nonneg t) (sq_nonneg _)

theorem covariance_eq_moment (μ : FinDist S) (f g : S → ℝ) :
    covariance μ f g = expectReal μ (fun t => f t * g t) -
      expectReal μ f * expectReal μ g := by
  calc
    covariance μ f g = ∑ t, (μ.w t * (f t * g t) -
        (μ.w t * f t) * expectReal μ g - (μ.w t * g t) * expectReal μ f +
        μ.w t * (expectReal μ f * expectReal μ g)) := by
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        μ.sum_one, one_mul]
      change expectReal μ (fun t => f t * g t) - expectReal μ f * expectReal μ g -
        expectReal μ g * expectReal μ f + expectReal μ f * expectReal μ g = _
      ring

variable [DecidableEq C]

def colourIndicator (c t : C) : ℝ := if t = c then 1 else 0

@[simp] theorem expect_colourIndicator (r : FinDist C) (c : C) :
    expectReal r (colourIndicator c) = r.w c := by
  simp only [expectReal, colourIndicator, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
      ↓reduceIte]

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open Finset PottsCI

set_option linter.unusedSectionVars false

noncomputable section

variable {C D : Type*} [Fintype C] [Fintype D]

theorem weighted_centering_identity (p : FinDist C) (hp : ∀ c, 0 < p.w c)
    (u : C → ℝ) :
    (∑ c, (u c - p.w c * ∑ b, u b) ^ 2 / p.w c) =
      (∑ c, u c ^ 2 / p.w c) - (∑ c, u c) ^ 2 := by
  have hpoint (c : C) : (u c - p.w c * ∑ b, u b) ^ 2 / p.w c =
      u c ^ 2 / p.w c - u c * (2 * ∑ b, u b) + p.w c * (∑ b, u b) ^ 2 := by
    field_simp [(hp c).ne']
    ring
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, p.sum_one]
  ring

def potentialDiagonal (p : FinDist C) (c : C) : ℝ :=
  Real.sqrt (p.w c) / (1 - p.w c)

def transposeEnergy (p : FinDist C) (occupancy h : C → ℝ) : ℝ :=
  ∑ c, occupancy c * (potentialDiagonal p c * h c -
    p.w c * ∑ b, potentialDiagonal p b * h b) ^ 2

theorem potentialDiagonal_energy (p : FinDist C) (hp : ∀ c, 0 < p.w c)
    (h : C → ℝ) (c : C) :
    (potentialDiagonal p c * h c) ^ 2 / p.w c = h c ^ 2 / (1 - p.w c) ^ 2 := by
  unfold potentialDiagonal
  rw [mul_pow, div_pow, Real.sq_sqrt (p.nonneg c)]
  field_simp
  exact mul_div_mul_left _ _ (hp c).ne'

theorem transposeEnergy_le (p : FinDist C) (hp : ∀ c, 0 < p.w c)
    (occupancy h : C → ℝ) {F₁ F₂ : ℝ} (hF₂ : 0 ≤ F₂)
    (h₁ : ∀ c, 1 / (1 - p.w c) ^ 2 ≤ F₁)
    (h₂ : ∀ c, p.w c * occupancy c ≤ F₂) :
    transposeEnergy p occupancy h ≤ F₁ * F₂ * ∑ c, h c ^ 2 := by
  let u : C → ℝ := fun c => potentialDiagonal p c * h c
  have hpoint (c : C) : occupancy c * (u c - p.w c * ∑ b, u b) ^ 2 ≤
      F₂ * ((u c - p.w c * ∑ b, u b) ^ 2 / p.w c) := by
    have hr : occupancy c ≤ F₂ / p.w c := (le_div_iff₀ (hp c)).mpr (by simpa only [mul_comm] using h₂ c)
    have hmul := mul_le_mul_of_nonneg_right hr (sq_nonneg (u c - p.w c * ∑ b, u b))
    calc
      _ ≤ (F₂ / p.w c) * (u c - p.w c * ∑ b, u b) ^ 2 := hmul
      _ = _ := by ring
  have henergy : (∑ c, u c ^ 2 / p.w c) ≤ F₁ * ∑ c, h c ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c _
    rw [show u c = potentialDiagonal p c * h c from rfl, potentialDiagonal_energy p hp]
    have hb := mul_le_mul_of_nonneg_right (h₁ c) (sq_nonneg (h c))
    convert hb using 1
    ring
  calc
    transposeEnergy p occupancy h ≤ ∑ c, F₂ * ((u c - p.w c * ∑ b, u b) ^ 2 / p.w c) :=
      Finset.sum_le_sum fun c _ => hpoint c
    _ = F₂ * ((∑ c, u c ^ 2 / p.w c) - (∑ c, u c) ^ 2) := by
      rw [← Finset.mul_sum, weighted_centering_identity p hp]
    _ ≤ F₂ * ∑ c, u c ^ 2 / p.w c :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hF₂
    _ ≤ F₂ * (F₁ * ∑ c, h c ^ 2) := mul_le_mul_of_nonneg_left henergy hF₂
    _ = _ := by ring

variable [DecidableEq C]

def transformedBlock (p : FinDist C) (m : D → C → ℝ) (i : D) (c b : C) : ℝ :=
  potentialDiagonal p c * (p.w b - if b = c then 1 else 0) * Real.sqrt (m i b)

def blockAction (p : FinDist C) (m h : D → C → ℝ) (c : C) : ℝ :=
  ∑ i, ∑ b, transformedBlock p m i c b * h i b

def blockTranspose (p : FinDist C) (m : D → C → ℝ) (h : C → ℝ) (i : D) (b : C) : ℝ :=
  ∑ c, transformedBlock p m i c b * h c

theorem blockTranspose_formula (p : FinDist C) (m : D → C → ℝ)
    (h : C → ℝ) (i : D) (b : C) :
    blockTranspose p m h i b = Real.sqrt (m i b) *
      (p.w b * ∑ c, potentialDiagonal p c * h c - potentialDiagonal p b * h b) := by
  unfold blockTranspose transformedBlock
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
  have hl : (∑ c, potentialDiagonal p c * p.w b * Real.sqrt (m i b) * h c) =
      Real.sqrt (m i b) * p.w b * ∑ c, potentialDiagonal p c * h c := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [hl]
  simp only [mul_comm, mul_assoc, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq,
      mem_univ, ↓reduceIte, mul_left_comm]

theorem blockTranspose_energy (p : FinDist C) (m : D → C → ℝ)
    (hm : ∀ i c, 0 ≤ m i c) (h : C → ℝ) :
    (∑ i, ∑ b, blockTranspose p m h i b ^ 2) =
      transposeEnergy p (fun c => ∑ i, m i c) h := by
  simp_rw [blockTranspose_formula, mul_pow, Real.sq_sqrt (hm _ _)]
  rw [Finset.sum_comm]
  unfold transposeEnergy
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_mul]
  ring

theorem block_adjoint_identity (p : FinDist C) (m h : D → C → ℝ) (g : C → ℝ) :
    (∑ c, g c * blockAction p m h c) = ∑ i, ∑ b, h i b * blockTranspose p m g i b := by
  simp only [blockAction, blockTranspose, Finset.mul_sum]
  calc
    _ = ∑ i, ∑ c, ∑ b, g c * (transformedBlock p m i c b * h i b) := Finset.sum_comm
    _ = ∑ i, ∑ b, ∑ c, g c * (transformedBlock p m i c b * h i b) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      ring

theorem blockAction_energy_le (p : FinDist C) (hp : ∀ c, 0 < p.w c)
    (m h : D → C → ℝ) (hm : ∀ i c, 0 ≤ m i c)
    {F₁ F₂ : ℝ} (hF₁ : 0 ≤ F₁) (hF₂ : 0 ≤ F₂)
    (h₁ : ∀ c, 1 / (1 - p.w c) ^ 2 ≤ F₁)
    (h₂ : ∀ c, p.w c * (∑ i, m i c) ≤ F₂) :
    (∑ c, blockAction p m h c ^ 2) ≤ F₁ * F₂ * ∑ i, ∑ b, h i b ^ 2 := by
  let y := blockAction p m h
  let Y : ℝ := ∑ c, y c ^ 2
  let H : ℝ := ∑ i, ∑ b, h i b ^ 2
  have hY : 0 ≤ Y := Finset.sum_nonneg fun c _ => sq_nonneg _
  have hH : 0 ≤ H := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have hadj : Y = ∑ i, ∑ b, h i b * blockTranspose p m y i b := by
    simpa only [Y, y, pow_two] using block_adjoint_identity p m h y
  have hcs : Y ^ 2 ≤ H * ∑ i, ∑ b, blockTranspose p m y i b ^ 2 := by
    rw [hadj]
    have hh := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (D × C))
      (fun ib => h ib.1 ib.2) (fun ib => blockTranspose p m y ib.1 ib.2)
    simpa only [Fintype.sum_prod_type, H] using hh
  rw [blockTranspose_energy p m hm] at hcs
  have ht := transposeEnergy_le p hp (fun c => ∑ i, m i c) y hF₂ h₁ h₂
  have hmul := mul_le_mul_of_nonneg_left ht hH
  change Y ≤ F₁ * F₂ * H
  by_cases hy0 : Y = 0
  · rw [hy0]
    exact mul_nonneg (mul_nonneg hF₁ hF₂) hH
  · have hypos : 0 < Y := lt_of_le_of_ne hY (Ne.symm hy0)
    have hbound : Y * Y ≤ (F₁ * F₂ * H) * Y := by
      change H * transposeEnergy p (fun c => ∑ i, m i c) y ≤ H * (F₁ * F₂ * Y) at hmul
      change Y ^ 2 ≤ H * transposeEnergy p (fun c => ∑ i, m i c) y at hcs
      linarith
    exact (mul_le_mul_iff_left₀ hypos).mp (by simpa only [mul_comm] using hbound)

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open Finset PottsCI

set_option linter.unusedSectionVars false

noncomputable section

variable {C D : Type*} [Fintype C] [Fintype D] [DecidableEq C]

structure LocalRecursion (C D : Type*) [Fintype C] [Fintype D] where
  unary : C → ℝ
  unary_pos : ∀ c, 0 < unary c
  unary_le_one : ∀ c, unary c ≤ 1
  input : D → C → ℝ
  childDegree : D → ℕ
  childPalette : D → ℝ
  child_slack : ∀ i, (childDegree i : ℝ) + 4 ≤ childPalette i
  input_nonneg : ∀ i c, 0 ≤ input i c
  input_cap : ∀ i c, input i c ≤ messageCap (childDegree i) (childPalette i)
  input_mass : ∀ i, ∑ c, input i c ≤ 1
  palette : ℝ
  palette_lower : palette ≤ ∑ c, unary c
  parent_slack : (Fintype.card D : ℝ) + 4 ≤ palette

namespace LocalRecursion

variable (I : LocalRecursion C D)

theorem palette_pos : 0 < I.palette := by
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  linarith [I.parent_slack]

theorem input_quarter (i : D) (c : C) : I.input i c ≤ 1 / 4 :=
  (I.input_cap i c).trans (messageCap_bounds (I.child_slack i)).2

theorem partition_pos : 0 < messagePartition I.unary I.input := by
  have hfour := messagePartition_ge_four
    (fun c => ⟨(I.unary_pos c).le, I.unary_le_one c⟩) I.palette_lower
    (show (1 : ℝ) ≤ 1 from le_rfl)
    (fun i => show MessageDomain 1 (I.input i) from
      ⟨fun c => ⟨I.input_nonneg i c, I.input_quarter i c⟩, I.input_mass i⟩)
    (show 4 ≤ I.palette - (Fintype.card D : ℝ) by linarith [I.parent_slack])
  linarith

def law : FinDist C := messageLaw I.unary I.input
  (fun c => messageWeight_nonneg (fun b => (I.unary_pos b).le)
    (fun i b => by linarith [I.input_quarter i b]) c) I.partition_pos

theorem law_pos (c : C) : 0 < I.law.w c := messageMarginal_pos I.unary_pos
  (fun i b => by linarith [I.input_quarter i b]) I.partition_pos c

def parentOdds : ℝ := messageOddsBound (Fintype.card D) I.palette

def parentEntropy : ℝ := entropyCorrection I.parentOdds

def childEntropy (i : D) : ℝ := entropyCorrection (messageOddsBound (I.childDegree i) (I.childPalette i))

theorem law_lt_one (c : C) : I.law.w c < 1 :=
  (sharp_message_marginal I.unary I.input
    (fun b => ⟨(I.unary_pos b).le, I.unary_le_one b⟩) I.palette_lower I.parent_slack
    (fun i b => ⟨I.input_nonneg i b, I.input_quarter i b⟩) I.input_mass c).2.1

theorem law_odds_le (c : C) : I.law.w c / (1 - I.law.w c) ≤ I.parentOdds :=
  (sharp_message_marginal I.unary I.input
    (fun b => ⟨(I.unary_pos b).le, I.unary_le_one b⟩) I.palette_lower I.parent_slack
    (fun i b => ⟨I.input_nonneg i b, I.input_quarter i b⟩) I.input_mass c).2.2.1

theorem law_occupancy_le (c : C) :
    I.law.w c * (∑ i, I.input i c) ≤
      Real.exp (-1 + ((∑ i, I.childEntropy i) + (Fintype.card D : ℝ)) / I.palette) / I.palette := by
  have h := message_occupancy_bound I.unary I.input
    (fun i => messageCap (I.childDegree i) (I.childPalette i))
    (fun b => ⟨(I.unary_pos b).le, I.unary_le_one b⟩) I.palette_pos I.palette_lower
    (fun i => ⟨(messageCap_bounds (I.child_slack i)).1,
      lt_of_le_of_lt (messageCap_bounds (I.child_slack i)).2 (by norm_num)⟩)
    (fun i b => ⟨I.input_nonneg i b, I.input_cap i b⟩) I.input_mass c
  simp_rw [cap_log_eq_entropy (I.child_slack _)] at h
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, childEntropy, law, messageLaw] using h

theorem inverse_square_bound (c : C) :
    1 / (1 - I.law.w c) ^ 2 ≤ Real.exp (2 * I.parentOdds) := by
  have hp : 0 < 1 - I.law.w c := sub_pos.mpr (I.law_lt_one c)
  have hi : 1 / (1 - I.law.w c) = 1 + I.law.w c / (1 - I.law.w c) := by field_simp; ring
  have hb : 1 / (1 - I.law.w c) ≤ Real.exp I.parentOdds := by
    rw [hi]
    linarith [I.law_odds_le c, Real.add_one_le_exp I.parentOdds]
  have hs := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / (1 - I.law.w c)) hb 2
  have he : Real.exp I.parentOdds ^ 2 = Real.exp (2 * I.parentOdds) := by
    simpa only [Nat.cast_ofNat] using (Real.exp_nat_mul I.parentOdds 2).symm
  simpa only [div_pow, one_pow, he] using hs

theorem parent_weight_bound : 1 / (1 - I.parentEntropy) ≤ Real.exp (I.parentOdds / 2) :=
  entropy_weight_inverse_bound (messageOddsBound_pos I.parent_slack)
    (messageOddsBound_le_third I.parent_slack)

theorem parent_weight_nonneg : 0 ≤ 1 / (1 - I.parentEntropy) := by
  apply div_nonneg zero_le_one
  exact sub_nonneg.mpr (entropyCorrection_lt_one (messageOddsBound_pos I.parent_slack)
    (messageOddsBound_le_third I.parent_slack)).le

theorem weighted_matrix_contraction (h : D → C → ℝ) {q T : ℝ}
    (hq : I.palette ≤ q) (hT : 0 ≤ T)
    (hh : ∀ i, (∑ c, h i c ^ 2) ≤ T * (1 - I.childEntropy i)) :
    (1 / (1 - I.parentEntropy)) * (∑ c, blockAction I.law I.input h c ^ 2) ≤
      Real.exp (-8 / (81 * q)) * T := by
  let S : ℝ := ∑ i, I.childEntropy i
  let d : ℝ := Fintype.card D
  let E : ℝ := ∑ c, blockAction I.law I.input h c ^ 2
  let F₁ : ℝ := Real.exp (2 * I.parentOdds)
  let F₂ : ℝ := Real.exp (-1 + (S + d) / I.palette) / I.palette
  have hF₁ : 0 ≤ F₁ := (Real.exp_pos _).le
  have hF₂ : 0 ≤ F₂ := div_nonneg (Real.exp_pos _).le I.palette_pos.le
  have hin : (∑ i, ∑ c, h i c ^ 2) ≤ T * (d - S) := by
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset D)) (fun i _ => hh i)
    simpa only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, d, S] using hs
  have hb := blockAction_energy_le I.law I.law_pos I.input h I.input_nonneg hF₁ hF₂
    I.inverse_square_bound I.law_occupancy_le
  have hE : E ≤ F₁ * F₂ * (T * (d - S)) := hb.trans
    (mul_le_mul_of_nonneg_left hin (mul_nonneg hF₁ hF₂))
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun c _ => sq_nonneg _
  calc
    _ ≤ Real.exp (I.parentOdds / 2) * E :=
      mul_le_mul_of_nonneg_right I.parent_weight_bound hE0
    _ ≤ Real.exp (I.parentOdds / 2) * (F₁ * F₂ * (T * (d - S))) :=
      mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le
    _ = Real.exp (I.parentOdds / 2) * F₁ * F₂ * (T * (d - S)) := by ring
    _ ≤ Real.exp ((5 / 2 : ℝ) * I.parentOdds - 8 / I.palette) * T :=
      weighted_amortization I.palette_pos I.parent_slack hT
    _ ≤ Real.exp (-8 / (81 * q)) * T := mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (contraction_exponent_margin I.parent_slack hq)) hT

end LocalRecursion

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open Finset PottsCI

set_option linter.unusedSectionVars false

noncomputable section

def messagePotential (t : ℝ) : ℝ :=
  Real.log (1 + Real.sqrt t) - Real.log (1 - Real.sqrt t)

theorem messagePotential_eq_artanh {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    messagePotential t = 2 * Real.artanh (Real.sqrt t) := by
  have hs0 := Real.sqrt_nonneg t
  have hs1 : Real.sqrt t < 1 := by
    nlinarith [Real.sq_sqrt ht]
  rw [Real.artanh_eq_half_log (by constructor <;> linarith),
    Real.log_div (by linarith) (by linarith)]
  unfold messagePotential
  ring

theorem hasDerivAt_messagePotential {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    HasDerivAt messagePotential (1 / (Real.sqrt t * (1 - t))) t := by
  have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hs1 : Real.sqrt t < 1 := by
    nlinarith [Real.sq_sqrt ht.le]
  have hd := (((Real.hasDerivAt_sqrt ht.ne').const_add 1).log
      (show 1 + Real.sqrt t ≠ 0 by linarith)).sub
    (((Real.hasDerivAt_sqrt ht.ne').const_sub 1).log
      (show 1 - Real.sqrt t ≠ 0 by linarith))
  change HasDerivAt messagePotential _ t at hd
  apply hd.congr_deriv
  field_simp [hs0.ne', show 1 + Real.sqrt t ≠ 0 by linarith,
    show 1 - Real.sqrt t ≠ 0 by linarith, show 1 - t ≠ 0 by linarith]
  linarith [Real.sq_sqrt ht.le]

theorem hasDerivAt_product_logarithmic {E : Type*} (s : Finset E)
    (f : E → ℝ → ℝ) (v : E → ℝ) (t : ℝ)
    (h : ∀ i ∈ s, HasDerivAt (f i) (f i t * v i) t) :
    HasDerivAt (fun u => ∏ i ∈ s, f i u)
      ((∏ i ∈ s, f i t) * ∑ i ∈ s, v i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty, sum_empty, mul_zero] using hasDerivAt_const t (1 : ℝ)
  | @insert i s hi ih =>
    have hi' := h i (Finset.mem_insert_self _ _)
    have hs := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hd := hi'.mul hs
    change HasDerivAt (fun u => f i u * ∏ j ∈ s, f j u) _ t at hd
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact hd.congr_deriv (by ring)

variable {C D : Type*} [Fintype C] [Fintype D] [DecidableEq C]

theorem hasDerivAt_messageWeight (a : C → ℝ) (m : ℝ → D → C → ℝ)
    (h : D → C → ℝ) (t : ℝ)
    (hm : ∀ i c, HasDerivAt (fun u => m u i c)
      ((1 - m t i c) * (Real.sqrt (m t i c) * h i c)) t) (c : C) :
    HasDerivAt (fun u => messageWeight a (m u) c)
      (messageWeight a (m t) c * (-∑ i, Real.sqrt (m t i c) * h i c)) t := by
  have hd := hasDerivAt_product_logarithmic (Finset.univ : Finset D)
    (fun i u => 1 - m u i c) (fun i => -(Real.sqrt (m t i c) * h i c)) t
    (fun i _ => (hm i c).const_sub 1 |>.congr_deriv (by ring))
  simpa only [messageWeight, mul_neg, mul_assoc, sum_neg_distrib] using hd.const_mul (a c)

theorem hasDerivAt_messageMarginal (a : C → ℝ) (m : ℝ → D → C → ℝ)
    (h : D → C → ℝ) (t : ℝ)
    (hm : ∀ i c, HasDerivAt (fun u => m u i c)
      ((1 - m t i c) * (Real.sqrt (m t i c) * h i c)) t)
    (hZ : messagePartition a (m t) ≠ 0) (c : C) :
    HasDerivAt (fun u => messageMarginal a (m u) c)
      (messageMarginal a (m t) c *
        ((∑ b, messageMarginal a (m t) b * ∑ i, Real.sqrt (m t i b) * h i b) -
          ∑ i, Real.sqrt (m t i c) * h i c)) t := by
  have hdw := hasDerivAt_messageWeight a m h t hm
  have hdZ := HasDerivAt.fun_sum (u := (Finset.univ : Finset C)) (fun b _ => hdw b)
  have hd := (hdw c).div hdZ hZ
  change HasDerivAt (fun u => messageMarginal a (m u) c) _ t at hd
  apply hd.congr_deriv
  simp only [messageMarginal, mul_neg, Finset.sum_neg_distrib]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  unfold messagePartition at hZ ⊢
  field_simp
  ring

theorem hasDerivAt_transformed_message (a : C → ℝ) (m : ℝ → D → C → ℝ)
    (h : D → C → ℝ) (t : ℝ)
    (hm : ∀ i c, HasDerivAt (fun u => m u i c)
      ((1 - m t i c) * (Real.sqrt (m t i c) * h i c)) t)
    (hw : ∀ c, 0 ≤ messageWeight a (m t) c)
    (hZ : 0 < messagePartition a (m t))
    (hp : ∀ c, 0 < messageMarginal a (m t) c ∧ messageMarginal a (m t) c < 1)
    (c : C) :
    HasDerivAt (fun u => messagePotential (messageMarginal a (m u) c))
      (blockAction (messageLaw a (m t) hw hZ) (m t) h c) t := by
  let p := messageLaw a (m t) hw hZ
  have hd := (hasDerivAt_messagePotential (hp c).1 (hp c).2).comp t
    (hasDerivAt_messageMarginal a m h t hm hZ.ne' c)
  have hs : 0 < Real.sqrt (p.w c) := Real.sqrt_pos.mpr (hp c).1
  have hs2 : Real.sqrt (p.w c) ^ 2 = p.w c := Real.sq_sqrt (hp c).1.le
  have hb : blockAction p (m t) h c =
      (Real.sqrt (p.w c) / (1 - p.w c)) *
        ((∑ b, p.w b * ∑ i, Real.sqrt (m t i b) * h i b) -
          ∑ i, Real.sqrt (m t i c) * h i c) := by
    unfold blockAction transformedBlock potentialDiagonal
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    congr 2
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
  apply hd.congr_deriv
  change 1 / (Real.sqrt (p.w c) * (1 - p.w c)) *
    (p.w c * ((∑ b, p.w b * ∑ i, Real.sqrt (m t i b) * h i b) -
      ∑ i, Real.sqrt (m t i c) * h i c)) =
    blockAction p (m t) h c
  rw [hb]
  field_simp [hs.ne', show 1 - p.w c ≠ 0 from (sub_pos.mpr (hp c).2).ne']
  rw [hs2]

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open Finset Set

noncomputable section

def inversePotential (u : ℝ) : ℝ := ((Real.exp u - 1) / (Real.exp u + 1)) ^ 2

theorem inversePotential_nonneg (u : ℝ) : 0 ≤ inversePotential u := sq_nonneg _

theorem sqrt_inversePotential {u : ℝ} (hu : 0 ≤ u) :
    Real.sqrt (inversePotential u) = (Real.exp u - 1) / (Real.exp u + 1) := by
  unfold inversePotential
  rw [Real.sqrt_sq (div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hu))
    (by positivity))]

theorem inversePotential_messagePotential {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    inversePotential (messagePotential t) = t := by
  have hs1 : Real.sqrt t < 1 := by nlinarith [Real.sqrt_nonneg t, Real.sq_sqrt ht]
  have he : Real.exp (messagePotential t) = (1 + Real.sqrt t) / (1 - Real.sqrt t) := by
    rw [messagePotential, Real.exp_sub, Real.exp_log (by positivity),
      Real.exp_log (by linarith)]
  unfold inversePotential
  rw [he]
  have hratio : (((1 + Real.sqrt t) / (1 - Real.sqrt t) - 1) /
      ((1 + Real.sqrt t) / (1 - Real.sqrt t) + 1)) = Real.sqrt t := by
    field_simp [show 1 - Real.sqrt t ≠ 0 by linarith,
      show (1 + Real.sqrt t) / (1 - Real.sqrt t) + 1 ≠ 0 by positivity]
    ring
  rw [hratio, Real.sq_sqrt ht]

theorem messagePotential_nonneg {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    0 ≤ messagePotential t := by
  rw [messagePotential_eq_artanh ht ht1]
  exact mul_nonneg (by norm_num) (Real.artanh_nonneg (Real.sqrt_nonneg _))

theorem messagePotential_quarter : messagePotential (1 / 4) = Real.log 3 := by
  have hs : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by norm_num
  rw [messagePotential, hs, ← Real.log_div (by norm_num) (by norm_num)]
  norm_num

theorem messagePotential_mono {t r : ℝ} (ht : 0 ≤ t) (htr : t ≤ r) (hr : r < 1) :
    messagePotential t ≤ messagePotential r := by
  rw [messagePotential_eq_artanh ht (htr.trans_lt hr),
    messagePotential_eq_artanh (ht.trans htr) hr]
  have hs1 : Real.sqrt r < 1 := by nlinarith [Real.sqrt_nonneg r, Real.sq_sqrt (ht.trans htr)]
  exact mul_le_mul_of_nonneg_left
    (Real.artanh_le_artanh (by linarith [Real.sqrt_nonneg t]) hs1 (Real.sqrt_le_sqrt htr))
    (by norm_num)

theorem messagePotential_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 4)) :
    messagePotential t ∈ Icc (0 : ℝ) (Real.log 3) := by
  refine ⟨messagePotential_nonneg ht.1 (by linarith [ht.2]), ?_⟩
  rw [← messagePotential_quarter]
  exact messagePotential_mono ht.1 ht.2 (by norm_num)

def inversePotentialDeriv (u : ℝ) : ℝ :=
  4 * Real.exp u * (Real.exp u - 1) / (Real.exp u + 1) ^ 3

theorem hasDerivAt_inversePotential (u : ℝ) :
    HasDerivAt inversePotential (inversePotentialDeriv u) u := by
  have he := Real.hasDerivAt_exp u
  have hd := ((he.sub_const 1).div (he.add_const 1) (by positivity)).pow 2
  change HasDerivAt inversePotential _ u at hd
  apply hd.congr_deriv
  simp only [Pi.div_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  unfold inversePotentialDeriv
  field_simp [show Real.exp u + 1 ≠ 0 by positivity]
  ring

theorem hasDerivAt_inversePotentialDeriv (u : ℝ) :
    HasDerivAt inversePotentialDeriv
      (4 * Real.exp u * (-(Real.exp u) ^ 2 + 4 * Real.exp u - 1) /
        (Real.exp u + 1) ^ 4) u := by
  have he := Real.hasDerivAt_exp u
  have hd := (((he.const_mul 4).mul (he.sub_const 1)).div
    ((he.add_const 1).pow 3) (by change (Real.exp u + 1) ^ 3 ≠ 0; positivity))
  change HasDerivAt inversePotentialDeriv _ u at hd
  apply hd.congr_deriv
  simp only [Pi.pow_apply, Pi.mul_apply]
  field_simp
  ring

theorem inversePotential_deriv_formula {u : ℝ} (hu : 0 ≤ u) :
    inversePotentialDeriv u =
      (1 - inversePotential u) * Real.sqrt (inversePotential u) := by
  rw [sqrt_inversePotential hu]
  unfold inversePotentialDeriv inversePotential
  field_simp
  ring

theorem convexOn_inversePotential : ConvexOn ℝ (Icc 0 (Real.log 3)) inversePotential := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (fun u _ => (hasDerivAt_inversePotential u).continuousAt.continuousWithinAt)
    (fun u _ => (hasDerivAt_inversePotential u).hasDerivWithinAt)
    (fun u _ => (hasDerivAt_inversePotentialDeriv u).hasDerivWithinAt)
  intro u hu
  have hu' : u ∈ Icc 0 (Real.log 3) := interior_subset hu
  have hlo : 1 ≤ Real.exp u := Real.one_le_exp_iff.mpr hu'.1
  have hhi : Real.exp u ≤ 3 := by
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 3)] using Real.exp_le_exp.mpr hu'.2
  apply div_nonneg
  · apply mul_nonneg (by positivity)
    linarith [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
  · positivity

theorem potential_interpolation_le {t r z : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (1 / 4)) (hr : r ∈ Icc (0 : ℝ) (1 / 4))
    (hz : z ∈ Icc (0 : ℝ) 1) :
    inversePotential ((1 - z) * messagePotential t + z * messagePotential r) ≤
      (1 - z) * t + z * r := by
  have h := convexOn_inversePotential.2 (messagePotential_mem ht) (messagePotential_mem hr)
    (sub_nonneg.mpr hz.2) hz.1 (by ring : (1 - z) + z = 1)
  simpa only [smul_eq_mul, inversePotential_messagePotential ht.1 (by linarith [ht.2]),
    inversePotential_messagePotential hr.1 (by linarith [hr.2])] using h

variable {C : Type*} [Fintype C]

theorem potential_interpolation_domain (m n : C → ℝ) {B s z : ℝ}
    (hm : ∀ c, 0 ≤ m c ∧ m c ≤ B) (hn : ∀ c, 0 ≤ n c ∧ n c ≤ B)
    (hB : B ≤ 1 / 4) (hms : ∑ c, m c ≤ s) (hns : ∑ c, n c ≤ s)
    (hz : z ∈ Icc (0 : ℝ) 1) :
    (∀ c, 0 ≤ inversePotential ((1 - z) * messagePotential (m c) + z * messagePotential (n c)) ∧
      inversePotential ((1 - z) * messagePotential (m c) + z * messagePotential (n c)) ≤ B) ∧
    (∑ c, inversePotential ((1 - z) * messagePotential (m c) + z * messagePotential (n c))) ≤ s := by
  have hinterp (c : C) := potential_interpolation_le
    ⟨(hm c).1, (hm c).2.trans hB⟩ ⟨(hn c).1, (hn c).2.trans hB⟩ hz
  refine ⟨fun c => ⟨inversePotential_nonneg _, (hinterp c).trans ?_⟩, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left (hm c).2 (sub_nonneg.mpr hz.2),
      mul_le_mul_of_nonneg_left (hn c).2 hz.1]
  · have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset C)) (fun c _ => hinterp c)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    linarith [mul_le_mul_of_nonneg_left hms (sub_nonneg.mpr hz.2),
      mul_le_mul_of_nonneg_left hns hz.1]

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open Finset PottsCI

noncomputable section

def scaledRowFactor (s p : ℝ) : ℝ := Real.sqrt s * (1 - p) / (1 - s * p)

theorem scaledRowFactor_mem {s p : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hp : 0 ≤ p) (hp1 : p < 1) : scaledRowFactor s p ∈ Set.Icc (0 : ℝ) 1 := by
  have hsp : s * p < 1 := (mul_le_of_le_one_left hp hs1).trans_lt hp1
  have hsq : Real.sqrt s ≤ 1 := by nlinarith [Real.sq_sqrt hs, Real.sqrt_nonneg s]
  constructor
  · exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith)) (by linarith)
  · apply (div_le_one (show 0 < 1 - s * p by linarith)).mpr
    have hh := mul_nonneg (sub_nonneg.mpr hsq)
      (show 0 ≤ 1 + Real.sqrt s * p by positivity)
    nlinarith [Real.sq_sqrt hs]

theorem scaled_potential_derivative {s p : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hp : 0 < p) (hp1 : p < 1) :
    (1 / (Real.sqrt (s * p) * (1 - s * p))) * s =
      scaledRowFactor s p * (1 / (Real.sqrt p * (1 - p))) := by
  have hsp : s * p < 1 := (mul_le_of_le_one_left hp.le hs1).trans_lt hp1
  have hrs : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hrp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  unfold scaledRowFactor
  rw [Real.sqrt_mul hs.le]
  field_simp [hrs.ne', hrp.ne', show 1 - p ≠ 0 by linarith,
    show 1 - s * p ≠ 0 by linarith]
  linarith [Real.sq_sqrt hs.le]

variable {C D : Type*} [Fintype C] [Fintype D] [DecidableEq C]

theorem hasDerivAt_scaled_transformed_message (a : C → ℝ) (m : ℝ → D → C → ℝ)
    (h : D → C → ℝ) (t : ℝ) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hm : ∀ i c, HasDerivAt (fun u => m u i c)
      ((1 - m t i c) * (Real.sqrt (m t i c) * h i c)) t)
    (hw : ∀ c, 0 ≤ messageWeight a (m t) c)
    (hZ : 0 < messagePartition a (m t))
    (hp : ∀ c, 0 < messageMarginal a (m t) c ∧ messageMarginal a (m t) c < 1)
    (c : C) :
    HasDerivAt (fun u => messagePotential (s * messageMarginal a (m u) c))
      (scaledRowFactor s (messageMarginal a (m t) c) *
        blockAction (messageLaw a (m t) hw hZ) (m t) h c) t := by
  have hd := hasDerivAt_messageMarginal a m h t hm hZ.ne' c
  have hds := (hasDerivAt_messagePotential (mul_pos hs (hp c).1)
    ((mul_le_of_le_one_left (hp c).1.le hs1).trans_lt (hp c).2)).comp t (hd.const_mul s)
  have hdu := hasDerivAt_transformed_message a m h t hm hw hZ hp c
  have hbase := (hasDerivAt_messagePotential (hp c).1 (hp c).2).comp t hd
  change HasDerivAt (fun u => messagePotential (messageMarginal a (m u) c)) _ t at hbase
  have he := hbase.unique hdu
  apply hds.congr_deriv
  rw [← he, ← mul_assoc,
    scaled_potential_derivative hs hs1 (hp c).1 (hp c).2, mul_assoc]

theorem LocalRecursion.weighted_scaled_matrix_contraction (I : LocalRecursion C D)
    (h : D → C → ℝ) {s q T : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hq : I.palette ≤ q) (hT : 0 ≤ T)
    (hh : ∀ i, (∑ c, h i c ^ 2) ≤ T * (1 - I.childEntropy i)) :
    (1 / (1 - I.parentEntropy)) *
      (∑ c, (scaledRowFactor s (I.law.w c) * blockAction I.law I.input h c) ^ 2) ≤
      Real.exp (-8 / (81 * q)) * T := by
  apply le_trans _ (I.weighted_matrix_contraction h hq hT hh)
  apply mul_le_mul_of_nonneg_left _ I.parent_weight_nonneg
  apply Finset.sum_le_sum
  intro c _
  rw [mul_pow]
  apply mul_le_of_le_one_left (sq_nonneg _)
  have hf := scaledRowFactor_mem hs hs1 (I.law.nonneg c) (I.law_lt_one c)
  nlinarith [hf.1, hf.2]

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open Finset Set PottsCI

set_option linter.unusedSectionVars false

noncomputable section

variable {C D : Type*} [Fintype C] [Fintype D] [DecidableEq C]

theorem finite_curve_energy (f df : ℝ → C → ℝ) {W K : ℝ}
    (hW : 0 ≤ W) (hK : 0 ≤ K)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, HasDerivAt (fun u => f u c) (df t c) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, W * (∑ c, df t c ^ 2) ≤ K) :
    W * (∑ c, (f 1 c - f 0 c) ^ 2) ≤ K := by
  let v : C → ℝ := fun c => f 1 c - f 0 c
  let E : ℝ := ∑ c, v c ^ 2
  let g : ℝ → ℝ := fun t => ∑ c, v c * f t c
  let dg : ℝ → ℝ := fun t => ∑ c, v c * df t c
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g (dg t) t :=
    HasDerivAt.fun_sum fun c _ => (hd t ht c).const_mul (v c)
  obtain ⟨t, ht, hmean⟩ := exists_hasDerivAt_eq_slope g dg (by norm_num : (0 : ℝ) < 1)
    (fun z hz => (hg z hz).continuousAt.continuousWithinAt)
    (fun z hz => hg z (Ioo_subset_Icc_self hz))
  have hgdiff : g 1 - g 0 = E := by
    change (∑ c, v c * f 1 c) - (∑ c, v c * f 0 c) = ∑ c, v c ^ 2
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro c _
    dsimp [v]
    ring
  have hmean' : dg t = E := by simpa only [hgdiff, sub_zero, div_one] using hmean
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset C) v (df t)
  change dg t ^ 2 ≤ E * ∑ c, df t c ^ 2 at hcs
  rw [hmean'] at hcs
  have hE : 0 ≤ E := Finset.sum_nonneg fun c _ => sq_nonneg _
  change W * E ≤ K
  by_cases he : E = 0
  · simpa only [he, mul_zero] using hK
  · have hep : 0 < E := lt_of_le_of_ne hE (Ne.symm he)
    have h1 := mul_le_mul_of_nonneg_left hcs hW
    have h2 := mul_le_mul_of_nonneg_left (hb t (Ioo_subset_Icc_self ht)) hE
    have hh : E * (W * E) ≤ E * K := by linarith
    exact (mul_le_mul_iff_right₀ hep).mp (by simpa only [mul_comm E] using hh)

def potentialSegment (m n : D → C → ℝ) (z : ℝ) (i : D) (c : C) : ℝ :=
  inversePotential ((1 - z) * messagePotential (m i c) + z * messagePotential (n i c))

theorem potentialSegment_zero (m n : D → C → ℝ)
    (hm : ∀ i c, 0 ≤ m i c ∧ m i c < 1) : potentialSegment m n 0 = m := by
  funext i c
  simp only [potentialSegment, sub_zero, one_mul, zero_mul, add_zero,
    inversePotential_messagePotential (hm i c).1 (hm i c).2]

theorem potentialSegment_one (m n : D → C → ℝ)
    (hn : ∀ i c, 0 ≤ n i c ∧ n i c < 1) : potentialSegment m n 1 = n := by
  funext i c
  simp only [potentialSegment, sub_self, zero_mul, one_mul, zero_add,
    inversePotential_messagePotential (hn i c).1 (hn i c).2]

theorem hasDerivAt_potentialSegment (m n : D → C → ℝ)
    (hm : ∀ i c, 0 ≤ m i c ∧ m i c < 1)
    (hn : ∀ i c, 0 ≤ n i c ∧ n i c < 1)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (i : D) (c : C) :
    HasDerivAt (fun u => potentialSegment m n u i c)
      ((1 - potentialSegment m n z i c) *
        (Real.sqrt (potentialSegment m n z i c) *
          (messagePotential (n i c) - messagePotential (m i c)))) z := by
  let a := messagePotential (m i c)
  let b := messagePotential (n i c)
  have ha : 0 ≤ a := messagePotential_nonneg (hm i c).1 (hm i c).2
  have hb : 0 ≤ b := messagePotential_nonneg (hn i c).1 (hn i c).2
  have hu : 0 ≤ (1 - z) * a + z * b :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hz.2) ha) (mul_nonneg hz.1 hb)
  have hdinner := (((hasDerivAt_id z).const_sub 1).mul_const a).add
    ((hasDerivAt_id z).mul_const b)
  have hd := (hasDerivAt_inversePotential ((1 - z) * a + z * b)).comp z hdinner
  change HasDerivAt (fun u => potentialSegment m n u i c) _ z at hd
  apply hd.congr_deriv
  rw [inversePotential_deriv_formula hu]
  change (1 - potentialSegment m n z i c) * Real.sqrt (potentialSegment m n z i c) *
    (-1 * a + 1 * b) = _
  ring

namespace LocalRecursion

variable (I : LocalRecursion C D) (n : D → C → ℝ)
  (hn0 : ∀ i c, 0 ≤ n i c)
  (hncap : ∀ i c, n i c ≤ messageCap (I.childDegree i) (I.childPalette i))
  (hnmass : ∀ i, ∑ c, n i c ≤ 1)

def interpolate (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : LocalRecursion C D where
  unary := I.unary
  unary_pos := I.unary_pos
  unary_le_one := I.unary_le_one
  input := potentialSegment I.input n z
  childDegree := I.childDegree
  childPalette := I.childPalette
  child_slack := I.child_slack
  input_nonneg := fun _ _ => inversePotential_nonneg _
  input_cap := fun i c =>
    ((potential_interpolation_domain (I.input i) (n i)
      (fun c => ⟨I.input_nonneg i c, I.input_cap i c⟩)
      (fun c => ⟨hn0 i c, hncap i c⟩) (messageCap_bounds (I.child_slack i)).2
      (I.input_mass i) (hnmass i) hz).1 c).2
  input_mass := fun i =>
    (potential_interpolation_domain (I.input i) (n i)
      (fun c => ⟨I.input_nonneg i c, I.input_cap i c⟩)
      (fun c => ⟨hn0 i c, hncap i c⟩) (messageCap_bounds (I.child_slack i)).2
      (I.input_mass i) (hnmass i) hz).2
  palette := I.palette
  palette_lower := I.palette_lower
  parent_slack := I.parent_slack

include hn0 hncap hnmass in

theorem weighted_finite_difference {s q T : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hq : I.palette ≤ q) (hT : 0 ≤ T)
    (hh : ∀ i, (∑ c, (messagePotential (n i c) - messagePotential (I.input i c)) ^ 2) ≤
      T * (1 - I.childEntropy i)) :
    (1 / (1 - I.parentEntropy)) *
      (∑ c, (messagePotential (s * messageMarginal I.unary n c) -
        messagePotential (s * I.law.w c)) ^ 2) ≤ Real.exp (-8 / (81 * q)) * T := by
  let h : D → C → ℝ := fun i c => messagePotential (n i c) - messagePotential (I.input i c)
  let m : ℝ → D → C → ℝ := potentialSegment I.input n
  let f : ℝ → C → ℝ := fun z c => messagePotential (s * messageMarginal I.unary (m z) c)
  have hmr : ∀ i c, 0 ≤ I.input i c ∧ I.input i c < 1 :=
    fun i c => ⟨I.input_nonneg i c, by linarith [I.input_quarter i c]⟩
  have hnr : ∀ i c, 0 ≤ n i c ∧ n i c < 1 := fun i c =>
    ⟨hn0 i c, (hncap i c).trans_lt ((messageCap_bounds (I.child_slack i)).2.trans_lt (by norm_num))⟩
  have hmder (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) (i : D) (c : C) :
      HasDerivAt (fun u => m u i c)
        ((1 - m z i c) * (Real.sqrt (m z i c) * h i c)) z :=
    hasDerivAt_potentialSegment I.input n hmr hnr hz i c
  let df : ℝ → C → ℝ := fun z c => deriv (fun u => f u c) z
  have hd (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) (c : C) :
      HasDerivAt (fun u => f u c) (df z c) z := by
    let J := I.interpolate n hn0 hncap hnmass z hz
    have hw : ∀ c, 0 ≤ messageWeight I.unary (m z) c := fun c =>
      messageWeight_nonneg (fun b => (I.unary_pos b).le)
        (fun i b => by change J.input i b ≤ 1; linarith [J.input_quarter i b]) c
    have hdz := hasDerivAt_scaled_transformed_message I.unary m h z hs hs1 (hmder z hz)
      hw J.partition_pos (fun c => ⟨J.law_pos c, J.law_lt_one c⟩) c
    exact hdz.differentiableAt.hasDerivAt
  have hb (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
      (1 / (1 - I.parentEntropy)) * (∑ c, df z c ^ 2) ≤
        Real.exp (-8 / (81 * q)) * T := by
    let J := I.interpolate n hn0 hncap hnmass z hz
    have hw : ∀ c, 0 ≤ messageWeight I.unary (m z) c := fun c =>
      messageWeight_nonneg (fun b => (I.unary_pos b).le)
        (fun i b => by change J.input i b ≤ 1; linarith [J.input_quarter i b]) c
    have hid (c : C) : df z c = scaledRowFactor s (J.law.w c) * blockAction J.law J.input h c :=
      (hasDerivAt_scaled_transformed_message I.unary m h z hs hs1 (hmder z hz)
        hw J.partition_pos (fun c => ⟨J.law_pos c, J.law_lt_one c⟩) c).deriv
    simp_rw [hid]
    exact J.weighted_scaled_matrix_contraction h hs.le hs1 hq hT hh
  have hcurve := finite_curve_energy f df I.parent_weight_nonneg
    (mul_nonneg (Real.exp_pos _).le hT) hd hb
  simpa only [f, m, potentialSegment_zero I.input n hmr, potentialSegment_one I.input n hnr,
    law, messageLaw_apply] using hcurve

end LocalRecursion

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open Finset PottsCI

noncomputable section

variable {C : Type*} [Fintype C]

theorem probability_atom_le_one (p : FinDist C) (c : C) : p.w c ≤ 1 := by
  have h := Finset.single_le_sum (fun b (_ : b ∈ (Finset.univ : Finset C)) => p.nonneg b)
    (Finset.mem_univ c)
  simpa only [p.sum_one] using h

def centerByLaw (p : FinDist C) (z : C → ℝ) (c : C) : ℝ := z c - expectReal p z

theorem centerByLaw_energy [Nonempty C] (p : FinDist C) (z : C → ℝ) :
    (∑ c, centerByLaw p z c ^ 2) ≤
      (1 + Real.sqrt (Fintype.card C : ℝ)) ^ 2 * ∑ c, z c ^ 2 := by
  let q : ℝ := Fintype.card C
  let r : ℝ := Real.sqrt q
  let Z : ℝ := ∑ c, z c ^ 2
  let t : ℝ := expectReal p z
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hr : 0 < r := Real.sqrt_pos.mpr hq
  have hr2 : r ^ 2 = q := Real.sq_sqrt hq.le
  have ht : t ^ 2 ≤ Z := by
    have hv := variance_nonneg p z
    rw [← covariance_self, covariance_eq_moment] at hv
    have he : expectReal p (fun c => z c * z c) ≤ Z := by
      apply Finset.sum_le_sum
      intro c _
      simpa only [pow_two] using
        mul_le_of_le_one_left (sq_nonneg (z c)) (probability_atom_le_one p c)
    change 0 ≤ expectReal p (fun c => z c * z c) - t * t at hv
    linarith
  have hpoint (c : C) : r * (z c - t) ^ 2 ≤
      (1 + r) * (r * z c ^ 2 + t ^ 2) := by linarith [sq_nonneg (r * z c + t)]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset C)) (fun c _ => hpoint c)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hsum
  have hbound : r * (∑ c, centerByLaw p z c ^ 2) ≤ r * ((1 + r) ^ 2 * Z) := by
    calc
      _ ≤ (1 + r) * (r * Z + q * t ^ 2) := hsum
      _ ≤ (1 + r) * (r * Z + q * Z) := mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left ht hq.le) _) (by linarith)
      _ = _ := by rw [← hr2]; ring
  exact (mul_le_mul_iff_right₀ hr).mp hbound

def rootInfluenceAction (p : FinDist C) (m h : C → ℝ) (c : C) : ℝ :=
  -centerByLaw p (fun b => Real.sqrt (m b) * h b) c

theorem rootInfluenceAction_energy [Nonempty C] (p : FinDist C) (m h : C → ℝ)
    (hm : ∀ c, 0 ≤ m c ∧ m c ≤ 1 / 4) :
    (∑ c, rootInfluenceAction p m h c ^ 2) ≤
      ((1 + Real.sqrt (Fintype.card C : ℝ)) / 2) ^ 2 * ∑ c, h c ^ 2 := by
  have hdiag : (∑ c, (Real.sqrt (m c) * h c) ^ 2) ≤ (1 / 4 : ℝ) * ∑ c, h c ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c _
    rw [mul_pow, Real.sq_sqrt (hm c).1]
    exact mul_le_mul_of_nonneg_right (hm c).2 (sq_nonneg _)
  calc
    _ = ∑ c, centerByLaw p (fun b => Real.sqrt (m b) * h b) c ^ 2 := by
      simp only [rootInfluenceAction, neg_sq]
    _ ≤ (1 + Real.sqrt (Fintype.card C : ℝ)) ^ 2 *
        ∑ c, (Real.sqrt (m c) * h c) ^ 2 := centerByLaw_energy _ _
    _ ≤ (1 + Real.sqrt (Fintype.card C : ℝ)) ^ 2 * ((1 / 4 : ℝ) * ∑ c, h c ^ 2) :=
      mul_le_mul_of_nonneg_left hdiag (sq_nonneg _)
    _ = _ := by ring

def terminalInfluenceAction (p : FinDist C) (m h : C → ℝ) (c : C) : ℝ :=
  Real.sqrt (m c) / (1 - m c) * centerByLaw p h c

theorem terminal_diagonal_bound {m : ℝ} (hm : 0 ≤ m) (hm1 : m ≤ 1 / 4) :
    0 ≤ Real.sqrt m / (1 - m) ∧ Real.sqrt m / (1 - m) ≤ 2 / 3 := by
  have hd : 0 < 1 - m := by linarith
  have hs : Real.sqrt m ≤ 1 / 2 := by nlinarith [Real.sqrt_nonneg m, Real.sq_sqrt hm]
  refine ⟨div_nonneg (Real.sqrt_nonneg _) hd.le, ?_⟩
  apply (div_le_iff₀ hd).mpr
  linarith

theorem terminalInfluenceAction_energy [Nonempty C] (p : FinDist C) (m h : C → ℝ)
    (hm : ∀ c, 0 ≤ m c ∧ m c ≤ 1 / 4) :
    (∑ c, terminalInfluenceAction p m h c ^ 2) ≤
      (2 * (1 + Real.sqrt (Fintype.card C : ℝ)) / 3) ^ 2 * ∑ c, h c ^ 2 := by
  have hd : (∑ c, terminalInfluenceAction p m h c ^ 2) ≤
      (4 / 9 : ℝ) * ∑ c, centerByLaw p h c ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c _
    rw [terminalInfluenceAction, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hb := terminal_diagonal_bound (hm c).1 (hm c).2
    nlinarith [hb.1, hb.2]
  calc
    _ ≤ (4 / 9 : ℝ) * ∑ c, centerByLaw p h c ^ 2 := hd
    _ ≤ (4 / 9 : ℝ) * ((1 + Real.sqrt (Fintype.card C : ℝ)) ^ 2 * ∑ c, h c ^ 2) :=
      mul_le_mul_of_nonneg_left (centerByLaw_energy p h) (by norm_num)
    _ = _ := by ring

variable [DecidableEq C]

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open Finset PottsCI

set_option linter.unusedSectionVars false

noncomputable section

inductive CavityTree (C : Type*) where
  | node (degree : ℕ) (boundary : C → ℕ) (children : Fin degree → CavityTree C)

namespace CavityTree

variable {C : Type*} [Fintype C] [DecidableEq C]

def degree : CavityTree C → ℕ
  | .node d _ _ => d

def boundary : CavityTree C → C → ℕ
  | .node _ b _ => b

def palette (x : ℝ) (t : CavityTree C) : ℝ :=
  (Fintype.card C : ℝ) - (1 - x) * ∑ c, (t.boundary c : ℝ)

def DegreeBudget (Δ : ℕ) : CavityTree C → Prop
  | .node d b child => d + (∑ c, b c) + 1 ≤ Δ ∧ ∀ i, DegreeBudget Δ (child i)

def probability (x : ℝ) : CavityTree C → C → ℝ
  | .node _ b child => messageMarginal (paletteWeight x b)
      (fun i c => (1 - x) * probability x (child i) c)

theorem palette_slack (t : CavityTree C) {Δ : ℕ} {x : ℝ}
    (hx : 0 ≤ x) (hq : Δ + 3 ≤ Fintype.card C) (hbudget : t.DegreeBudget Δ) :
    (t.degree : ℝ) + 4 ≤ t.palette x := by
  cases t with
  | node d b child =>
    have h := nonroot_four_slack (s := 1 - x) hq hbudget.1 (by linarith)
    simp only [degree, palette, boundary, Nat.cast_sum] at *
    linarith

theorem palette_le_card (t : CavityTree C) {x : ℝ} (hx : x ≤ 1) :
    t.palette x ≤ Fintype.card C := by
  unfold palette
  have hs : 0 ≤ ∑ c, (t.boundary c : ℝ) := Finset.sum_nonneg fun c _ => Nat.cast_nonneg _
  nlinarith

theorem probability_facts (t : CavityTree C) {Δ : ℕ} {x : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hq : Δ + 3 ≤ Fintype.card C)
    (hbudget : t.DegreeBudget Δ) :
    (∀ c, 0 < t.probability x c ∧
      t.probability x c ≤ messageCap t.degree (t.palette x)) ∧
      ∑ c, t.probability x c = 1 := by
  induction t with
  | node d b child ih =>
    have hchild := fun i => ih i (hbudget.2 i)
    let m : Fin d → C → ℝ := fun i c => (1 - x) * (child i).probability x c
    have hm0 (i : Fin d) (c : C) : 0 ≤ m i c :=
      mul_nonneg (by linarith) ((hchild i).1 c).1.le
    have hmcap (i : Fin d) (c : C) :
        m i c ≤ messageCap (child i).degree ((child i).palette x) := by
      calc
        _ ≤ (child i).probability x c := mul_le_of_le_one_left ((hchild i).1 c).1.le (by linarith)
        _ ≤ _ := ((hchild i).1 c).2
    have hmquarter (i : Fin d) (c : C) : m i c ≤ 1 / 4 :=
      (hmcap i c).trans (messageCap_bounds ((child i).palette_slack hx.le hq (hbudget.2 i))).2
    have hmass (i : Fin d) : ∑ c, m i c ≤ 1 := by
      simp only [m, ← Finset.mul_sum, (hchild i).2, mul_one]
      linarith
    let I : LocalRecursion C (Fin d) := {
      unary := paletteWeight x b
      unary_pos := fun c => pow_pos hx _
      unary_le_one := paletteWeight_le_one hx.le hx1 b
      input := m
      childDegree := fun i => (child i).degree
      childPalette := fun i => (child i).palette x
      child_slack := fun i => (child i).palette_slack hx.le hq (hbudget.2 i)
      input_nonneg := hm0
      input_cap := hmcap
      input_mass := hmass
      palette := (CavityTree.node d b child).palette x
      palette_lower := palette_mass_lower hx.le b
      parent_slack := by simpa only [Fintype.card_fin, degree] using
        (CavityTree.node d b child).palette_slack hx.le hq hbudget }
    refine ⟨fun c => ⟨I.law_pos c, ?_⟩, ?_⟩
    · have h := sharp_message_marginal I.unary I.input
        (fun b => ⟨(I.unary_pos b).le, I.unary_le_one b⟩) I.palette_lower I.parent_slack
        (fun i b => ⟨I.input_nonneg i b, I.input_quarter i b⟩) I.input_mass c
      simpa only [I, probability, degree, Fintype.card_fin] using h.2.2.2
    · exact I.law.sum_one

theorem scaled_probability_domain (t : CavityTree C) {Δ : ℕ} {x : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hq : Δ + 3 ≤ Fintype.card C)
    (hbudget : t.DegreeBudget Δ) :
    MessageDomain (1 - x) (fun c => (1 - x) * t.probability x c) := by
  have h := t.probability_facts hx hx1 hq hbudget
  have hcap := messageCap_bounds (t.palette_slack hx.le hq hbudget)
  refine ⟨fun c => ⟨mul_nonneg (by linarith) (h.1 c).1.le, ?_⟩, ?_⟩
  · exact (mul_le_of_le_one_left (h.1 c).1.le (by linarith)).trans ((h.1 c).2.trans hcap.2)
  · simp only [← Finset.mul_sum, h.2, mul_one, le_refl]

end CavityTree

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth.CavityTree

open scoped BigOperators
open Finset PottsCI

set_option linter.unusedSectionVars false

noncomputable section

universe u

variable {C : Type u} [Fintype C] [DecidableEq C]

def Configuration : CavityTree C → Type u
  | .node d _ child => C × ((i : Fin d) → Configuration (child i))

instance configurationFintype (t : CavityTree C) : Fintype t.Configuration := by
  induction t with
  | node d b child ih =>
    letI : ∀ i, Fintype (child i).Configuration := ih
    exact inferInstanceAs (Fintype (C × ((i : Fin d) → (child i).Configuration)))

instance configurationNonempty [Nonempty C] (t : CavityTree C) : Nonempty t.Configuration := by
  induction t with
  | node d b child ih =>
    let : ∀ i, Nonempty (child i).Configuration := ih
    exact inferInstanceAs (Nonempty (C × ((i : Fin d) → (child i).Configuration)))

def rootColour : (t : CavityTree C) → t.Configuration → C
  | .node _ _ _, σ => σ.1

def configurationWeight (x : ℝ) : (t : CavityTree C) → t.Configuration → ℝ
  | .node _ b child, σ => x ^ b σ.1 * ∏ i,
      ((if σ.1 = (child i).rootColour (σ.2 i) then x else 1) *
        configurationWeight x (child i) (σ.2 i))

def partition (x : ℝ) (t : CavityTree C) : ℝ := ∑ σ, t.configurationWeight x σ

def rootWeight (x : ℝ) (t : CavityTree C) (c : C) : ℝ :=
  ∑ σ, if t.rootColour σ = c then t.configurationWeight x σ else 0

theorem sum_rootWeight (x : ℝ) (t : CavityTree C) :
    ∑ c, t.rootWeight x c = t.partition x := by
  unfold rootWeight partition
  rw [Finset.sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte]

theorem configurationWeight_pos {x : ℝ} (hx : 0 < x) (t : CavityTree C) :
    ∀ σ, 0 < t.configurationWeight x σ := by
  induction t with
  | node d b child ih =>
    intro σ
    apply mul_pos (pow_pos hx _)
    apply Finset.prod_pos
    intro i _
    exact mul_pos (by split_ifs <;> positivity) (ih i _)

theorem partition_pos [Nonempty C] {x : ℝ} (hx : 0 < x) (t : CavityTree C) :
    0 < t.partition x :=
  Finset.sum_pos (fun σ _ => t.configurationWeight_pos hx σ) Finset.univ_nonempty

theorem rootWeight_nonneg {x : ℝ} (hx : 0 < x) (t : CavityTree C) (c : C) :
    0 ≤ t.rootWeight x c := by
  apply Finset.sum_nonneg
  intro σ _
  split_ifs
  · exact (t.configurationWeight_pos hx σ).le
  · exact le_rfl

theorem edge_partition (x : ℝ) (t : CavityTree C) (c : C) :
    (∑ σ, (if c = t.rootColour σ then x else 1) * t.configurationWeight x σ) =
      t.partition x - (1 - x) * t.rootWeight x c := by
  unfold partition rootWeight
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : c = t.rootColour σ
  · simp only [h, if_true]
    ring
  · simp only [h, Ne.symm h, if_false, one_mul, mul_zero, sub_zero]

theorem rootWeight_node (x : ℝ) (d : ℕ) (b : C → ℕ)
    (child : Fin d → CavityTree C) (c : C) :
    (CavityTree.node d b child).rootWeight x c = x ^ b c *
      ∏ i, ((child i).partition x - (1 - x) * (child i).rootWeight x c) := by
  change (∑ σ : C × ((i : Fin d) → (child i).Configuration),
    if σ.1 = c then x ^ b σ.1 *
      ∏ i, ((if σ.1 = (child i).rootColour (σ.2 i) then x else 1) *
        (child i).configurationWeight x (σ.2 i)) else 0) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← Finset.mul_sum, ← Fintype.prod_sum
    (fun i (σ : (child i).Configuration) =>
      (if c = (child i).rootColour σ then x else 1) * (child i).configurationWeight x σ)]
  simp_rw [edge_partition]

theorem probability_eq_gibbs [Nonempty C] {x : ℝ} (hx : 0 < x)
    (t : CavityTree C) (c : C) :
    t.probability x c = t.rootWeight x c / t.partition x := by
  induction t generalizing c with
  | node d b child ih =>
    let m : Fin d → C → ℝ := fun i c => (1 - x) * (child i).probability x c
    let Z : ℝ := ∏ i, (child i).partition x
    have hZ : 0 < Z := Finset.prod_pos fun i _ => (child i).partition_pos hx
    have hweight (c : C) : (CavityTree.node d b child).rootWeight x c =
        Z * messageWeight (paletteWeight x b) m c := by
      rw [rootWeight_node]
      have hpoint (i : Fin d) :
          (child i).partition x - (1 - x) * (child i).rootWeight x c =
            (child i).partition x * (1 - m i c) := by
        dsimp [m]
        rw [ih i c]
        field_simp [(child i).partition_pos hx |>.ne']
      simp_rw [hpoint]
      rw [Finset.prod_mul_distrib]
      unfold messageWeight paletteWeight
      ring
    have hpart : (CavityTree.node d b child).partition x =
        Z * messagePartition (paletteWeight x b) m := by
      rw [← sum_rootWeight]
      simp_rw [hweight]
      rw [← Finset.mul_sum]
      rfl
    rw [hweight, hpart]
    change messageMarginal (paletteWeight x b) m c = _
    unfold messageMarginal
    exact (mul_div_mul_left _ _ hZ.ne').symm

def gibbs [Nonempty C] (x : ℝ) (hx : 0 < x) (t : CavityTree C) : FinDist t.Configuration where
  w σ := t.configurationWeight x σ / t.partition x
  nonneg σ := div_nonneg (t.configurationWeight_pos hx σ).le (t.partition_pos hx).le
  sum_one := by rw [← Finset.sum_div]; exact div_self (t.partition_pos hx).ne'

theorem probability_eq_gibbs_marginal [Nonempty C] {x : ℝ} (hx : 0 < x)
    (t : CavityTree C) (c : C) :
    t.probability x c = ∑ σ, if t.rootColour σ = c then (t.gibbs x hx).w σ else 0 := by
  rw [t.probability_eq_gibbs hx c]
  unfold rootWeight gibbs
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro σ _
  split_ifs <;> simp only [zero_div]

end

end ZeroFreeness.Appendix.Girth.CavityTree

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth.CavityTree

open scoped BigOperators
open Finset Set PottsCI

set_option linter.unusedSectionVars false

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C]

def entropy (x : ℝ) (t : CavityTree C) : ℝ :=
  entropyCorrection (messageOddsBound t.degree (t.palette x))

def weightSquare (x : ℝ) (t : CavityTree C) : ℝ := 1 / (1 - t.entropy x)

theorem entropy_lt_one {t : CavityTree C} {Δ : ℕ} {x : ℝ}
    (hx : 0 ≤ x) (hq : Δ + 3 ≤ Fintype.card C) (hbudget : t.DegreeBudget Δ) :
    t.entropy x < 1 := entropyCorrection_lt_one
      (messageOddsBound_pos (t.palette_slack hx hq hbudget))
      (messageOddsBound_le_third (t.palette_slack hx hq hbudget))

theorem weightSquare_nonneg {t : CavityTree C} {Δ : ℕ} {x : ℝ}
    (hx : 0 ≤ x) (hq : Δ + 3 ≤ Fintype.card C) (hbudget : t.DegreeBudget Δ) :
    0 ≤ t.weightSquare x := div_nonneg zero_le_one (by linarith [entropy_lt_one hx hq hbudget])

theorem weightSquare_upper {t : CavityTree C} {Δ : ℕ} {x : ℝ}
    (hx : 0 ≤ x) (hq : Δ + 3 ≤ Fintype.card C) (hbudget : t.DegreeBudget Δ) :
    t.weightSquare x ≤ Real.exp (1 / 6) := by
  have hslack := t.palette_slack hx hq hbudget
  exact (entropy_weight_inverse_bound (messageOddsBound_pos hslack)
    (messageOddsBound_le_third hslack)).trans
      (Real.exp_le_exp.mpr (by linarith [messageOddsBound_le_third hslack]))

def localData (x : ℝ) (d : ℕ) (b : C → ℕ) (child : Fin d → CavityTree C)
    {Δ : ℕ} (hx : 0 < x) (hx1 : x ≤ 1) (hq : Δ + 3 ≤ Fintype.card C)
    (hbudget : (CavityTree.node d b child).DegreeBudget Δ) : LocalRecursion C (Fin d) where
  unary := paletteWeight x b
  unary_pos := fun c => pow_pos hx (b c)
  unary_le_one := paletteWeight_le_one hx.le hx1 b
  input := fun i c => (1 - x) * (child i).probability x c
  childDegree := fun i => (child i).degree
  childPalette := fun i => (child i).palette x
  child_slack := fun i => (child i).palette_slack hx.le hq (hbudget.2 i)
  input_nonneg := fun i c => mul_nonneg (by linarith)
    (((child i).probability_facts hx hx1 hq (hbudget.2 i)).1 c).1.le
  input_cap := fun i c =>
    (mul_le_of_le_one_left
      (((child i).probability_facts hx hx1 hq (hbudget.2 i)).1 c).1.le (by linarith)).trans
      (((child i).probability_facts hx hx1 hq (hbudget.2 i)).1 c).2
  input_mass := fun i => by
    rw [← Finset.mul_sum, ((child i).probability_facts hx hx1 hq (hbudget.2 i)).2, mul_one]
    linarith
  palette := (CavityTree.node d b child).palette x
  palette_lower := palette_mass_lower hx.le b
  parent_slack := by simpa only [Fintype.card_fin, degree] using
    (CavityTree.node d b child).palette_slack hx.le hq hbudget

inductive Agreement : ℕ → CavityTree C → CavityTree C → Prop where
  | zero (t u : CavityTree C) (hd : t.degree = u.degree)
      (hb : (∑ c, t.boundary c) = ∑ c, u.boundary c) : Agreement 0 t u
  | succ (k d : ℕ) (b : C → ℕ) (t u : Fin d → CavityTree C)
      (h : ∀ i, Agreement k (t i) (u i)) :
      Agreement (k + 1) (.node d b t) (.node d b u)

theorem Agreement.degree_eq {k : ℕ} {t u : CavityTree C} (h : Agreement k t u) :
    t.degree = u.degree := by
  cases h with
  | zero _ _ hd _ => exact hd
  | succ => rfl

theorem Agreement.palette_eq {k : ℕ} {t u : CavityTree C} (h : Agreement k t u) (x : ℝ) :
    t.palette x = u.palette x := by
  cases h with
  | zero t u hd hb =>
    unfold palette
    congr 2
    exact_mod_cast hb
  | succ => rfl

def cutEnergy (q : ℝ) : ℝ := Real.exp (1 / 6) * q * (Real.log 3) ^ 2

theorem cutEnergy_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ cutEnergy q := by unfold cutEnergy; positivity

theorem potential_cut_energy (t u : CavityTree C) {Δ : ℕ} {x : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hq : Δ + 3 ≤ Fintype.card C)
    (ht : t.DegreeBudget Δ) (hu : u.DegreeBudget Δ) :
    t.weightSquare x *
      (∑ c, (messagePotential ((1 - x) * u.probability x c) -
        messagePotential ((1 - x) * t.probability x c)) ^ 2) ≤
      cutEnergy (Fintype.card C) := by
  have ht' := t.scaled_probability_domain hx hx1 hq ht
  have hu' := u.scaled_probability_domain hx hx1 hq hu
  have hpoint (c : C) :
      (messagePotential ((1 - x) * u.probability x c) -
        messagePotential ((1 - x) * t.probability x c)) ^ 2 ≤ (Real.log 3) ^ 2 := by
    have h1 := messagePotential_mem (ht'.1 c)
    have h2 := messagePotential_mem (hu'.1 c)
    nlinarith [h1.1, h1.2, h2.1, h2.2,
      mul_nonneg h1.1 h2.1, mul_nonneg (sub_nonneg.mpr h1.2) (sub_nonneg.mpr h2.2)]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset C)) (fun c _ => hpoint c)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  calc
    _ ≤ t.weightSquare x * ((Fintype.card C : ℝ) * (Real.log 3) ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (weightSquare_nonneg hx.le hq ht)
    _ ≤ Real.exp (1 / 6) * ((Fintype.card C : ℝ) * (Real.log 3) ^ 2) :=
      mul_le_mul_of_nonneg_right (weightSquare_upper hx.le hq ht) (by positivity)
    _ = _ := by unfold cutEnergy; ring

theorem potential_decay {k : ℕ} {t u : CavityTree C} (hag : Agreement k t u)
    {Δ : ℕ} {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (hq : Δ + 3 ≤ Fintype.card C)
    (ht : t.DegreeBudget Δ) (hu : u.DegreeBudget Δ) :
    t.weightSquare x *
      (∑ c, (messagePotential ((1 - x) * u.probability x c) -
        messagePotential ((1 - x) * t.probability x c)) ^ 2) ≤
      Real.exp (-8 / (81 * (Fintype.card C : ℝ))) ^ k * cutEnergy (Fintype.card C) := by
  induction hag with
  | zero t u hd hb => simpa only [pow_zero,
      one_mul] using potential_cut_energy t u hx hx1.le hq ht hu
  | succ k d b t u hag ih =>
    let I := localData x d b t hx hx1.le hq ht
    let n : Fin d → C → ℝ := fun i c => (1 - x) * (u i).probability x c
    let T := Real.exp (-8 / (81 * (Fintype.card C : ℝ))) ^ k * cutEnergy (Fintype.card C)
    have hn0 (i : Fin d) (c : C) : 0 ≤ n i c := mul_nonneg (by linarith)
      (((u i).probability_facts hx hx1.le hq (hu.2 i)).1 c).1.le
    have hncap (i : Fin d) (c : C) : n i c ≤ messageCap (I.childDegree i) (I.childPalette i) := by
      change n i c ≤ messageCap (t i).degree ((t i).palette x)
      rw [(hag i).degree_eq, (hag i).palette_eq]
      exact (mul_le_of_le_one_left
        (((u i).probability_facts hx hx1.le hq (hu.2 i)).1 c).1.le (by linarith)).trans
          (((u i).probability_facts hx hx1.le hq (hu.2 i)).1 c).2
    have hnmass (i : Fin d) : ∑ c, n i c ≤ 1 := by
      simp only [n, ← Finset.mul_sum, ((u i).probability_facts hx hx1.le hq (hu.2 i)).2, mul_one]
      linarith
    have hT : 0 ≤ T := mul_nonneg (pow_nonneg (Real.exp_pos _).le _)
      (cutEnergy_nonneg (Nat.cast_nonneg _))
    have hh (i : Fin d) :
        (∑ c, (messagePotential (n i c) - messagePotential (I.input i c)) ^ 2) ≤
          T * (1 - I.childEntropy i) := by
      have hi := ih i (ht.2 i) (hu.2 i)
      change (1 / (1 - (t i).entropy x)) * _ ≤ T at hi
      have he : 0 < 1 - (t i).entropy x := sub_pos.mpr (entropy_lt_one hx.le hq (ht.2 i))
      have hi' := (div_le_iff₀ he).mp (show
        (∑ c, (messagePotential ((1 - x) * (u i).probability x c) -
          messagePotential ((1 - x) * (t i).probability x c)) ^ 2) /
          (1 - (t i).entropy x) ≤ T by simpa only [one_div_mul_eq_div] using hi)
      exact hi'
    have h := I.weighted_finite_difference n hn0 hncap hnmass
      (show 0 < 1 - x by linarith) (show 1 - x ≤ 1 by linarith)
      ((CavityTree.node d b t).palette_le_card hx1.le) hT hh
    have heq : Real.exp (-8 / (81 * (Fintype.card C : ℝ))) * T =
        Real.exp (-8 / (81 * (Fintype.card C : ℝ))) ^ (k + 1) * cutEnergy (Fintype.card C) := by
      unfold T
      rw [pow_succ]
      ring
    rw [heq] at h
    simpa only [I, localData, LocalRecursion.parentEntropy, LocalRecursion.parentOdds,
      Fintype.card_fin, weightSquare, entropy, degree, probability, n,
      LocalRecursion.law, messageLaw_apply] using h

end

end ZeroFreeness.Appendix.Girth.CavityTree

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open Finset Set PottsCI

set_option linter.unusedSectionVars false

noncomputable section

private theorem log_lipschitz_ordered {a u v : ℝ} (ha : 0 < a)
    (hu : a ≤ u) (huv : u < v) :
    Real.log v - Real.log u ≤ (v - u) / a := by
  have hu0 : 0 < u := ha.trans_le hu
  obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_eq_slope Real.log (fun t => t⁻¹) huv
    (fun t ht => (Real.continuousAt_log (by linarith [ht.1])).continuousWithinAt)
    (fun t ht => Real.hasDerivAt_log (by linarith [ht.1]))
  have hc0 : 0 < c := hu0.trans hc.1
  have hinv : c⁻¹ ≤ a⁻¹ := inv_anti₀ ha (hu.trans hc.1.le)
  have he := (eq_div_iff (sub_pos.mpr huv).ne').mp hd
  calc
    _ = c⁻¹ * (v - u) := he.symm
    _ ≤ a⁻¹ * (v - u) := mul_le_mul_of_nonneg_right hinv (sub_nonneg.mpr huv.le)
    _ = _ := by ring

theorem log_lipschitz_lower {a u v : ℝ} (ha : 0 < a) (hu : a ≤ u) (hv : a ≤ v) :
    |Real.log u - Real.log v| ≤ |u - v| / a := by
  rcases lt_trichotomy u v with huv | huv | huv
  · have hlog := Real.log_le_log (ha.trans_le hu) huv.le
    rw [abs_of_nonpos (sub_nonpos.mpr hlog), abs_of_nonpos (sub_nonpos.mpr huv.le)]
    simpa only [neg_sub] using log_lipschitz_ordered ha hu huv
  · simp only [huv, sub_self, abs_zero, zero_div, le_refl]
  · have hlog := Real.log_le_log (ha.trans_le hv) huv.le
    rw [abs_of_nonneg (sub_nonneg.mpr hlog), abs_of_nonneg (sub_nonneg.mpr huv.le)]
    exact log_lipschitz_ordered ha hv huv

theorem product_lipschitz {E : Type*} (s : Finset E) (f g : E → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ 1) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, sub_self, abs_zero, sum_empty, Std.le_refl]
  | @insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self _ _)
    have hgi := hg i (Finset.mem_insert_self _ _)
    have hfs := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hgs := fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have hpg0 : 0 ≤ ∏ j ∈ s, g j := Finset.prod_nonneg fun j hj => (hgs j hj).1
    have hpg1 : (∏ j ∈ s, g j) ≤ 1 := Finset.prod_le_one
      (fun j hj => (hgs j hj).1) (fun j hj => (hgs j hj).2)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    calc
      _ = |f i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j) +
          (f i - g i) * ∏ j ∈ s, g j| := by congr 1; ring
      _ ≤ |f i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j)| +
          |(f i - g i) * ∏ j ∈ s, g j| := abs_add_le _ _
      _ = f i * |(∏ j ∈ s, f j) - ∏ j ∈ s, g j| +
          |f i - g i| * ∏ j ∈ s, g j := by rw [abs_mul, abs_mul, abs_of_nonneg hfi.1, abs_of_nonneg hpg0]
      _ ≤ (∑ j ∈ s, |f j - g j|) + |f i - g i| := add_le_add
        ((mul_le_of_le_one_left (abs_nonneg _) hfi.2).trans (ih hfs hgs))
        (mul_le_of_le_one_right (abs_nonneg _) hpg1)
      _ = _ := add_comm _ _

variable {C D : Type*} [Fintype C] [Fintype D] [DecidableEq C]

theorem messagePartition_lipschitz (a : C → ℝ) (m n : D → C → ℝ)
    (ha : ∀ c, 0 ≤ a c ∧ a c ≤ 1)
    (hm : ∀ i c, 0 ≤ m i c ∧ m i c ≤ 1)
    (hn : ∀ i c, 0 ≤ n i c ∧ n i c ≤ 1) :
    |messagePartition a m - messagePartition a n| ≤ ∑ i, ∑ c, |m i c - n i c| := by
  have hpoint (c : C) : |messageWeight a m c - messageWeight a n c| ≤
      ∑ i, |m i c - n i c| := by
    have hp := product_lipschitz (Finset.univ : Finset D)
      (fun i => 1 - m i c) (fun i => 1 - n i c)
      (fun i _ => ⟨by linarith [(hm i c).2], by linarith [(hm i c).1]⟩)
      (fun i _ => ⟨by linarith [(hn i c).2], by linarith [(hn i c).1]⟩)
    have he (i : D) : |(1 - m i c) - (1 - n i c)| = |m i c - n i c| := by
      rw [show (1 - m i c) - (1 - n i c) = -(m i c - n i c) by ring, abs_neg]
    simp_rw [he] at hp
    unfold messageWeight
    rw [← mul_sub, abs_mul, abs_of_nonneg (ha c).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ha c).2).trans hp
  unfold messagePartition
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ c, |messageWeight a m c - messageWeight a n c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c, ∑ i, |m i c - n i c| := Finset.sum_le_sum fun c _ => hpoint c
    _ = _ := Finset.sum_comm

theorem log_messageMarginal (a : C → ℝ) (m : D → C → ℝ)
    (ha : ∀ c, 0 < a c) (hm : ∀ i c, m i c < 1)
    (hZ : 0 < messagePartition a m) (c : C) :
    Real.log (messageMarginal a m c) = Real.log (a c) +
      (∑ i, Real.log (1 - m i c)) - Real.log (messagePartition a m) := by
  have hp : 0 < ∏ i, (1 - m i c) := Finset.prod_pos fun i _ => sub_pos.mpr (hm i c)
  rw [messageMarginal, messageWeight, Real.log_div (mul_pos (ha c) hp).ne' hZ.ne',
    Real.log_mul (ha c).ne' hp.ne',
    Real.log_prod (fun i _ => (sub_pos.mpr (hm i c)).ne')]

theorem relative_root_bound (a : C → ℝ) (m n : D → C → ℝ)
    (ha : ∀ c, 0 < a c ∧ a c ≤ 1)
    (hm : ∀ i c, 0 ≤ m i c ∧ m i c ≤ 1 / 4)
    (hn : ∀ i c, 0 ≤ n i c ∧ n i c ≤ 1 / 4)
    (hZm : 3 ≤ messagePartition a m) (hZn : 3 ≤ messagePartition a n) (c : C) :
    |Real.log (messageMarginal a m c / messageMarginal a n c)| ≤
      (5 / 3 : ℝ) * ∑ i, ∑ b, |m i b - n i b| := by
  let H : ℝ := ∑ i, ∑ b, |m i b - n i b|
  have hm1 := fun i b => show m i b < 1 by linarith [(hm i b).2]
  have hn1 := fun i b => show n i b < 1 by linarith [(hn i b).2]
  have hmpos := messageMarginal_pos (fun b => (ha b).1) hm1 (by linarith : 0 < messagePartition a m) c
  have hnpos := messageMarginal_pos (fun b => (ha b).1) hn1 (by linarith : 0 < messagePartition a n) c
  have hlog (i : D) : |Real.log (1 - m i c) - Real.log (1 - n i c)| ≤
      (4 / 3 : ℝ) * |m i c - n i c| := by
    have h := log_lipschitz_lower (by norm_num : (0 : ℝ) < 3 / 4)
      (show 3 / 4 ≤ 1 - m i c by linarith [(hm i c).2])
      (show 3 / 4 ≤ 1 - n i c by linarith [(hn i c).2])
    have he : |(1 - m i c) - (1 - n i c)| = |m i c - n i c| := by
      rw [show (1 - m i c) - (1 - n i c) = -(m i c - n i c) by ring, abs_neg]
    rw [he] at h
    convert h using 1
    ring
  have hsum : (∑ i, |m i c - n i c|) ≤ H := Finset.sum_le_sum fun i _ =>
    Finset.single_le_sum (fun b _ => abs_nonneg (m i b - n i b)) (Finset.mem_univ c)
  have hlogsum : |(∑ i, Real.log (1 - m i c)) - ∑ i, Real.log (1 - n i c)| ≤
      (4 / 3 : ℝ) * H := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, |Real.log (1 - m i c) - Real.log (1 - n i c)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (4 / 3 : ℝ) * |m i c - n i c| := Finset.sum_le_sum fun i _ => hlog i
      _ ≤ (4 / 3 : ℝ) * H := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum (by norm_num)
  have hZlog : |Real.log (messagePartition a n) - Real.log (messagePartition a m)| ≤ H / 3 := by
    have h := log_lipschitz_lower (by norm_num : (0 : ℝ) < 3) hZn hZm
    have hp := messagePartition_lipschitz a m n (fun b => ⟨(ha b).1.le, (ha b).2⟩)
      (fun i b => ⟨(hm i b).1, (hm1 i b).le⟩) (fun i b => ⟨(hn i b).1, (hn1 i b).le⟩)
    rw [abs_sub_comm (messagePartition a n)] at h
    exact h.trans (div_le_div_of_nonneg_right hp (by norm_num))
  rw [Real.log_div hmpos.ne' hnpos.ne',
    log_messageMarginal a m (fun b => (ha b).1) hm1 (by linarith),
    log_messageMarginal a n (fun b => (ha b).1) hn1 (by linarith)]
  have he : (Real.log (a c) + (∑ i, Real.log (1 - m i c)) - Real.log (messagePartition a m)) -
      (Real.log (a c) + (∑ i, Real.log (1 - n i c)) - Real.log (messagePartition a n)) =
      ((∑ i, Real.log (1 - m i c)) - ∑ i, Real.log (1 - n i c)) +
        (Real.log (messagePartition a n) - Real.log (messagePartition a m)) := by ring
  rw [he]
  exact (abs_add_le _ _).trans (by linarith [hlogsum, hZlog])

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open Finset Set PottsCI

set_option linter.unusedSectionVars false

noncomputable section

theorem inversePotential_quarter {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (Real.log 3)) :
    inversePotential u ≤ 1 / 4 := by
  have hlo : 1 ≤ Real.exp u := Real.one_le_exp_iff.mpr hu.1
  have hhi : Real.exp u ≤ 3 := by
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 3)] using Real.exp_le_exp.mpr hu.2
  have hd : 0 < Real.exp u + 1 := by positivity
  have hr0 : 0 ≤ (Real.exp u - 1) / (Real.exp u + 1) := div_nonneg (by linarith) hd.le
  have hr1 : (Real.exp u - 1) / (Real.exp u + 1) ≤ 1 / 2 :=
    (div_le_iff₀ hd).mpr (by linarith)
  unfold inversePotential
  nlinarith

theorem inversePotentialDeriv_bounds {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (Real.log 3)) :
    0 ≤ inversePotentialDeriv u ∧ inversePotentialDeriv u ≤ 3 / 8 := by
  have hm0 := inversePotential_nonneg u
  have hm1 := inversePotential_quarter hu
  have hs0 := Real.sqrt_nonneg (inversePotential u)
  have hs1 : Real.sqrt (inversePotential u) ≤ 1 / 2 := by
    nlinarith [Real.sq_sqrt hm0]
  rw [inversePotential_deriv_formula hu.1]
  refine ⟨mul_nonneg (by linarith) hs0, ?_⟩
  have haux : 0 ≤ 3 / 4 - (1 / 2 : ℝ) * Real.sqrt (inversePotential u) - inversePotential u := by
    linarith
  have hp := mul_nonneg (sub_nonneg.mpr hs1) haux
  linarith [Real.sq_sqrt hm0]

theorem raw_distance_from_potential {m n : ℝ}
    (hm : m ∈ Icc (0 : ℝ) (1 / 4)) (hn : n ∈ Icc (0 : ℝ) (1 / 4)) :
    |n - m| ≤ (3 / 8 : ℝ) * |messagePotential n - messagePotential m| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u (_ : u ∈ Icc (0 : ℝ) (Real.log 3)) => (hasDerivAt_inversePotential u).hasDerivWithinAt)
    (fun u hu => by
      rw [Real.norm_eq_abs, abs_of_nonneg (inversePotentialDeriv_bounds hu).1]
      exact (inversePotentialDeriv_bounds hu).2)
    (convex_Icc (0 : ℝ) (Real.log 3)) (messagePotential_mem hm) (messagePotential_mem hn)
  simpa only [Real.norm_eq_abs,
    inversePotential_messagePotential hm.1 (by linarith [hm.2]),
    inversePotential_messagePotential hn.1 (by linarith [hn.2])] using h

variable {C : Type*} [Fintype C] [DecidableEq C]

theorem raw_l1_from_potential (m n : C → ℝ)
    (hm : ∀ c, m c ∈ Icc (0 : ℝ) (1 / 4))
    (hn : ∀ c, n c ∈ Icc (0 : ℝ) (1 / 4)) :
    (∑ c, |n c - m c|) ≤ (3 / 8 : ℝ) * Real.sqrt (Fintype.card C : ℝ) *
      Real.sqrt (∑ c, (messagePotential (n c) - messagePotential (m c)) ^ 2) := by
  let f : C → ℝ := fun c => messagePotential (n c) - messagePotential (m c)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset C) (fun _ => (1 : ℝ)) (fun c => |f c|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      sq_abs] at hcs
  have hE : 0 ≤ ∑ c, f c ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
  have hsum0 : 0 ≤ ∑ c, |f c| := Finset.sum_nonneg fun c _ => abs_nonneg _
  have hroot : (∑ c, |f c|) ≤ Real.sqrt (Fintype.card C : ℝ) * Real.sqrt (∑ c, f c ^ 2) := by
    have hq := Real.sq_sqrt (Nat.cast_nonneg (Fintype.card C) : (0 : ℝ) ≤ Fintype.card C)
    have he := Real.sq_sqrt hE
    have hh : (Real.sqrt (Fintype.card C : ℝ) * Real.sqrt (∑ c, f c ^ 2)) ^ 2 =
        (Fintype.card C : ℝ) * ∑ c, f c ^ 2 := by rw [mul_pow, hq, he]
    have hp : 0 ≤ Real.sqrt (Fintype.card C : ℝ) * Real.sqrt (∑ c, f c ^ 2) := by positivity
    nlinarith
  calc
    _ ≤ ∑ c, (3 / 8 : ℝ) * |f c| := Finset.sum_le_sum fun c _ => raw_distance_from_potential (hm c) (hn c)
    _ = (3 / 8 : ℝ) * ∑ c, |f c| := (Finset.mul_sum ..).symm
    _ ≤ (3 / 8 : ℝ) * (Real.sqrt (Fintype.card C : ℝ) * Real.sqrt (∑ c, f c ^ 2)) :=
      mul_le_mul_of_nonneg_left hroot (by norm_num)
    _ = _ := by ring

def decayRate (q : ℝ) : ℝ := Real.exp (-4 / (81 * q))

theorem decayRate_pos (q : ℝ) : 0 < decayRate q := Real.exp_pos _

theorem decayRate_lt_one {q : ℝ} (hq : 0 < q) : decayRate q < 1 := by
  apply Real.exp_lt_one_iff.mpr
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

theorem decayRate_sq (q : ℝ) : decayRate q ^ 2 = Real.exp (-8 / (81 * q)) := by
  rw [decayRate, ← Real.exp_nat_mul]
  congr 1
  ring

namespace CavityTree

theorem weightSquare_lower {t : CavityTree C} {Δ : ℕ} {x : ℝ}
    (hx : 0 ≤ x) (hq : Δ + 3 ≤ Fintype.card C) (hbudget : t.DegreeBudget Δ) :
    1 ≤ t.weightSquare x := by
  have he : 0 < 1 - t.entropy x := sub_pos.mpr (entropy_lt_one hx hq hbudget)
  apply (le_div_iff₀ he).mpr
  have hz : 0 ≤ t.entropy x := entropyCorrection_nonneg
    (messageOddsBound_pos (t.palette_slack hx hq hbudget))
  linarith

theorem message_l1_decay {k : ℕ} {t u : CavityTree C} (hag : Agreement k t u)
    {Δ : ℕ} {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (hq : Δ + 3 ≤ Fintype.card C)
    (ht : t.DegreeBudget Δ) (hu : u.DegreeBudget Δ) :
    (∑ c, |(1 - x) * u.probability x c - (1 - x) * t.probability x c|) ≤
      (3 / 8 : ℝ) * (Fintype.card C : ℝ) * Real.exp (1 / 12) * Real.log 3 *
        decayRate (Fintype.card C) ^ k := by
  let E : ℝ := ∑ c, (messagePotential ((1 - x) * u.probability x c) -
    messagePotential ((1 - x) * t.probability x c)) ^ 2
  let B : ℝ := Real.exp (1 / 12) * Real.sqrt (Fintype.card C : ℝ) * Real.log 3 *
    decayRate (Fintype.card C) ^ k
  have hE : 0 ≤ E := Finset.sum_nonneg fun c _ => sq_nonneg _
  have hB : 0 ≤ B := by
    unfold B
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
      (Real.log_nonneg (by norm_num))) (pow_nonneg (decayRate_pos _).le _)
  have hBsq : B ^ 2 = Real.exp (-8 / (81 * (Fintype.card C : ℝ))) ^ k *
      cutEnergy (Fintype.card C) := by
    have he : Real.exp (1 / 12 : ℝ) ^ 2 = Real.exp (1 / 6) := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hp : (decayRate (Fintype.card C) ^ k) ^ 2 =
        (decayRate (Fintype.card C) ^ 2) ^ k := by simp only [← pow_mul, Nat.mul_comm]
    unfold B cutEnergy
    rw [mul_pow, mul_pow, mul_pow, he, Real.sq_sqrt (Nat.cast_nonneg _), hp, decayRate_sq]
    ring
  have hdecay := potential_decay hag hx hx1 hq ht hu
  have hEmul : E ≤ t.weightSquare x * E := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (weightSquare_lower hx.le hq ht) hE
  have hEb : E ≤ B ^ 2 := by rw [hBsq]; exact hEmul.trans hdecay
  have hroot : Real.sqrt E ≤ B := by nlinarith [Real.sq_sqrt hE, Real.sqrt_nonneg E]
  have hraw := raw_l1_from_potential
    (fun c => (1 - x) * t.probability x c) (fun c => (1 - x) * u.probability x c)
    (t.scaled_probability_domain hx hx1.le hq ht).1 (u.scaled_probability_domain hx hx1.le hq hu).1
  calc
    _ ≤ (3 / 8 : ℝ) * Real.sqrt (Fintype.card C : ℝ) * Real.sqrt E := hraw
    _ ≤ (3 / 8 : ℝ) * Real.sqrt (Fintype.card C : ℝ) * B := mul_le_mul_of_nonneg_left hroot (by positivity)
    _ = _ := by
      unfold B
      have hs := Real.sq_sqrt (Nat.cast_nonneg (Fintype.card C) : (0 : ℝ) ≤ Fintype.card C)
      calc
        _ = (3 / 8 : ℝ) * Real.sqrt (Fintype.card C : ℝ) ^ 2 * Real.exp (1 / 12) *
            Real.log 3 * decayRate (Fintype.card C) ^ k := by ring
        _ = _ := by rw [hs]

theorem root_partition_three (d : ℕ) (b : C → ℕ) (t : Fin d → CavityTree C)
    {Δ : ℕ} {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hq : Δ + 3 ≤ Fintype.card C)
    (hroot : d + (∑ c, b c) ≤ Δ) (ht : ∀ i, (t i).DegreeBudget Δ) :
    3 ≤ messagePartition (paletteWeight x b) (fun i c => (1 - x) * (t i).probability x c) := by
  have hdom := fun i => (t i).scaled_probability_domain hx hx1 hq (ht i)
  have hpart := messagePartition_lower
    (fun c => ⟨paletteWeight_nonneg hx.le b c, paletteWeight_le_one hx.le hx1 b c⟩)
    (fun i c => ⟨((hdom i).1 c).1, by linarith [((hdom i).1 c).2]⟩)
    (fun i => (hdom i).2.trans (by linarith : 1 - x ≤ 1))
  have hpal := palette_mass_lower hx.le b
  have hslack := root_three_slack (s := 1 - x) hq hroot (by linarith)
  simp only [Fintype.card_fin, mul_one, Nat.cast_sum] at *
  linarith

theorem relative_spatial_decay (k d : ℕ) (b : C → ℕ) (t u : Fin d → CavityTree C)
    (hag : ∀ i, Agreement k (t i) (u i))
    {Δ : ℕ} {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (hq : Δ + 3 ≤ Fintype.card C)
    (hroot : d + (∑ c, b c) ≤ Δ)
    (ht : ∀ i, (t i).DegreeBudget Δ) (hu : ∀ i, (u i).DegreeBudget Δ) (c : C) :
    |Real.log ((CavityTree.node d b t).probability x c /
      (CavityTree.node d b u).probability x c)| ≤
      (5 / 8 : ℝ) * (Δ : ℝ) * (Fintype.card C : ℝ) * Real.exp (1 / 12) * Real.log 3 *
        decayRate (Fintype.card C) ^ k := by
  have h := relative_root_bound (paletteWeight x b)
    (fun i c => (1 - x) * (t i).probability x c)
    (fun i c => (1 - x) * (u i).probability x c)
    (fun c => ⟨pow_pos hx _, paletteWeight_le_one hx.le hx1.le b c⟩)
    (fun i => ((t i).scaled_probability_domain hx hx1.le hq (ht i)).1)
    (fun i => ((u i).scaled_probability_domain hx hx1.le hq (hu i)).1)
    (root_partition_three d b t hx hx1.le hq hroot ht)
    (root_partition_three d b u hx hx1.le hq hroot hu) c
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) fun i _ =>
    message_l1_decay (hag i) hx hx1 hq (ht i) (hu i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hd : (d : ℝ) ≤ Δ := by exact_mod_cast (show d ≤ Δ by omega)
  have hp : 0 ≤ (3 / 8 : ℝ) * (Fintype.card C : ℝ) * Real.exp (1 / 12) * Real.log 3 *
      decayRate (Fintype.card C) ^ k := by
    exact mul_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))
      (pow_nonneg (decayRate_pos _).le _)
  have hd' := mul_le_mul_of_nonneg_right hd hp
  have hs' : (∑ i, ∑ c, |(1 - x) * (t i).probability x c - (1 - x) * (u i).probability x c|) ≤
      (Δ : ℝ) * ((3 / 8 : ℝ) * (Fintype.card C : ℝ) * Real.exp (1 / 12) * Real.log 3 *
        decayRate (Fintype.card C) ^ k) := by
    simpa only [abs_sub_comm] using hs.trans hd'
  exact h.trans (by linarith)

end CavityTree

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth.CavityTree

open scoped BigOperators
open Finset Set PottsCI

set_option linter.unusedSectionVars false

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]

def probabilityLaw (x : ℝ) (hx : 0 < x) (t : CavityTree C) : FinDist C where
  w := t.probability x
  nonneg c := by rw [t.probability_eq_gibbs hx c]; exact div_nonneg (t.rootWeight_nonneg hx c) (t.partition_pos hx).le
  sum_one := by
    simp_rw [t.probability_eq_gibbs hx]
    rw [← Finset.sum_div, t.sum_rootWeight, div_self (t.partition_pos hx).ne']

theorem rootWeight_pos {x : ℝ} (hx : 0 < x) (t : CavityTree C) (c : C) :
    0 < t.rootWeight x c := by
  cases t with
  | node d b child =>
    let σ : (CavityTree.node d b child).Configuration :=
      (c, fun i => Classical.choice ((child i).configurationNonempty))
    have hle : (CavityTree.node d b child).configurationWeight x σ ≤
        (CavityTree.node d b child).rootWeight x c := by
      have h := Finset.single_le_sum
        (f := fun τ : (CavityTree.node d b child).Configuration =>
          if (CavityTree.node d b child).rootColour τ = c then
            (CavityTree.node d b child).configurationWeight x τ else 0)
        (fun τ _ => by split_ifs; exact ((CavityTree.node d b child).configurationWeight_pos hx τ).le; exact le_rfl)
        (Finset.mem_univ σ)
      simpa only [σ, rootColour, if_true, rootWeight] using h
    exact ((CavityTree.node d b child).configurationWeight_pos hx σ).trans_le hle

def rootConditionalLaw (x : ℝ) (hx : 0 < x) (t : CavityTree C) (a : C) : FinDist t.Configuration where
  w σ := (if t.rootColour σ = a then t.configurationWeight x σ else 0) / t.rootWeight x a
  nonneg σ := div_nonneg (by split_ifs; exact (t.configurationWeight_pos hx σ).le; exact le_rfl)
    (t.rootWeight_pos hx a).le
  sum_one := by rw [← Finset.sum_div]; exact div_self (t.rootWeight_pos hx a).ne'

def Level (t : CavityTree C) (k : ℕ) : Type :=
  Nat.rec (motive := fun _ => CavityTree C → Type) (fun _ => Unit)
    (fun _ previous t => match t with
      | .node d _ child => (i : Fin d) × previous (child i)) k t

instance levelFintype (t : CavityTree C) (k : ℕ) : Fintype (t.Level k) := by
  induction k generalizing t with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ k ih =>
    cases t with
    | node d b child =>
      letI : ∀ i, Fintype ((child i).Level k) := fun i => ih (child i)
      exact inferInstanceAs (Fintype ((i : Fin d) × (child i).Level k))

def levelColour : (t : CavityTree C) → (k : ℕ) → t.Level k → t.Configuration → C
  | t, 0, _, σ => t.rootColour σ
  | .node _ _ child, k + 1, v, σ => levelColour (child v.1) k v.2 (σ.2 v.1)

def levelMarginal (t : CavityTree C) (k : ℕ) (μ : FinDist t.Configuration)
    (v : t.Level k) (c : C) : ℝ := ∑ σ, if t.levelColour k v σ = c then μ.w σ else 0

def influenceBlock (x : ℝ) (hx : 0 < x) (t : CavityTree C) (k : ℕ)
    (v : t.Level k) (a c : C) : ℝ :=
  t.levelMarginal k (t.rootConditionalLaw x hx a) v c -
    t.levelMarginal k (t.gibbs x hx) v c

def levelTotalVariation (x : ℝ) (hx : 0 < x) (t : CavityTree C) (k : ℕ) (a b : C) : ℝ :=
  ∑ v : t.Level k, (1 / 2 : ℝ) * ∑ c,
    |t.levelMarginal k (t.rootConditionalLaw x hx a) v c -
      t.levelMarginal k (t.rootConditionalLaw x hx b) v c|

end

end ZeroFreeness.Appendix.Girth.CavityTree

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth.CavityTree

open scoped BigOperators
open Finset Set PottsCI

set_option linter.unusedSectionVars false

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]

def levelResponse {Δ : ℕ} (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1)
    (hq : Δ + 3 ≤ Fintype.card C) : (t : CavityTree C) → t.DegreeBudget Δ →
      (k : ℕ) → (t.Level k → C → ℝ) → C → ℝ
  | t, _, 0, h => terminalInfluenceAction (t.probabilityLaw x hx)
      (fun c => (1 - x) * t.probability x c) (h ())
  | .node d b child, ht, k + 1, h =>
      let I := localData x d b child hx hx1 hq ht
      fun c => scaledRowFactor (1 - x) (I.law.w c) *
        blockAction I.law I.input
          (fun i => levelResponse x hx hx1 hq (child i) (ht.2 i) k (fun v => h ⟨i, v⟩)) c

def terminalEnergyBound (q H : ℝ) : ℝ :=
  Real.exp (1 / 6) * (2 * (1 + Real.sqrt q) / 3) ^ 2 * H

theorem terminalEnergyBound_nonneg {q H : ℝ} (hH : 0 ≤ H) :
    0 ≤ terminalEnergyBound q H := by unfold terminalEnergyBound; positivity

theorem levelResponse_energy {Δ : ℕ} (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1)
    (hq : Δ + 3 ≤ Fintype.card C) (t : CavityTree C) (ht : t.DegreeBudget Δ)
    (k : ℕ) (h : t.Level k → C → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hh : ∀ v, (∑ c, h v c ^ 2) ≤ H) :
    t.weightSquare x * (∑ c, levelResponse x hx hx1 hq t ht k h c ^ 2) ≤
      Real.exp (-8 / (81 * (Fintype.card C : ℝ))) ^ k * terminalEnergyBound (Fintype.card C) H := by
  induction k generalizing t with
  | zero =>
    have hterm := terminalInfluenceAction_energy (t.probabilityLaw x hx)
      (fun c => (1 - x) * t.probability x c) (h ())
      (t.scaled_probability_domain hx hx1 hq ht).1
    have hterm' := hterm.trans (mul_le_mul_of_nonneg_left (hh ()) (sq_nonneg _))
    have hterm'' : (∑ c, levelResponse x hx hx1 hq t ht 0 h c ^ 2) ≤
        (2 * (1 + Real.sqrt (Fintype.card C : ℝ)) / 3) ^ 2 * H := by
      simpa only [levelResponse] using hterm'
    simp only [pow_zero, one_mul]
    calc
      _ ≤ Real.exp (1 / 6) * (∑ c, levelResponse x hx hx1 hq t ht 0 h c ^ 2) :=
        mul_le_mul_of_nonneg_right (weightSquare_upper hx.le hq ht)
          (Finset.sum_nonneg fun c _ => sq_nonneg _)
      _ ≤ Real.exp (1 / 6) * ((2 * (1 + Real.sqrt (Fintype.card C : ℝ)) / 3) ^ 2 * H) :=
        mul_le_mul_of_nonneg_left hterm'' (Real.exp_pos _).le
      _ = _ := by unfold terminalEnergyBound; ring
  | succ k ih =>
    cases t with
    | node d b child =>
      let I := localData x d b child hx hx1 hq ht
      let g : Fin d → C → ℝ := fun i =>
        levelResponse x hx hx1 hq (child i) (ht.2 i) k (fun v => h ⟨i, v⟩)
      let T : ℝ := Real.exp (-8 / (81 * (Fintype.card C : ℝ))) ^ k * terminalEnergyBound (Fintype.card C) H
      have hT : 0 ≤ T := mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (terminalEnergyBound_nonneg hH)
      have hg (i : Fin d) : (∑ c, g i c ^ 2) ≤ T * (1 - I.childEntropy i) := by
        have hchild := ih (child i) (ht.2 i) (fun v => h ⟨i, v⟩) (fun v => hh ⟨i, v⟩)
        have he : 0 < 1 - (child i).entropy x := sub_pos.mpr (entropy_lt_one hx.le hq (ht.2 i))
        apply (div_le_iff₀ he).mp
        simpa only [weightSquare, one_div_mul_eq_div] using hchild
      have hlocal := I.weighted_scaled_matrix_contraction g
        (show 0 ≤ 1 - x by linarith) (show 1 - x ≤ 1 by linarith)
        ((CavityTree.node d b child).palette_le_card hx1) hT hg
      have heq : Real.exp (-8 / (81 * (Fintype.card C : ℝ))) * T =
          Real.exp (-8 / (81 * (Fintype.card C : ℝ))) ^ (k + 1) * terminalEnergyBound (Fintype.card C) H := by
        unfold T
        rw [pow_succ]
        ring
      rw [heq] at hlocal
      simpa only [levelResponse, I, g, localData, LocalRecursion.parentEntropy,
        LocalRecursion.parentOdds, Fintype.card_fin, degree, weightSquare, entropy] using hlocal

def rootLevelResponse {Δ : ℕ} (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1)
    (hq : Δ + 3 ≤ Fintype.card C) (p : FinDist C) (d : ℕ) (child : Fin d → CavityTree C)
    (ht : ∀ i, (child i).DegreeBudget Δ) (k : ℕ)
    (h : ((i : Fin d) × (child i).Level k) → C → ℝ) (c : C) : ℝ :=
  ∑ i, rootInfluenceAction p (fun b => (1 - x) * (child i).probability x b)
    (levelResponse x hx hx1 hq (child i) (ht i) k (fun v => h ⟨i, v⟩)) c

theorem rootLevelResponse_energy {Δ : ℕ} (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1)
    (hq : Δ + 3 ≤ Fintype.card C) (p : FinDist C) (d : ℕ) (child : Fin d → CavityTree C)
    (ht : ∀ i, (child i).DegreeBudget Δ) (k : ℕ)
    (h : ((i : Fin d) × (child i).Level k) → C → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hh : ∀ v, (∑ c, h v c ^ 2) ≤ H) :
    (∑ c, rootLevelResponse x hx hx1 hq p d child ht k h c ^ 2) ≤
      (d : ℝ) ^ 2 * ((1 + Real.sqrt (Fintype.card C : ℝ)) / 2) ^ 2 *
        (Real.exp (-8 / (81 * (Fintype.card C : ℝ))) ^ k * terminalEnergyBound (Fintype.card C) H) := by
  let T : ℝ := Real.exp (-8 / (81 * (Fintype.card C : ℝ))) ^ k * terminalEnergyBound (Fintype.card C) H
  let g : Fin d → C → ℝ := fun i => levelResponse x hx hx1 hq (child i) (ht i) k (fun v => h ⟨i, v⟩)
  let f : Fin d → C → ℝ := fun i => rootInfluenceAction p
    (fun b => (1 - x) * (child i).probability x b) (g i)
  have hg (i : Fin d) : (∑ c, g i c ^ 2) ≤ T := by
    have hchild := levelResponse_energy x hx hx1 hq (child i) (ht i) k
      (fun v => h ⟨i, v⟩) hH (fun v => hh ⟨i, v⟩)
    have hm := mul_le_mul_of_nonneg_right (weightSquare_lower hx.le hq (ht i))
      (Finset.sum_nonneg (s := (Finset.univ : Finset C)) (fun c _ => sq_nonneg (g i c)))
    have hm' : (∑ c, g i c ^ 2) ≤ (child i).weightSquare x * (∑ c, g i c ^ 2) := by
      simpa only [one_mul] using hm
    exact hm'.trans hchild
  have hf (i : Fin d) : (∑ c, f i c ^ 2) ≤
      ((1 + Real.sqrt (Fintype.card C : ℝ)) / 2) ^ 2 * T := by
    exact (rootInfluenceAction_energy p (fun b => (1 - x) * (child i).probability x b) (g i)
      ((child i).scaled_probability_domain hx hx1 hq (ht i)).1).trans
        (mul_le_mul_of_nonneg_left (hg i) (sq_nonneg _))
  have hpoint (c : C) : (∑ i, f i c) ^ 2 ≤ (d : ℝ) * ∑ i, f i c ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) (fun _ => (1 : ℝ)) (fun i => f i c)
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] using hcs
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset C)) (fun c _ => hpoint c)
  have hsumf := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) (fun i _ => hf i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsumf
  rw [← Finset.mul_sum, Finset.sum_comm] at hsum
  calc
    _ ≤ (d : ℝ) * ∑ i, ∑ c, f i c ^ 2 := hsum
    _ ≤ (d : ℝ) * ((d : ℝ) * (((1 + Real.sqrt (Fintype.card C : ℝ)) / 2) ^ 2 * T)) :=
      mul_le_mul_of_nonneg_left hsumf (Nat.cast_nonneg _)
    _ = _ := by ring

end

end ZeroFreeness.Appendix.Girth.CavityTree

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth.CavityTree

open scoped BigOperators
open Finset Set PottsCI

set_option linter.unusedSectionVars false

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]

structure CLMMInfluenceIdentity (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] : Prop where
  factorization : ∀ {Δ : ℕ} (x : ℝ) (hx : 0 < x) (hx1 : x < 1)
    (hq : Δ + 3 ≤ Fintype.card C) (d : ℕ) (b : C → ℕ) (child : Fin d → CavityTree C)
    (_hroot : d + (∑ c, b c) ≤ Δ) (ht : ∀ i, (child i).DegreeBudget Δ) (k : ℕ)
    (h : (CavityTree.node d b child).Level (k + 1) → C → ℝ) (a : C),
    (∑ v, ∑ c, (CavityTree.node d b child).influenceBlock x hx (k + 1) v a c * h v c) =
      rootLevelResponse x hx hx1.le hq ((CavityTree.node d b child).probabilityLaw x hx)
        d child ht k h a

def totalInfluenceConstant (d q : ℝ) : ℝ :=
  d * Real.exp (1 / 12) * Real.sqrt q * (1 + Real.sqrt q) ^ 2 / 3

theorem totalInfluenceConstant_nonneg {d q : ℝ} (hd : 0 ≤ d) :
    0 ≤ totalInfluenceConstant d q := by unfold totalInfluenceConstant; positivity

def signWitness (r : ℝ) : ℝ := if 0 ≤ r then 1 else -1

theorem mul_signWitness (r : ℝ) : r * signWitness r = |r| := by
  unfold signWitness
  split_ifs with hr
  · simp only [mul_one, abs_of_nonneg hr]
  · simp only [mul_neg, mul_one, abs_of_neg (lt_of_not_ge hr)]

theorem signWitness_sq (r : ℝ) : signWitness r ^ 2 = 1 := by unfold signWitness; split_ifs <;> norm_num

theorem source_amplitude_square (d : ℕ) (k : ℕ) :
    (totalInfluenceConstant d (Fintype.card C) * decayRate (Fintype.card C) ^ k) ^ 2 =
      (d : ℝ) ^ 2 * ((1 + Real.sqrt (Fintype.card C : ℝ)) / 2) ^ 2 *
        (Real.exp (-8 / (81 * (Fintype.card C : ℝ))) ^ k *
          terminalEnergyBound (Fintype.card C) (Fintype.card C)) := by
  have he : Real.exp (1 / 12 : ℝ) ^ 2 = Real.exp (1 / 6) := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hr : (decayRate (Fintype.card C) ^ k) ^ 2 =
      (decayRate (Fintype.card C) ^ 2) ^ k := by simp only [← pow_mul, Nat.mul_comm]
  unfold totalInfluenceConstant terminalEnergyBound
  rw [mul_pow, div_pow, mul_pow, mul_pow, mul_pow, he,
    Real.sq_sqrt (Nat.cast_nonneg _), hr, decayRate_sq]
  ring

theorem absolute_influence_row_bound (identity : CLMMInfluenceIdentity C)
    {Δ : ℕ} (x : ℝ) (hx : 0 < x) (hx1 : x < 1) (hq : Δ + 3 ≤ Fintype.card C)
    (d : ℕ) (b : C → ℕ) (child : Fin d → CavityTree C)
    (hroot : d + (∑ c, b c) ≤ Δ) (ht : ∀ i, (child i).DegreeBudget Δ) (k : ℕ) (a : C) :
    (∑ v, ∑ c, |(CavityTree.node d b child).influenceBlock x hx (k + 1) v a c|) ≤
      totalInfluenceConstant d (Fintype.card C) * decayRate (Fintype.card C) ^ k := by
  let tree := CavityTree.node d b child
  let h : tree.Level (k + 1) → C → ℝ := fun v c => signWitness (tree.influenceBlock x hx (k + 1) v a c)
  let R := rootLevelResponse x hx hx1.le hq (tree.probabilityLaw x hx) d child ht k h
  have hh (v : tree.Level (k + 1)) : (∑ c, h v c ^ 2) ≤ (Fintype.card C : ℝ) := by
    simp only [h, signWitness_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        le_refl]
  have henergy := rootLevelResponse_energy x hx hx1.le hq (tree.probabilityLaw x hx)
    d child ht k h (Nat.cast_nonneg (Fintype.card C)) hh
  have hid : (∑ v, ∑ c, |tree.influenceBlock x hx (k + 1) v a c|) = R a := by
    have hf := identity.factorization x hx hx1 hq d b child hroot ht k h a
    simpa only [h, tree, R, mul_signWitness] using hf
  have hs : R a ^ 2 ≤ ∑ c, R c ^ 2 :=
    Finset.single_le_sum (fun c _ => sq_nonneg _) (Finset.mem_univ a)
  have hM0 : 0 ≤ totalInfluenceConstant d (Fintype.card C) * decayRate (Fintype.card C) ^ k :=
    mul_nonneg (totalInfluenceConstant_nonneg (Nat.cast_nonneg _)) (pow_nonneg (decayRate_pos _).le _)
  have hS0 : 0 ≤ ∑ v, ∑ c, |tree.influenceBlock x hx (k + 1) v a c| :=
    Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun c _ => abs_nonneg _
  have hsq := hs.trans henergy
  rw [← source_amplitude_square (C := C) d k, ← hid] at hsq
  nlinarith

theorem total_influence_decay (identity : CLMMInfluenceIdentity C)
    {Δ : ℕ} (x : ℝ) (hx : 0 < x) (hx1 : x < 1) (hq : Δ + 3 ≤ Fintype.card C)
    (d : ℕ) (b : C → ℕ) (child : Fin d → CavityTree C)
    (hroot : d + (∑ c, b c) ≤ Δ) (ht : ∀ i, (child i).DegreeBudget Δ)
    (k : ℕ) (a z : C) :
    (CavityTree.node d b child).levelTotalVariation x hx (k + 1) a z ≤
      totalInfluenceConstant Δ (Fintype.card C) * decayRate (Fintype.card C) ^ k := by
  let tree := CavityTree.node d b child
  have hpoint (v : tree.Level (k + 1)) (c : C) :
      |tree.levelMarginal (k + 1) (tree.rootConditionalLaw x hx a) v c -
        tree.levelMarginal (k + 1) (tree.rootConditionalLaw x hx z) v c| ≤
      |tree.influenceBlock x hx (k + 1) v a c| + |tree.influenceBlock x hx (k + 1) v z c| := by
    have he : tree.levelMarginal (k + 1) (tree.rootConditionalLaw x hx a) v c -
        tree.levelMarginal (k + 1) (tree.rootConditionalLaw x hx z) v c =
        tree.influenceBlock x hx (k + 1) v a c - tree.influenceBlock x hx (k + 1) v z c := by
      unfold influenceBlock
      ring
    rw [he]
    exact abs_sub _ _
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (tree.Level (k + 1)))) (fun v _ =>
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := (Finset.univ : Finset C)) (fun c _ => hpoint v c))
      (by norm_num : (0 : ℝ) ≤ 1 / 2))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have ha := absolute_influence_row_bound identity x hx hx1 hq d b child hroot ht k a
  have hz := absolute_influence_row_bound identity x hx hx1 hq d b child hroot ht k z
  have hlocal : tree.levelTotalVariation x hx (k + 1) a z ≤
      totalInfluenceConstant d (Fintype.card C) * decayRate (Fintype.card C) ^ k := by
    unfold levelTotalVariation
    rw [← Finset.mul_sum]
    dsimp only [tree] at hsum ⊢
    linarith
  have hd : (d : ℝ) ≤ Δ := by exact_mod_cast (show d ≤ Δ by omega)
  have hconst : totalInfluenceConstant d (Fintype.card C) ≤ totalInfluenceConstant Δ (Fintype.card C) := by
    unfold totalInfluenceConstant
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd
        (Real.exp_pos _).le) (Real.sqrt_nonneg _)) (sq_nonneg _)) (by norm_num)
  exact hlocal.trans (mul_le_mul_of_nonneg_right hconst (pow_nonneg (decayRate_pos _).le _))

end

end ZeroFreeness.Appendix.Girth.CavityTree

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open Finset Set PottsCI

noncomputable section

theorem exp_small_upper {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) :
    Real.exp ε ≤ 1 + 2 * ε := by
  have hc := convexOn_exp.2 (show (0 : ℝ) ∈ Set.univ from trivial)
    (show (1 : ℝ) ∈ Set.univ from trivial) (sub_nonneg.mpr hε.2) hε.1
    (by ring : (1 - ε) + ε = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hc
  have he := mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le hε.1
  linarith

theorem ratio_error_from_log {r ε : ℝ} (hr : 0 < r) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hlog : |Real.log r| ≤ ε) : |r - 1| ≤ 2 * ε := by
  have hbounds := abs_le.mp hlog
  have hrupper : r ≤ Real.exp ε := by
    simpa only [Real.exp_log hr] using Real.exp_le_exp.mpr hbounds.2
  have hrlower : Real.exp (-ε) ≤ r := by
    simpa only [Real.exp_log hr] using Real.exp_le_exp.mpr hbounds.1
  have hlow := Real.add_one_le_exp (-ε)
  have hupp := exp_small_upper ⟨hε0, hε1⟩
  apply abs_le.mpr
  constructor <;> linarith

theorem exists_uniform_burn_in {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, C * ρ ^ k ≤ 1 := by
  by_cases hc0 : C = 0
  · exact ⟨0, fun _ _ => by simp only [hc0, zero_mul]; norm_num⟩
  · have hC0 : 0 < C := lt_of_le_of_ne hC (Ne.symm hc0)
    obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / C by positivity) hρ1
    refine ⟨k₀, fun k hk => ?_⟩
    have hp := pow_le_pow_of_le_one hρ hρ1.le hk
    have hn : C * ρ ^ k₀ ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hk₀.le hC
      simpa only [mul_one_div_cancel hc0] using h
    exact (mul_le_mul_of_nonneg_left hp hC).trans hn

def relativeMixingConstant (Δ q : ℝ) : ℝ :=
  (5 / 8 : ℝ) * Δ * q * Real.exp (1 / 12) * Real.log 3

theorem relativeMixingConstant_nonneg {Δ q : ℝ} (hΔ : 0 ≤ Δ) (hq : 0 ≤ q) :
    0 ≤ relativeMixingConstant Δ q := by
  unfold relativeMixingConstant
  exact mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))

namespace CavityTree

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]

theorem eventual_ratio_spatial_mixing {Δ : ℕ} (hq : Δ + 3 ≤ Fintype.card C) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ d b (t u : Fin d → CavityTree C),
      (∀ i, Agreement k (t i) (u i)) →
      ∀ x : ℝ, 0 < x → x < 1 → d + (∑ c, b c) ≤ Δ →
      (∀ i, (t i).DegreeBudget Δ) → (∀ i, (u i).DegreeBudget Δ) → ∀ c,
      |(CavityTree.node d b t).probability x c / (CavityTree.node d b u).probability x c - 1| ≤
        2 * relativeMixingConstant Δ (Fintype.card C) * decayRate (Fintype.card C) ^ k := by
  have hq0 : 0 < (Fintype.card C : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hC := relativeMixingConstant_nonneg (Nat.cast_nonneg Δ) (Nat.cast_nonneg (Fintype.card C))
  obtain ⟨k₀, hk₀⟩ := exists_uniform_burn_in hC (decayRate_pos (Fintype.card C)).le (decayRate_lt_one hq0)
  refine ⟨k₀, ?_⟩
  intro k hk d b t u hag x hx hx1 hroot ht hu c
  have hlog := relative_spatial_decay k d b t u hag hx hx1 hq hroot ht hu c
  have htp : 0 < (CavityTree.node d b t).probability x c := by
    rw [(CavityTree.node d b t).probability_eq_gibbs hx c]
    exact div_pos ((CavityTree.node d b t).rootWeight_pos hx c) ((CavityTree.node d b t).partition_pos hx)
  have hup : 0 < (CavityTree.node d b u).probability x c := by
    rw [(CavityTree.node d b u).probability_eq_gibbs hx c]
    exact div_pos ((CavityTree.node d b u).rootWeight_pos hx c) ((CavityTree.node d b u).partition_pos hx)
  have h := ratio_error_from_log (div_pos htp hup)
    (mul_nonneg hC (pow_nonneg (decayRate_pos _).le _)) (hk₀ k hk) hlog
  simpa only [mul_assoc] using h

end CavityTree

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open Finset

attribute [local instance] Classical.propDecidable

noncomputable section

variable {V : Type*} (G : SimpleGraph V)

variable [Fintype V]

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Potts.PinningFamily
open PottsCI Separator Set Metric
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v
variable {C : Type v} [Fintype C] [Nonempty C]

end
end ZeroFreeness.Potts.PinningFamily

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open PottsCI PottsCI.FinDist ZeroFreeness.Potts ZeroFreeness.Potts.Separator Set Metric

noncomputable section

attribute [local instance] Classical.propDecidable

universe u v

def largeGirthFamily (C : Type v) [Fintype C] (g : ℕ) : PinningFamily.{u, v} C where
  contains I := (g : ℕ∞) ≤ I.graph.egirth
  restrict_mem I e p _ hI := by
    exact hI.trans (SimpleGraph.Embedding.comap e I.graph).isContained.egirth_le

variable {C : Type v} [Fintype C] [Nonempty C]

def SoftLargeGirthCoupling (C : Type v) [Fintype C] [Nonempty C]
    (Δ g : ℕ) (K : ℝ) : Prop :=
  ∀ {O : Type u} [Fintype O] (I : PinningData (Option O) C), I.DegreeBound Δ →
    (g : ℕ∞) ≤ I.graph.egirth → ∀ a b : C, ∀ x : ℝ, ∀ hx : 0 < x, x < 1 →
    W ham ((optionChildData I a).gibbs x hx.le ((optionChildData I a).partition_pos_of_parameter_pos hx))
      ((optionChildData I b).gibbs x hx.le ((optionChildData I b).partition_pos_of_parameter_pos hx)) ≤ K

theorem closed_root_coupling_of_soft {Δ g : ℕ} {K : ℝ}
    (hq : Δ + 2 ≤ Fintype.card C) (hK : 0 ≤ K)
    (hsoft : SoftLargeGirthCoupling.{u, v} C Δ g K)
    (x : PinningData.NonnegativeParameter) (hx1 : (x : ℝ) ≤ 1) :
    (largeGirthFamily.{u, v} C g).RootCouplingBound Δ (by omega) x K := by
  intro O _ I hI hd a b
  have hda := optionChildData_degreeBound I hd a
  have hdb := optionChildData_degreeBound I hd b
  have hpos : ∀ y : PinningData.NonnegativeParameter, 0 < (y : ℝ) → (y : ℝ) ≤ 1 →
      W ham ((optionChildData I a).nonnegativeGibbs hda hq y)
        ((optionChildData I b).nonnegativeGibbs hdb hq y) ≤ K := by
    intro y hy hy1
    rcases lt_or_eq_of_le hy1 with hylt | hyeq
    · exact hsoft I hd hI a b y hy hylt
    · have hyeq' : y = ⟨1, by norm_num⟩ := Subtype.ext hyeq
      subst y
      rw [PinningData.nonnegativeGibbs, PinningData.nonnegativeGibbs, W_ham_gibbs_one]
      exact hK
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ x from x.property) with hxzero | hxpos
  · have hxeq : x = PinningData.hardParameter := Subtype.ext hxzero.symm
    subst x
    exact (optionChildData I a).hard_W_le_of_positive_parameter_bound (optionChildData I b)
      hda hdb hq hardApproach tendsto_hardApproach
      (Filter.Eventually.of_forall hardApproach_pos)
      (Filter.Eventually.of_forall hardApproach_le_one)
      ham_nonneg ham_self ham_triangle ham_le_card hpos
  · exact hpos x hxpos hx1

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CLMM
open scoped BigOperators
open PottsCI PottsCI.FinDist ZeroFreeness.Potts
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v
variable {C : Type v} [Fintype C]

def singleSiteMass {O : Type u} [Fintype O] (μ : FinDist (O → C)) (o : O) (c : C) : ℝ :=
  ∑ σ, if σ o = c then μ.w σ else 0

def ambientSphereInfluence {A O : Type u} [Fintype O] (G : SimpleGraph A)
    (e : Option O ↪ A) (R : ℕ) (μ ν : FinDist (O → C)) : ℝ :=
  ∑ o, if G.edist (e none) (e (some o)) = (R : ℕ∞) then
    (1 / 2 : ℝ) * ∑ c, |singleSiteMass μ o c - singleSiteMass ν o c| else 0

def FixedAmbientSphereDecay (C : Type v) [Fintype C] (Δ g R : ℕ) (x ε : ℝ) : Prop :=
  ∀ {A : Type u} [Fintype A] (J : PinningData A C),
    J.DegreeBound Δ → (g : ℕ∞) ≤ J.graph.egirth →
    ∀ {O : Type u} [Fintype O] (e : Option O ↪ A) (pin : A → Option C),
    (∀ a, pin a = none ↔ a ∈ Set.range e) →
    let I := restrictPinningData J e pin
    ∀ (a b : C) (hx : 0 ≤ x) (ha : 0 < (optionChildData I a).partition x)
      (hb : 0 < (optionChildData I b).partition x),
      ambientSphereInfluence J.graph e R ((optionChildData I a).gibbs x hx ha)
        ((optionChildData I b).gibbs x hx hb) ≤ ε

end
end ZeroFreeness.Appendix.CLMM

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CLMM
open scoped BigOperators
open PottsCI ZeroFreeness.Potts ZeroFreeness.Potts.Separator Finset
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
universe u v
variable {A O : Type u} {C : Type v} [Fintype A] [Fintype O] [Fintype C]

theorem restrict_constraintDegree (J : PinningData A C) (e : O ↪ A) (pin : A → Option C)
    (hdom : ∀ a, pin a = none ↔ a ∈ Set.range e) (w : O) :
    (restrictPinningData J e pin).constraintDegree w = J.constraintDegree (e w) := by
  have hset : (univ : Finset O).map e = univ.filter (fun a => pin a = none) := by
    ext a
    simp only [mem_map, mem_univ, true_and, mem_filter]
    exact (hdom a).symm
  have hdegree : (restrictPinningData J e pin).graph.degree w =
      ∑ a : A, if pin a = none then (if J.graph.Adj (e w) a then 1 else 0) else 0 := by
    rw [graph_degree_eq_adj_sum]
    change (∑ o : O, if J.graph.Adj (e w) (e o) then 1 else 0) = _
    rw [← Finset.sum_map (f := fun a => if J.graph.Adj (e w) a then 1 else 0), hset, Finset.sum_filter]
  have hboundary : (∑ c, (restrictPinningData J e pin).boundaryCount w c) =
      (∑ c, J.boundaryCount (e w) c) +
        ∑ a : A, ∑ c : C, if J.graph.Adj (e w) a ∧ pin a = some c then 1 else 0 := by
    simp only [restrictPinningData_count, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
  have hpoint (a : A) :
      (if pin a = none then (if J.graph.Adj (e w) a then 1 else 0) else 0) +
        (∑ c : C, if J.graph.Adj (e w) a ∧ pin a = some c then 1 else 0) =
          (if J.graph.Adj (e w) a then 1 else 0) := by
    cases pin a with
    | none => simp only [↓reduceIte, reduceCtorEq, and_false, sum_const_zero, add_zero]
    | some c => by_cases ha : J.graph.Adj (e w) a <;> simp only [eq_comm, reduceCtorEq, ↓reduceIte,
        ha, Option.some.injEq, true_and, sum_ite_eq, mem_univ, zero_add, false_and, sum_const_zero,
        add_zero]
  unfold PinningData.constraintDegree
  rw [hdegree, hboundary, graph_degree_eq_adj_sum]
  have hsum := congrArg (fun f : A → ℕ => ∑ a, f a) (funext hpoint)
  simp only [Finset.sum_add_distrib] at hsum
  omega

theorem restrict_degreeBound (J : PinningData A C) (e : O ↪ A) (pin : A → Option C)
    (hdom : ∀ a, pin a = none ↔ a ∈ Set.range e) {Δ : ℕ} (hd : J.DegreeBound Δ) :
    (restrictPinningData J e pin).DegreeBound Δ := by
  intro w
  rw [restrict_constraintDegree J e pin hdom]
  exact hd (e w)

end
end ZeroFreeness.Appendix.CLMM

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open PottsCI Finset

noncomputable section

variable {C T : Type*} [Fintype C] [Fintype T]

variable [DecidableEq C]

variable {D : Type*} [Fintype D]

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open PottsCI Finset

noncomputable section

attribute [local instance] Classical.propDecidable

variable {C D : Type*} [Fintype C] [Fintype D]

variable [DecidableEq C]

namespace ConditionalStar

end ConditionalStar

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open PottsCI Finset

noncomputable section
attribute [local instance] Classical.propDecidable

variable {C D I : Type*} [Fintype C] [Fintype D]

variable {L : Type*}

variable [Fintype I]

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth
open scoped BigOperators
open PottsCI
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {Ω Λ C U O : Type*} [Fintype Ω] [Fintype Λ] [Fintype C] [Fintype U] [Fintype O]

theorem expectReal_mul_const (μ : FinDist Ω) (f : Ω → ℝ) (a : ℝ) :
    expectReal μ (fun ω => f ω * a) = expectReal μ f * a := by
  simp only [expectReal, ← mul_assoc, Finset.sum_mul]

namespace InsertionModel
variable [DecidableEq C] [DecidableEq U]

end InsertionModel
end
end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth
open scoped BigOperators
open PottsCI
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {Ω C U W : Type*} [Fintype Ω] [Fintype C] [Fintype U] [Fintype W]

end
end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth
open scoped BigOperators
open PottsCI
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {Ω C : Type*} [Fintype Ω] [Fintype C] [DecidableEq C]

def coordinateMarginal (μ : FinDist Ω) (k : Ω → C) : FinDist C := mapLaw μ k

def coordinateMean (μ : FinDist Ω) (k : Ω → C) (f : Ω → ℝ) (c : C) : ℝ :=
  expectReal μ (fun ω => f ω * colourIndicator c (k ω)) / (coordinateMarginal μ k).w c

theorem coordinateIndicator_mean (μ : FinDist Ω) (k : Ω → C) (c : C) :
    expectReal μ (fun ω => colourIndicator c (k ω)) = (coordinateMarginal μ k).w c := by
  rw [← ZeroFreeness.expectReal_mapLaw]
  exact expect_colourIndicator _ _

end
end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge
open PottsCI Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (priority := 2000) (A : Type*) : DecidableEq A := Classical.decEq A
set_option linter.unusedSectionVars false

namespace FiniteSystem
variable {V E A L : Type*} [Fintype V] [Fintype E] [Fintype A] [Fintype L]

end FiniteSystem
end
end ZeroFreeness.Appendix.Edge

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge.FiniteSystem
open PottsCI Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (priority := 2000) (A : Type*) : DecidableEq A := Classical.decEq A
set_option linter.unusedSectionVars false
variable {V E A L : Type*} [Fintype V] [Fintype E] [Fintype A] [Fintype L]

end
end ZeroFreeness.Appendix.Edge.FiniteSystem

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge.FiniteSystem
open PottsCI Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (priority := 2000) (A : Type*) : DecidableEq A := Classical.decEq A
set_option linter.unusedSectionVars false
variable {V E A L : Type*} [Fintype V] [Fintype E] [Fintype A] [Fintype L]

end
end ZeroFreeness.Appendix.Edge.FiniteSystem

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge

open PottsCI PottsCI.FinDist
open scoped BigOperators

noncomputable section

variable {S T J : Type*} [Fintype S] [Fintype T] [Fintype J]

end
end ZeroFreeness.Appendix.Edge

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge
open PottsCI PottsCI.FinDist
open scoped BigOperators
noncomputable section
variable {S T J : Type*} [Fintype S] [Fintype T] [Fintype J]

end
end ZeroFreeness.Appendix.Edge

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge.FiniteLaw
open PottsCI PottsCI.FinDist Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {S T J : Type*} [Fintype S] [Fintype T] [Fintype J]

def eventMass (μ : FinDist S) (P : S → Prop) : ℝ := ∑ x, if P x then μ.w x else 0

lemma eventMass_nonneg (μ : FinDist S) (P : S → Prop) : 0 ≤ eventMass μ P := by
  apply Finset.sum_nonneg
  intro x _
  split_ifs <;> first | exact μ.nonneg x | rfl

lemma eventWeight_le_mass (μ : FinDist S) (P : S → Prop) (x : S) :
    (if P x then μ.w x else 0) ≤ eventMass μ P := by
  apply Finset.single_le_sum _ (Finset.mem_univ x)
  intro y _
  split_ifs <;> first | exact μ.nonneg y | rfl

def conditional (μ : FinDist S) (P : S → Prop) : FinDist S :=
  if h : 0 < eventMass μ P then
    { w x := (if P x then μ.w x else 0) / eventMass μ P
      nonneg x := div_nonneg (by split_ifs <;> first | exact μ.nonneg x | rfl) h.le
      sum_one := by rw [← Finset.sum_div]; exact div_self h.ne' }
  else μ

lemma conditional_w (μ : FinDist S) (P : S → Prop) (h : 0 < eventMass μ P) (x : S) :
    (conditional μ P).w x = (if P x then μ.w x else 0) / eventMass μ P := by
  simp only [conditional, dif_pos h]

lemma mass_mul_conditional (μ : FinDist S) (P : S → Prop) (x : S) :
    eventMass μ P * (conditional μ P).w x = if P x then μ.w x else 0 := by
  by_cases hp : 0 < eventMass μ P
  · rw [conditional_w μ P hp, mul_div_cancel₀ _ hp.ne']
  · have hz : eventMass μ P = 0 := le_antisymm (le_of_not_gt hp) (eventMass_nonneg μ P)
    rw [hz, zero_mul]
    have hs := eventWeight_le_mass μ P x
    rw [hz] at hs
    apply le_antisymm
    · split_ifs <;> first | exact μ.nonneg x | rfl
    · exact hs

lemma conditional_pos_support (μ : FinDist S) (P : S → Prop)
    (hp : 0 < eventMass μ P) {x : S} (hx : 0 < (conditional μ P).w x) : P x ∧ 0 < μ.w x := by
  rw [conditional_w μ P hp] at hx
  have ht := (div_pos_iff_of_pos_right hp).mp hx
  by_cases hP : P x
  · exact ⟨hP, by simpa only [if_pos hP] using ht⟩
  · simp only [if_neg hP] at ht
    exact (lt_irrefl _ ht).elim

def marginal (μ : FinDist S) (f : S → T) : FinDist T where
  w t := eventMass μ (fun x => f x = t)
  nonneg t := eventMass_nonneg μ _
  sum_one := by
    unfold eventMass
    rw [Finset.sum_comm]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte]
    exact μ.sum_one

theorem marginal_bind_conditional (μ : FinDist S) (f : S → T) :
    (marginal μ f).bind (fun t => conditional μ (fun x => f x = t)) = μ := by
  ext x
  change (∑ t, eventMass μ (fun y => f y = t) *
    (conditional μ (fun y => f y = t)).w x) = μ.w x
  simp_rw [mass_mul_conditional]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte]

end
end ZeroFreeness.Appendix.Edge.FiniteLaw

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth.Doob
open scoped BigOperators
open PottsCI Finset
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {Ω A C : Type*} [Fintype Ω] [Fintype A] [Fintype C]

abbrev observed (μ : FinDist Ω) (k : Ω → A) : FinDist A := Edge.FiniteLaw.marginal μ k
abbrev given (μ : FinDist Ω) (k : Ω → A) (a : A) : FinDist Ω :=
  Edge.FiniteLaw.conditional μ (fun ω => k ω = a)

def observedMean (μ : FinDist Ω) (k : Ω → A) (f : Ω → ℝ) (a : A) : ℝ :=
  expectReal (given μ k a) f

variable [DecidableEq C]

theorem observed_eq_coordinateMarginal (μ : FinDist Ω) (k : Ω → C) :
    observed μ k = coordinateMarginal μ k := by
  apply FinDist.ext
  funext c
  unfold observed Edge.FiniteLaw.marginal Edge.FiniteLaw.eventMass coordinateMarginal mapLaw FinDist.bind FinDist.pure
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hc : k ω = c
  · simp only [hc, ↓reduceIte, mul_one]
  · have hc' : c ≠ k ω := Ne.symm hc
    simp only [hc, ↓reduceIte, hc', mul_zero]

theorem observedMean_eq_coordinateMean (μ : FinDist Ω) (k : Ω → C) (f : Ω → ℝ) (c : C)
    (hc : 0 < (observed μ k).w c) :
    observedMean μ k f c = coordinateMean μ k f c := by
  unfold observedMean expectReal
  simp_rw [given, Edge.FiniteLaw.conditional_w μ (fun ω => k ω = c) hc]
  unfold coordinateMean expectReal
  rw [← observed_eq_coordinateMarginal]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : k ω = c <;> simp only [h, ↓reduceIte, colourIndicator, mul_one, zero_mul, mul_zero]

end
end ZeroFreeness.Appendix.Girth.Doob

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth.Doob
open scoped BigOperators
open PottsCI Finset
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {Ω C : Type*} [Fintype Ω] [Fintype C] [DecidableEq C]

end
end ZeroFreeness.Appendix.Girth.Doob

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge

open Polynomial
open scoped BigOperators

noncomputable section

end
end ZeroFreeness.Appendix.Edge

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge

open Polynomial
open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {R : Type*} [Fintype R] [DecidableEq R]

end
end ZeroFreeness.Appendix.Edge

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge

open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {I J R : Type*} [Fintype I] [Fintype J] [Fintype R]
variable [DecidableEq I] [DecidableEq J] [DecidableEq R]

end
end ZeroFreeness.Appendix.Edge

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge

open PottsCI
open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable
local instance (priority := 2000) (A : Type*) : DecidableEq A := Classical.decEq A
set_option linter.unusedSectionVars false

namespace EndpointGeometry

variable {V E C R : Type*} [Fintype V] [Fintype E] [Fintype C] [Fintype R]

end EndpointGeometry
end
end ZeroFreeness.Appendix.Edge

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge

open Polynomial
open scoped BigOperators

noncomputable section

end
end ZeroFreeness.Appendix.Edge

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge

open Polynomial Filter
open scoped BigOperators Topology

noncomputable section

end
end ZeroFreeness.Appendix.Edge

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge

open PottsCI Filter
open scoped BigOperators Topology

noncomputable section
attribute [local instance] Classical.propDecidable
local instance (priority := 2000) (A : Type*) : DecidableEq A := Classical.decEq A
set_option linter.unusedSectionVars false

namespace EndpointGeometry

variable {V E C : Type*} [Fintype V] [Fintype E] [Fintype C]

end EndpointGeometry
end
end ZeroFreeness.Appendix.Edge

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge

open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

namespace SlotWeights

end SlotWeights

variable {C : Type*} [Fintype C]

section Removal

variable {S L : Type*}

end Removal

end
end ZeroFreeness.Appendix.Edge

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge
open PottsCI
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (priority := 2000) (A : Type*) : DecidableEq A := Classical.decEq A
set_option linter.unusedSectionVars false

namespace EndpointGeometry
variable {V E C R : Type*} [Fintype V] [Fintype E] [Fintype C] [Fintype R]

end EndpointGeometry
end
end ZeroFreeness.Appendix.Edge

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge
open PottsCI
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (priority := 2000) (A : Type*) : DecidableEq A := Classical.decEq A
set_option linter.unusedSectionVars false

namespace EndpointGeometry
variable {V E C : Type*} [Fintype V] [Fintype E] [Fintype C]

end EndpointGeometry
end
end ZeroFreeness.Appendix.Edge

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge
open PottsCI
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (priority := 2000) (A : Type*) : DecidableEq A := Classical.decEq A
set_option linter.unusedSectionVars false

namespace EndpointGeometry
variable {V E F C : Type*} [Fintype V] [Fintype E] [Fintype F] [Fintype C]

end EndpointGeometry
end
end ZeroFreeness.Appendix.Edge

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge
open PottsCI
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (priority := 2000) (A : Type*) : DecidableEq A := Classical.decEq A
set_option linter.unusedSectionVars false

namespace EndpointGeometry
variable {V E C R : Type*} [Fintype V] [Fintype E] [Fintype C] [Fintype R]

end EndpointGeometry
end
end ZeroFreeness.Appendix.Edge

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge.FiniteSystem
open PottsCI PottsCI.FinDist Finset FiniteLaw
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V E A L : Type*} [Fintype V] [Fintype E] [Fintype A] [Fintype L]
local instance (priority := 2000) : DecidableEq V := Classical.decEq V
local instance (priority := 2000) : DecidableEq E := Classical.decEq E
local instance (priority := 2000) : DecidableEq A := Classical.decEq A
local instance (priority := 2000) : DecidableEq L := Classical.decEq L

end
end ZeroFreeness.Appendix.Edge.FiniteSystem

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge.FiniteSystem
open PottsCI PottsCI.FinDist Finset FiniteLaw
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V E A L : Type*} [Fintype V] [Fintype E] [Fintype A] [Fintype L]
local instance (priority := 2000) : DecidableEq V := Classical.decEq V
local instance (priority := 2000) : DecidableEq E := Classical.decEq E
local instance (priority := 2000) : DecidableEq A := Classical.decEq A
local instance (priority := 2000) : DecidableEq L := Classical.decEq L

end
end ZeroFreeness.Appendix.Edge.FiniteSystem

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge.FiniteSystem
open PottsCI PottsCI.FinDist Finset FiniteLaw
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V E A L : Type*} [Fintype V] [Fintype E] [Fintype A] [Fintype L]
local instance (priority := 2000) : DecidableEq V := Classical.decEq V
local instance (priority := 2000) : DecidableEq E := Classical.decEq E
local instance (priority := 2000) : DecidableEq A := Classical.decEq A
local instance (priority := 2000) : DecidableEq L := Classical.decEq L

end
end ZeroFreeness.Appendix.Edge.FiniteSystem

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge.FiniteSystem
open PottsCI PottsCI.FinDist Finset FiniteLaw
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V E A L : Type*} [Fintype V] [Fintype E] [Fintype A] [Fintype L]
local instance (priority := 2000) : DecidableEq V := Classical.decEq V
local instance (priority := 2000) : DecidableEq E := Classical.decEq E
local instance (priority := 2000) : DecidableEq A := Classical.decEq A
local instance (priority := 2000) : DecidableEq L := Classical.decEq L

end
end ZeroFreeness.Appendix.Edge.FiniteSystem

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge.FiniteSystem
open PottsCI PottsCI.FinDist Finset FiniteLaw
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V E A L : Type*} [Fintype V] [Fintype E] [Fintype A] [Fintype L]
local instance (priority := 2000) : DecidableEq V := Classical.decEq V
local instance (priority := 2000) : DecidableEq E := Classical.decEq E
local instance (priority := 2000) : DecidableEq A := Classical.decEq A
local instance (priority := 2000) : DecidableEq L := Classical.decEq L

end
end ZeroFreeness.Appendix.Edge.FiniteSystem

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge.FiniteSystem
open PottsCI PottsCI.FinDist Finset FiniteLaw
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V E A L : Type*} [Fintype V] [Fintype E] [Fintype A] [Fintype L]
local instance (priority := 2000) : DecidableEq V := Classical.decEq V
local instance (priority := 2000) : DecidableEq E := Classical.decEq E
local instance (priority := 2000) : DecidableEq A := Classical.decEq A
local instance (priority := 2000) : DecidableEq L := Classical.decEq L

end
end ZeroFreeness.Appendix.Edge.FiniteSystem

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Edge
open PottsCI PottsCI.FinDist Filter
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

namespace FiniteLaw
variable {S T : Type*} [Fintype S] [Fintype T]

lemma eventMass_mapLaw (μ : FinDist S) (f : S → T) (P : T → Prop) :
    eventMass (ZeroFreeness.mapLaw μ f) P = eventMass μ (fun x => P (f x)) := by
  have h := ZeroFreeness.expectReal_mapLaw μ f (fun y => if P y then (1 : ℝ) else 0)
  simpa only [ZeroFreeness.expectReal, mul_ite, mul_one, mul_zero, eventMass] using h

theorem conditional_mapLaw (μ : FinDist S) (f : S → T) (P : T → Prop) :
    ZeroFreeness.mapLaw (conditional μ (fun x => P (f x))) f = conditional (ZeroFreeness.mapLaw μ f) P := by
  by_cases hp : 0 < eventMass μ (fun x => P (f x))
  · have hpm : 0 < eventMass (ZeroFreeness.mapLaw μ f) P := by rwa [eventMass_mapLaw]
    apply FinDist.ext
    funext y
    rw [conditional_w _ _ hpm, eventMass_mapLaw]
    change (∑ x, (conditional μ (fun x => P (f x))).w x *
      (if y = f x then 1 else 0)) = _
    simp only [conditional_w _ _ hp]
    by_cases hy : P y
    · rw [if_pos hy]
      change _ = (∑ x, μ.w x * (if y = f x then 1 else 0)) / _
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hxy : y = f x
      · simp only [hxy ▸ hy, if_true, hxy, mul_one]
      · simp only [if_neg hxy, mul_zero, zero_div]
    · rw [if_neg hy, zero_div]
      apply Finset.sum_eq_zero
      intro x _
      by_cases hxy : y = f x
      · simp only [show ¬P (f x) from hxy ▸ hy, if_false, zero_div, zero_mul]
      · simp only [if_neg hxy, mul_zero]
  · have hpm : ¬0 < eventMass (ZeroFreeness.mapLaw μ f) P := by rwa [eventMass_mapLaw]
    simp only [conditional, dif_neg hp, dif_neg hpm]

end FiniteLaw

namespace EndpointGeometry
open FiniteLaw FiniteSystem
variable {V E C R : Type*} [Fintype V] [Fintype E] [Fintype C] [Fintype R]
local instance (priority := 2000) : DecidableEq V := Classical.decEq V
local instance (priority := 2000) : DecidableEq E := Classical.decEq E
local instance (priority := 2000) : DecidableEq C := Classical.decEq C
local instance (priority := 2000) : DecidableEq R := Classical.decEq R

end EndpointGeometry
end
end ZeroFreeness.Appendix.Edge

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth
open scoped BigOperators
open PottsCI Finset
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {Ω Λ C : Type*} [Fintype Ω] [Fintype Λ] [Fintype C] [DecidableEq C]

namespace Doob

theorem given_map (μ : FinDist Ω) (e : Ω → Λ) (k : Λ → C) (c : C) :
    given (mapLaw μ e) k c = mapLaw (given μ (fun ω => k (e ω)) c) e :=
  (Edge.FiniteLaw.conditional_mapLaw μ e (fun ω => k ω = c)).symm

end Doob
end
end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth
open scoped BigOperators
open PottsCI
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {Ω U C : Type*} [Fintype Ω] [Fintype U] [Fintype C] [DecidableEq C]

namespace RootInsertion
variable (μ : FinDist Ω) (k : U → Ω → C) (s : ℝ)

end RootInsertion

end
end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth
open scoped BigOperators
open PottsCI ZeroFreeness.Potts ZeroFreeness.Potts.Separator
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] [Nonempty C]

namespace GraphResponseRoot
variable (I : PinningData (Option V) C)

def rootCoordinate (σ : Option V → C) : C := σ none
def join (a : C) (σ : V → C) : Option V → C := Option.elim' a σ

def coloringEquiv : (Option V → C) ≃ C × (V → C) where
  toFun σ := (σ none, fun v => σ (some v))
  invFun a := join a.1 a.2
  left_inv σ := by funext v; cases v <;> rfl
  right_inv a := rfl

theorem sum_colorings {M : Type*} [AddCommMonoid M] (f : (Option V → C) → M) :
    (∑ σ, f σ) = ∑ a, ∑ σ : V → C, f (join a σ) := by
  rw [Fintype.sum_equiv coloringEquiv _ (fun p => f (join p.1 p.2))
    (fun σ => by congr 1; exact (coloringEquiv.left_inv σ).symm), Fintype.sum_prod_type]

theorem parent_weight (x : ℝ) (a : C) (σ : V → C) :
    I.weight x (join a σ) = x ^ I.boundaryCount none a * (optionChildData I a).weight x σ := by
  let τ : Separator.Vertex Empty Unit V → C := Separator.join (fun e => e.elim) (fun _ => a) σ
  have he : (relabelColouring optionSeparatorEquiv).symm τ = join a σ := by
    funext v
    cases v <;> rfl
  rw [← he, ← weight_relabel I optionSeparatorEquiv x τ]
  rw [real_weight_eq_product, real_weight_eq_product]
  change Separator.weight (optionSeparatorData I) x τ = _
  rw [show τ = Separator.join (fun e => e.elim) (fun _ => a) σ from rfl,
    weight_join _ (optionSeparatorData_separates I), optionSeparator_insideWeight,
    exteriorWeight_eq_pinningProductWeight _ (optionSeparatorData_separates I),
    optionSeparatorData_exterior]

variable (x : ℝ) (hx : 0 < x)

def parentLaw : FinDist (Option V → C) := I.gibbs x hx.le (I.partition_pos_of_parameter_pos hx)
def childLaw (a : C) : FinDist (V → C) :=
  (optionChildData I a).gibbs x hx.le ((optionChildData I a).partition_pos_of_parameter_pos hx)

def rootLaw : FinDist C where
  w a := x ^ I.boundaryCount none a * (optionChildData I a).partition x / I.partition x
  nonneg a := div_nonneg (mul_nonneg (pow_nonneg hx.le _) ((optionChildData I a).partition_nonneg hx.le))
    (I.partition_nonneg hx.le)
  sum_one := by
    rw [← Finset.sum_div]
    have hp := option_parent_partition I x
    simp_rw [← real_partition_eq_product] at hp
    rw [← hp]
    exact div_self (I.partition_pos_of_parameter_pos hx).ne'

theorem rootLaw_pos (a : C) : 0 < (rootLaw I x hx).w a :=
  div_pos (mul_pos (pow_pos hx _) ((optionChildData I a).partition_pos_of_parameter_pos hx))
    (I.partition_pos_of_parameter_pos hx)

theorem parent_expectation (f : (Option V → C) → ℝ) :
    expectReal (parentLaw I x hx) f =
      expectReal (rootLaw I x hx) (fun a => expectReal (childLaw I x hx a) (fun σ => f (join a σ))) := by
  unfold expectReal parentLaw childLaw rootLaw PinningData.gibbs
  simp only
  rw [sum_colorings]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [parent_weight]
  field_simp [((optionChildData I a).partition_pos_of_parameter_pos hx).ne']

theorem rootMarginal_eq : coordinateMarginal (parentLaw I x hx) rootCoordinate = rootLaw I x hx := by
  apply FinDist.ext
  funext a
  rw [← coordinateIndicator_mean, parent_expectation]
  have he : (fun b => expectReal (childLaw I x hx b) (fun σ => colourIndicator a (rootCoordinate (join b σ)))) =
      fun b => colourIndicator a b := by
    funext b
    exact expectReal_const (childLaw I x hx b) (colourIndicator a b)
  rw [he]
  exact expect_colourIndicator _ _

theorem root_mean (f : (Option V → C) → ℝ) (a : C) :
    coordinateMean (parentLaw I x hx) rootCoordinate f a =
      expectReal (childLaw I x hx a) (fun σ => f (join a σ)) := by
  unfold coordinateMean
  rw [rootMarginal_eq, parent_expectation]
  have he : (fun b => expectReal (childLaw I x hx b) (fun σ => f (join b σ) * colourIndicator a (rootCoordinate (join b σ)))) =
      fun b => expectReal (childLaw I x hx b) (fun σ => f (join b σ)) * colourIndicator a b := by
    funext b
    exact expectReal_mul_const (childLaw I x hx b) (fun σ => f (join b σ)) (colourIndicator a b)
  rw [he]
  simp only [expectReal, colourIndicator, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  field_simp [(rootLaw_pos I x hx a).ne']

end GraphResponseRoot
end
end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth
open scoped BigOperators
open PottsCI ZeroFreeness.Potts ZeroFreeness.Potts.Separator Finset
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] [Nonempty C]

namespace GraphResponseRoot
variable (I : PinningData (Option V) C) (x : ℝ) (hx : 0 < x)

theorem given_parent_eq (a : C) :
    Doob.given (parentLaw I x hx) rootCoordinate a = mapLaw (childLaw I x hx a) (join a) := by
  have hp : 0 < (Doob.observed (parentLaw I x hx) rootCoordinate).w a := by
    rw [Doob.observed_eq_coordinateMarginal, rootMarginal_eq]
    exact rootLaw_pos I x hx a
  have he (f : (Option V → C) → ℝ) :
      expectReal (Doob.given (parentLaw I x hx) rootCoordinate a) f =
        expectReal (mapLaw (childLaw I x hx a) (join a)) f := by
    rw [expectReal_mapLaw]
    exact (Doob.observedMean_eq_coordinateMean (parentLaw I x hx) rootCoordinate f a hp).trans
      (root_mean I x hx f a)
  apply FinDist.ext
  funext σ
  simpa only [expect_colourIndicator] using he (colourIndicator σ)

end GraphResponseRoot
end
end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth.DoobPinning
open scoped BigOperators
open PottsCI ZeroFreeness.Potts ZeroFreeness.Potts.Separator Finset
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] [Nonempty C]

abbrev Remaining (v : V) := {u : V // u ≠ v}
def rootIndex (v : V) : V ≃ Option (Remaining v) := (Equiv.optionSubtypeNe v).symm
def rootData (I : PinningData V C) (v : V) : PinningData (Option (Remaining v)) C := relabelData I (rootIndex v)
def childData (I : PinningData V C) (v : V) (c : C) : PinningData (Remaining v) C := optionChildData (rootData I v) c

def extendColouring (v : V) (c : C) (σ : Remaining v → C) : V → C :=
  (relabelColouring (rootIndex v)).symm (GraphResponseRoot.join c σ)

theorem extendColouring_root (v : V) (c : C) (σ : Remaining v → C) : extendColouring v c σ v = c := by
  simp only [extendColouring, relabelColouring, Equiv.coe_fn_symm_mk, Function.comp_apply,
    rootIndex, Equiv.optionSubtypeNe_symm_self, GraphResponseRoot.join, Option.elim'_none]

theorem extendColouring_remaining (v : V) (c : C) (σ : Remaining v → C) (u : Remaining v) :
    extendColouring v c σ u.val = σ u := by
  simp only [extendColouring, relabelColouring, Equiv.coe_fn_symm_mk, Function.comp_apply,
    rootIndex, Equiv.optionSubtypeNe_symm_of_ne u.property, GraphResponseRoot.join, Option.elim'_some]

def law (I : PinningData V C) (x : ℝ) (hx : 0 < x) : FinDist (V → C) :=
  I.gibbs x hx.le (I.partition_pos_of_parameter_pos hx)

theorem rootLaw_back (I : PinningData V C) (v : V) (x : ℝ) (hx : 0 < x) :
    mapLaw (GraphResponseRoot.parentLaw (rootData I v) x hx) (relabelColouring (rootIndex v)).symm = law I x hx := by
  apply FinDist.ext
  funext σ
  rw [mapLaw_equiv_w]
  change (rootData I v).weight x (relabelColouring (rootIndex v) σ) / (rootData I v).partition x =
    I.weight x σ / I.partition x
  rw [rootData, weight_relabel, partition_relabel, Equiv.symm_apply_apply]

theorem given_eq_child (I : PinningData V C) (v : V) (c : C) (x : ℝ) (hx : 0 < x) :
    Doob.given (law I x hx) (fun σ => σ v) c =
      mapLaw (law (childData I v c) x hx) (extendColouring v c) := by
  rw [← rootLaw_back I v x hx, Doob.given_map]
  have hk : (fun σ : Option (Remaining v) → C => (relabelColouring (rootIndex v)).symm σ v) =
      GraphResponseRoot.rootCoordinate := by
    funext σ
    simp only [relabelColouring, Equiv.coe_fn_symm_mk, Function.comp_apply,
      rootIndex, Equiv.optionSubtypeNe_symm_self, GraphResponseRoot.rootCoordinate]
  rw [hk, GraphResponseRoot.given_parent_eq, mapLaw_comp]
  rfl

theorem remaining_card_lt (v : V) : Fintype.card (Remaining v) < Fintype.card V :=
  Fintype.card_subtype_lt (x := v) (by simp only [ne_eq, not_true_eq_false, not_false_eq_true])

end
end ZeroFreeness.Appendix.Girth.DoobPinning

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CLMM.Lemma513
open scoped BigOperators
open PottsCI PottsCI.FinDist ZeroFreeness ZeroFreeness.Potts ZeroFreeness.Appendix.Edge.FiniteLaw
open ZeroFreeness.Appendix.Girth
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

universe u v

section Couplings

theorem W_add_const_le {S T : Type*} [Fintype S] [Fintype T] (d : S → T → ℝ)
    (hd : ∀ x y, 0 ≤ d x y) (t : ℝ) (ht : 0 ≤ t) (μ : FinDist S) (ν : FinDist T) :
    W (fun x y => d x y + t) μ ν ≤ W d μ ν + t := by
  have h : W (fun x y => d x y + t) μ ν - t ≤ W d μ ν := by
    apply le_W
    intro γ
    have h1 := W_le_cost (fun x y => add_nonneg (hd x y) ht) γ
    have h2 : γ.cost (fun x y => d x y + t) = γ.cost d + t := by
      unfold Coupling.cost
      have h3 : ∑ x, ∑ y, γ.w x y * t = t := by
        simp_rw [← Finset.sum_mul]
        rw [γ.total_mass, one_mul]
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [h3]
    linarith
  linarith

theorem W_le_of_support {S T : Type*} [Fintype S] [Fintype T] (d : S → T → ℝ)
    (hd : ∀ x y, 0 ≤ d x y) (μ : FinDist S) (ν : FinDist T) (B : ℝ)
    (h : ∀ x y, 0 < μ.w x → 0 < ν.w y → d x y ≤ B) : W d μ ν ≤ B := by
  refine (W_le_cost hd (Coupling.prod μ ν)).trans ?_
  unfold Coupling.cost Coupling.prod
  dsimp only
  calc ∑ x, ∑ y, μ.w x * ν.w y * d x y ≤ ∑ x, ∑ y, μ.w x * ν.w y * B := by
        apply Finset.sum_le_sum; intro x _; apply Finset.sum_le_sum; intro y _
        rcases eq_or_lt_of_le (μ.nonneg x) with hx | hx
        · rw [← hx]; simp only [zero_mul, Std.le_refl]
        rcases eq_or_lt_of_le (ν.nonneg y) with hy | hy
        · rw [← hy]; simp only [mul_zero, zero_mul, Std.le_refl]
        exact mul_le_mul_of_nonneg_left (h x y hx hy) (mul_nonneg hx.le hy.le)
    _ = B := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ν.sum_one, one_mul, μ.sum_one,
          one_mul]

theorem W_le_split {Ω X : Type*} [Fintype Ω] [Fintype X] [DecidableEq X]
    (d : Ω → Ω → ℝ) (hd : ∀ x y, 0 ≤ d x y) (μ ν : FinDist Ω) (k : Ω → X) (A B : ℝ)
    (hB : 0 < B)
    (hsame : ∀ a, W d (conditional μ (fun ω => k ω = a)) (conditional ν (fun ω => k ω = a)) ≤ A)
    (hdiff : ∀ a a', a ≠ a' →
      W d (conditional μ (fun ω => k ω = a)) (conditional ν (fun ω => k ω = a')) ≤ A + B) :
    W d μ ν ≤ A + B * ((∑ a, |(marginal μ k).w a - (marginal ν k).w a|) / 2) := by
  set α := marginal μ k
  set β := marginal ν k
  let M := fun t => conditional μ (fun x => k x = t)
  let N := fun t => conditional ν (fun x => k x = t)
  let disc : X → X → ℝ := fun a a' => if a = a' then 0 else 1
  have hdisc0 : ∀ a a', 0 ≤ disc a a' := by
    intro a a'; dsimp only [disc]; split_ifs <;> norm_num
  have hdisc1 : ∀ a a', disc a a' ≤ 1 := by
    intro a a'; dsimp only [disc]; split_ifs <;> norm_num
  have key : ∀ γ : Coupling α β, W d μ ν ≤ A + B * γ.cost disc := by
    intro γ
    have hμ : α.bind M = μ := marginal_bind_conditional μ k
    have hν : β.bind N = ν := marginal_bind_conditional ν k
    calc W d μ ν = W d (α.bind M) (β.bind N) := by rw [hμ, hν]
      _ ≤ ∑ a, ∑ b, γ.w a b * W d (M a) (N b) := W_bind_le hd γ M N
      _ ≤ ∑ a, ∑ b, γ.w a b * (A + B * disc a b) := by
          apply Finset.sum_le_sum; intro a _; apply Finset.sum_le_sum; intro b _
          apply mul_le_mul_of_nonneg_left _ (γ.nonneg a b)
          by_cases hab : a = b
          · subst hab
            simp only [disc, if_pos rfl, mul_zero, add_zero]
            exact hsame a
          · simp only [disc, if_neg hab, mul_one]
            exact hdiff a b hab
      _ = A + B * γ.cost disc := by
          unfold Coupling.cost
          simp_rw [mul_add, Finset.sum_add_distrib]
          have h3 : ∑ x, ∑ y, γ.w x y * A = A := by
            simp_rw [← Finset.sum_mul]
            rw [γ.total_mass, one_mul]
          rw [h3, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro b _
          ring
  have hW : (W d μ ν - A) / B ≤ W disc α β := by
    apply le_W
    intro γ
    rw [div_le_iff₀ hB]
    linarith [key γ]
  have hTV := W_le_half_l1 (d := disc) (B := 1) hdisc0 (fun a => by simp only [↓reduceIte,
      disc]) hdisc1 α β
  rw [div_le_iff₀ hB] at hW
  nlinarith

end Couplings

section Separated
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]

def outer (P : V → Prop) (σ : V → C) : {w // ¬ P w} → C := fun w => σ w.val

theorem W_ham_le_of_common_marginal (P : V → Prop) (μ ν : FinDist (V → C))
    (hm : marginal μ (outer P) = marginal ν (outer P)) :
    W ham μ ν ≤ Fintype.card {w // P w} := by
  set α := marginal μ (outer P) with hα
  let M := fun t => conditional μ (fun x => outer P x = t)
  let N := fun t => conditional ν (fun x => outer P x = t)
  have hμ : α.bind M = μ := marginal_bind_conditional μ _
  have hν : α.bind N = ν := by rw [hm]; exact marginal_bind_conditional ν _
  calc W ham μ ν = W ham (α.bind M) (α.bind N) := by rw [hμ, hν]
    _ ≤ ∑ ξ, α.w ξ * W ham (M ξ) (N ξ) := by
        have h := W_bind_diag (d' := (ham : (V → C) → (V → C) → ℝ)) ham_nonneg α M N
        exact h
    _ ≤ ∑ ξ, α.w ξ * (Fintype.card {w // P w} : ℝ) := by
        apply Finset.sum_le_sum; intro ξ _
        rcases eq_or_lt_of_le (α.nonneg ξ) with h0 | hpos
        · rw [← h0]; simp only [zero_mul, Std.le_refl]
        refine mul_le_mul_of_nonneg_left ?_ hpos.le
        refine W_le_of_support _ ham_nonneg _ _ _ ?_
        intro σ τ hσ hτ
        have hσ' := (conditional_pos_support μ (fun x => outer P x = ξ) hpos hσ).1
        have hτpos : 0 < eventMass ν (fun x => outer P x = ξ) := by
          have : (marginal ν (outer P)).w ξ = α.w ξ := by rw [hm]
          change 0 < (marginal ν (outer P)).w ξ
          rw [this]; exact hpos
        have hτ' := (conditional_pos_support ν _ hτpos hτ).1
        have hagree : ∀ w, ¬ P w → σ w = τ w := by
          intro w hw
          have h1 := congrFun hσ' ⟨w, hw⟩
          have h2 := congrFun hτ' ⟨w, hw⟩
          simp only [outer] at h1 h2
          rw [h1, h2]
        unfold ham hamCard
        rw [Fintype.card_subtype]
        exact_mod_cast Finset.card_le_card (by
          intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          by_contra hP
          exact hw (hagree w hP))
    _ = Fintype.card {w // P w} := by rw [← Finset.sum_mul, α.sum_one, one_mul]

end Separated

section PottsSplit
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [Nonempty C]

def inP (P : V → Prop) (e : Sym2 V) : Prop := ∃ w ∈ e, P w

def hPart (P : V → Prop) (G' : SimpleGraph V) (b : V → C → ℕ) (x : ℝ) (σ : V → C) : ℝ :=
  (∏ u : {u // P u}, x ^ b u.val (σ u.val)) *
    ∏ e ∈ G'.edgeFinset.filter (inP P), PinningData.edgeFactor x σ e

def gPart (P : V → Prop) (G' : SimpleGraph V) (b : V → C → ℕ) (x : ℝ) (σ : V → C) : ℝ :=
  (∏ u : {u // ¬ P u}, x ^ b u.val (σ u.val)) *
    ∏ e ∈ G'.edgeFinset.filter (fun e => ¬ inP P e), PinningData.edgeFactor x σ e

theorem weight_split (P : V → Prop) (G' : SimpleGraph V) (b : V → C → ℕ) (x : ℝ)
    (σ : V → C) :
    (⟨G', b⟩ : PinningData V C).weight x σ = hPart P G' b x σ * gPart P G' b x σ := by
  unfold PinningData.weight hPart gPart
  dsimp only
  rw [← Fintype.prod_subtype_mul_prod_subtype P (fun u => x ^ b u (σ u)),
    ← Finset.prod_filter_mul_prod_filter_not G'.edgeFinset (inP P)]
  ring

theorem hPart_congr (P : V → Prop) (G' : SimpleGraph V) (b : V → C → ℕ) (x : ℝ)
    (hsep : ∀ u w, G'.Adj u w → (P u ↔ P w)) (σ σ' : V → C)
    (h : ∀ w, P w → σ w = σ' w) : hPart P G' b x σ = hPart P G' b x σ' := by
  unfold hPart
  congr 1
  · apply Finset.prod_congr rfl
    intro u _
    rw [h u.val u.prop]
  · apply Finset.prod_congr rfl
    intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨he1, he2⟩ := he
    induction e using Sym2.ind with
    | _ u w =>
      have hadj : G'.Adj u w := by simpa only [SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet] using he1
      obtain ⟨z, hz, hPz⟩ := he2
      have hPu : P u ∧ P w := by
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact ⟨hPz, (hsep _ _ hadj).mp hPz⟩
        · exact ⟨(hsep _ _ hadj).mpr hPz, hPz⟩
      rw [PinningData.edgeFactor_mk, PinningData.edgeFactor_mk, h u hPu.1, h w hPu.2]

theorem gPart_congr (P : V → Prop) (G' : SimpleGraph V) (b : V → C → ℕ) (x : ℝ)
    (σ σ' : V → C) (h : ∀ w, ¬ P w → σ w = σ' w) :
    gPart P G' b x σ = gPart P G' b x σ' := by
  unfold gPart
  congr 1
  · apply Finset.prod_congr rfl
    intro u _
    rw [h u.val u.prop]
  · apply Finset.prod_congr rfl
    intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨_, he2⟩ := he
    induction e using Sym2.ind with
    | _ u w =>
      have hu : ¬ P u := fun hu => he2 ⟨u, Sym2.mem_mk_left u w, hu⟩
      have hw : ¬ P w := fun hw => he2 ⟨w, Sym2.mem_mk_right u w, hw⟩
      rw [PinningData.edgeFactor_mk, PinningData.edgeFactor_mk, h u hu, h w hw]

theorem gPart_eq (P : V → Prop) (G' : SimpleGraph V) (b₁ b₂ : V → C → ℕ) (x : ℝ)
    (hbc : ∀ w, ¬ P w → b₁ w = b₂ w) (σ : V → C) :
    gPart P G' b₁ x σ = gPart P G' b₂ x σ := by
  unfold gPart
  congr 1
  apply Finset.prod_congr rfl
  intro u _
  rw [hbc u.val u.prop]

theorem edgeFactor_pos {x : ℝ} (hx : 0 < x) (σ : V → C) (e : Sym2 V) :
    0 < PinningData.edgeFactor x σ e := by
  induction e using Sym2.ind with
  | _ u w =>
    rw [PinningData.edgeFactor_mk]
    split_ifs
    · exact hx
    · exact one_pos

theorem hPart_pos (P : V → Prop) (G' : SimpleGraph V) (b : V → C → ℕ) {x : ℝ} (hx : 0 < x)
    (σ : V → C) : 0 < hPart P G' b x σ :=
  mul_pos (Finset.prod_pos fun _ _ => pow_pos hx _)
    (Finset.prod_pos fun e _ => edgeFactor_pos hx σ e)

theorem gPart_pos (P : V → Prop) (G' : SimpleGraph V) (b : V → C → ℕ) {x : ℝ} (hx : 0 < x)
    (σ : V → C) : 0 < gPart P G' b x σ :=
  mul_pos (Finset.prod_pos fun _ _ => pow_pos hx _)
    (Finset.prod_pos fun e _ => edgeFactor_pos hx σ e)

abbrev splitEquiv (P : V → Prop) : (V → C) ≃ ({w // P w} → C) × ({w // ¬ P w} → C) :=
  Equiv.piEquivPiSubtypeProd P (fun _ => C)

theorem sum_split (P : V → Prop) (F : (V → C) → ℝ) :
    ∑ σ, F σ = ∑ α, ∑ β, F ((splitEquiv P).symm (α, β)) := by
  rw [← Fintype.sum_prod_type', ← (splitEquiv P).symm.sum_comp]

theorem outer_split (P : V → Prop) (α : {w // P w} → C) (β : {w // ¬ P w} → C) :
    outer P ((splitEquiv (C := C) P).symm (α, β)) = β := by
  funext w
  simp only [outer, Equiv.piEquivPiSubtypeProd_symm_apply, w.prop, ↓reduceDIte, Subtype.coe_eta]

theorem split_on_P (P : V → Prop) (α : {w // P w} → C) (β β' : {w // ¬ P w} → C) :
    ∀ w, P w → (splitEquiv (C := C) P).symm (α, β) w = (splitEquiv P).symm (α, β') w := by
  intro w hw
  simp only [Equiv.piEquivPiSubtypeProd_symm_apply, hw, ↓reduceDIte]

theorem split_off_P (P : V → Prop) (α α' : {w // P w} → C) (β : {w // ¬ P w} → C) :
    ∀ w, ¬ P w → (splitEquiv (C := C) P).symm (α, β) w = (splitEquiv P).symm (α', β) w := by
  intro w hw
  simp only [Equiv.piEquivPiSubtypeProd_symm_apply, hw, ↓reduceDIte]

theorem marginal_formula (P : V → Prop) (G' : SimpleGraph V) (b : V → C → ℕ) {x : ℝ}
    (hx : 0 < x) (hsep : ∀ u w, G'.Adj u w → (P u ↔ P w)) (ξ : {w // ¬ P w} → C) :
    (marginal (Appendix.Girth.DoobPinning.law (⟨G', b⟩ : PinningData V C) x hx) (outer P)).w ξ =
      gPart P G' b x ((splitEquiv P).symm (fun _ => Classical.arbitrary C, ξ)) /
        ∑ β, gPart P G' b x ((splitEquiv P).symm (fun _ => Classical.arbitrary C, β)) := by
  set α₀ : {w // P w} → C := fun _ => Classical.arbitrary C
  set β₀ : {w // ¬ P w} → C := fun _ => Classical.arbitrary C
  set h' : ({w // P w} → C) → ℝ := fun α => hPart P G' b x ((splitEquiv P).symm (α, β₀))
  set g' : ({w // ¬ P w} → C) → ℝ := fun β => gPart P G' b x ((splitEquiv P).symm (α₀, β))
  have hw : ∀ α β, (⟨G', b⟩ : PinningData V C).weight x ((splitEquiv P).symm (α, β)) =
      h' α * g' β := by
    intro α β
    rw [weight_split P G' b x]
    congr 1
    · exact hPart_congr P G' b x hsep _ _ (split_on_P P α β β₀)
    · exact gPart_congr P G' b x _ _ (split_off_P P α α₀ β)
  have hZ : (⟨G', b⟩ : PinningData V C).partition x = (∑ α, h' α) * ∑ β, g' β := by
    unfold PinningData.partition
    rw [sum_split P]
    simp_rw [hw, Finset.sum_mul_sum]
  have hH : 0 < ∑ α, h' α :=
    Finset.sum_pos (fun α _ => hPart_pos P G' b hx _) Finset.univ_nonempty
  have hG : 0 < ∑ β, g' β :=
    Finset.sum_pos (fun β _ => gPart_pos P G' b hx _) Finset.univ_nonempty
  unfold marginal eventMass
  dsimp only
  rw [sum_split P]
  trans ∑ α, h' α * g' ξ / ((∑ α, h' α) * ∑ β, g' β)
  · apply Finset.sum_congr rfl
    intro α _
    rw [Finset.sum_eq_single ξ]
    · rw [if_pos (outer_split P α ξ)]
      change (⟨G', b⟩ : PinningData V C).weight x _ / (⟨G', b⟩ : PinningData V C).partition x = _
      rw [hw, hZ]
    · intro β _ hβ
      rw [if_neg (by rw [outer_split]; exact hβ)]
    · simp only [Finset.mem_univ, not_true_eq_false, ite_eq_right_iff, IsEmpty.forall_iff]
  · rw [← Finset.sum_div, ← Finset.sum_mul]
    field_simp
    rfl

theorem potts_marginal_eq (P : V → Prop) (G' : SimpleGraph V) (b₁ b₂ : V → C → ℕ) {x : ℝ}
    (hx : 0 < x) (hsep : ∀ u w, G'.Adj u w → (P u ↔ P w))
    (hbc : ∀ w, ¬ P w → b₁ w = b₂ w) :
    marginal (Appendix.Girth.DoobPinning.law (⟨G', b₁⟩ : PinningData V C) x hx) (outer P) =
      marginal (Appendix.Girth.DoobPinning.law (⟨G', b₂⟩ : PinningData V C) x hx) (outer P) := by
  apply FinDist.ext
  funext ξ
  rw [marginal_formula P G' b₁ hx hsep, marginal_formula P G' b₂ hx hsep]
  simp_rw [gPart_eq P G' b₁ b₂ x hbc]

end PottsSplit

section Graph
variable {A : Type*} [Fintype A] (G : SimpleGraph A)

theorem enat_eq_of_bounds {m : ℕ∞} {k : ℕ} (h1 : m ≤ k) (h2 : ((k + 1 : ℕ) : ℕ∞) ≤ m + 1) :
    m = k := by
  induction m using ENat.recTopCoe with
  | top => simp only [top_le_iff, ENat.natCast_ne_top] at h1
  | coe m =>
    norm_cast at h1 h2 ⊢
    omega

theorem walk_first_step {u w : A} (p : G.Walk u w) {k : ℕ} (hp : p.length = k + 1) :
    ∃ y, G.Adj u y ∧ G.edist y w ≤ k := by
  cases p with
  | nil => simp only [SimpleGraph.Walk.length_nil, Nat.right_eq_add, Nat.add_eq_zero_iff,
      one_ne_zero, and_false] at hp
  | cons h q =>
    refine ⟨_, h, ?_⟩
    simp only [SimpleGraph.Walk.length_cons, add_left_inj] at hp
    rw [← hp]
    exact SimpleGraph.edist_le q

theorem sphere_card_le (Δ : ℕ) (hdeg : ∀ z, G.degree z ≤ Δ) (r : A) :
    ∀ k : ℕ, (Finset.univ.filter fun z => G.edist r z = k).card ≤ Δ ^ k := by
  intro k
  induction k with
  | zero =>
    have hs : (Finset.univ.filter fun z => G.edist r z = ((0 : ℕ) : ℕ∞)) ⊆ {r} := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_zero,
        SimpleGraph.edist_eq_zero_iff] at hz
      simp only [hz, Finset.mem_singleton]
    simpa only [CharP.cast_eq_zero, SimpleGraph.edist_eq_zero_iff, pow_zero, ge_iff_le,
        Finset.card_singleton] using Finset.card_le_card hs
  | succ k ih =>
    have hsub : (Finset.univ.filter fun z => G.edist r z = ((k + 1 : ℕ) : ℕ∞)) ⊆
        (Finset.univ.filter fun z => G.edist r z = (k : ℕ∞)).biUnion
          (fun y => G.neighborFinset y) := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hz
      obtain ⟨y, hzy, hy⟩ := walk_first_step G p.reverse (k := k)
        (by rw [SimpleGraph.Walk.length_reverse, hp])
      have hry : G.edist r y = k := by
        apply enat_eq_of_bounds
        · rw [SimpleGraph.edist_comm]; exact hy
        · have ht : G.edist r z ≤ G.edist r y + G.edist y z := SimpleGraph.edist_triangle
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr hzy.symm, hz] at ht
          exact ht
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborFinset]
      exact ⟨y, hry, hzy.symm⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ y ∈ (Finset.univ.filter fun z => G.edist r z = (k : ℕ∞)),
          (G.neighborFinset y).card := Finset.card_biUnion_le
      _ ≤ ∑ y ∈ (Finset.univ.filter fun z => G.edist r z = (k : ℕ∞)), Δ := by
          apply Finset.sum_le_sum
          intro y _
          rw [SimpleGraph.card_neighborFinset_eq_degree]
          exact hdeg y
      _ = (Finset.univ.filter fun z => G.edist r z = (k : ℕ∞)).card * Δ := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Δ ^ k * Δ := Nat.mul_le_mul_right _ ih
      _ = Δ ^ (k + 1) := (pow_succ _ _).symm

theorem geom_le_pow {Δ : ℕ} (hΔ : 2 ≤ Δ) : ∀ R : ℕ, ∑ k ∈ Finset.range R, Δ ^ k ≤ Δ ^ R := by
  intro R
  induction R with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, pow_zero, zero_le]
  | succ R ih =>
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith [Nat.one_le_pow R Δ (by omega)]

theorem ball_card_le (Δ : ℕ) (hΔ : 2 ≤ Δ) (hdeg : ∀ z, G.degree z ≤ Δ) (r : A) (R : ℕ) :
    (Finset.univ.filter fun z => G.edist r z < R).card ≤ Δ ^ R := by
  have hsub : (Finset.univ.filter fun z => G.edist r z < R) ⊆
      (Finset.range R).biUnion (fun k => Finset.univ.filter fun z => G.edist r z = k) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and]
    induction h : G.edist r z using ENat.recTopCoe with
    | top => rw [h] at hz; simp only [not_top_lt] at hz
    | coe m =>
      rw [h] at hz
      exact ⟨m, by exact_mod_cast hz, rfl⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Finset.range R, (Finset.univ.filter fun z => G.edist r z = k).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.range R, Δ ^ k :=
        Finset.sum_le_sum fun k _ => sphere_card_le G Δ hdeg r k
    _ ≤ Δ ^ R := geom_le_pow hΔ R

end Graph

section Numeric

def Lf (n : ℕ) : ℝ := if n = 0 then 0 else 1 + Real.log n

def Fb (Δ R : ℕ) (ε : ℝ) (n : ℕ) : ℝ := (Δ : ℝ) ^ R * (1 + 2 * ε * Lf n)

theorem Lf_nonneg (n : ℕ) : 0 ≤ Lf n := by
  unfold Lf
  split_ifs with h
  · exact le_rfl
  · have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have := Real.log_nonneg this
    linarith

theorem Lf_mono {m n : ℕ} (h : m ≤ n) : Lf m ≤ Lf n := by
  by_cases hm : m = 0
  · rw [hm]; unfold Lf; simp only [if_true]; exact Lf_nonneg n
  · have hn : n ≠ 0 := by omega
    unfold Lf
    rw [if_neg hm, if_neg hn]
    have hm1 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    have := Real.log_le_log hm1 (by exact_mod_cast h : (m : ℝ) ≤ n)
    linarith

theorem Lf_step {n : ℕ} (hn : 1 ≤ n) : Lf (n - 1) + 1 / n ≤ Lf n := by
  rcases eq_or_lt_of_le hn with h | h
  · subst h; simp only [Lf, tsub_self, ↓reduceIte, Nat.cast_one, ne_eq, one_ne_zero,
      not_false_eq_true, div_self, zero_add, Real.log_one, add_zero, Std.le_refl]
  · have hn0 : n ≠ 0 := by omega
    have hn1 : n - 1 ≠ 0 := by omega
    unfold Lf
    rw [if_neg hn0, if_neg hn1]
    have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn]; simp only [Nat.cast_one]
    rw [hc]
    have hpos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast h
      linarith
    have hnpos : (0 : ℝ) < n := by linarith
    have hkey := Real.one_sub_inv_le_log_of_pos (x := (n : ℝ) / ((n : ℝ) - 1))
      (div_pos hnpos hpos)
    rw [Real.log_div hnpos.ne' hpos.ne', inv_div] at hkey
    have h1 : 1 - ((n : ℝ) - 1) / n = 1 / n := by field_simp; ring
    rw [h1] at hkey
    linarith

theorem Fb_mono {Δ R : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {m n : ℕ} (h : m ≤ n) :
    Fb Δ R ε m ≤ Fb Δ R ε n := by
  unfold Fb
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have := Lf_mono h
  nlinarith

theorem Fb_zero (Δ R : ℕ) (ε : ℝ) : Fb Δ R ε 0 = (Δ : ℝ) ^ R := by
  simp only [Fb, Lf, ↓reduceIte, mul_zero, add_zero, mul_one]

theorem Fb_step {Δ R : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ} (hn : 1 ≤ n) :
    Fb Δ R ε (n - 1) + 2 * (Δ : ℝ) ^ R * (ε / n) ≤ Fb Δ R ε n := by
  unfold Fb
  have := Lf_step hn
  have hΔ : (0 : ℝ) ≤ (Δ : ℝ) ^ R := by positivity
  have h2 : 2 * (Δ : ℝ) ^ R * (ε / n) = (Δ : ℝ) ^ R * (2 * ε * (1 / n)) := by ring
  rw [h2, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hΔ
  nlinarith

theorem Fb_top {Δ R : ℕ} {ε : ℝ} (hΔ : 3 ≤ Δ) (hR : 2 ≤ R) (hε0 : 0 < ε)
    (hε : ε ≤ 1 / (8 * R * Real.log Δ)) :
    Fb Δ R ε (Δ ^ R) + 1 ≤ 2 * (Δ : ℝ) ^ R := by
  have hΔ1 : (3 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hlog : 2 / 3 ≤ Real.log Δ := by
    have h := Real.one_sub_inv_le_log_of_pos (x := (Δ : ℝ)) (by linarith)
    have : (Δ : ℝ)⁻¹ ≤ 1 / 3 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hΔ1
    linarith
  have hR1 : (2 : ℝ) ≤ R := by exact_mod_cast hR
  set t := (R : ℝ) * Real.log Δ with ht
  have ht2 : 4 / 3 ≤ t := by nlinarith
  have hε' : 8 * t * ε ≤ 1 := by
    have h8 : 0 < 8 * (R : ℝ) * Real.log Δ := by positivity
    rw [le_div_iff₀ h8] at hε
    linarith
  have hL : Lf (Δ ^ R) = 1 + t := by
    have hne : Δ ^ R ≠ 0 := pow_ne_zero _ (by omega)
    unfold Lf
    rw [if_neg hne]
    push_cast
    rw [Real.log_pow]
  have hbig : (9 : ℝ) ≤ (Δ : ℝ) ^ R := by
    have : (3 : ℝ) ^ 2 ≤ (Δ : ℝ) ^ R :=
      (pow_le_pow_left₀ (by norm_num) hΔ1 2).trans
        (pow_le_pow_right₀ (by linarith) hR)
    linarith
  unfold Fb
  rw [hL]
  have hε1 : ε ≤ 3 / 32 := by nlinarith
  have hkey : 2 * ε * (1 + t) ≤ 7 / 16 := by linarith
  linarith [mul_le_mul_of_nonneg_left hkey (by linarith : (0 : ℝ) ≤ (Δ : ℝ) ^ R)]

end Numeric

section NormalForm
variable {A : Type u} [Fintype A] {C : Type v} [Fintype C]

theorem restrict_congr (J : PinningData A C) {W : Type u} (g₁ g₂ : W ↪ A)
    (q₁ q₂ : A → Option C) (hg : ∀ w, g₁ w = g₂ w) (hq : ∀ z, q₁ z = q₂ z) :
    restrictPinningData J g₁ q₁ = restrictPinningData J g₂ q₂ := by
  have h1 : g₁ = g₂ := Function.Embedding.ext hg
  have h2 : q₁ = q₂ := funext hq
  subst h1; subst h2; rfl

theorem composePinning_none_eq {W : Type u} (g : W ↪ A) (q : A → Option C)
    (hq : ∀ w, q (g w) = none) : composePinning g q (fun _ => none) = q := by
  funext z
  by_cases hz : z ∈ Set.range g
  · obtain ⟨w, rfl⟩ := hz
    rw [composePinning_apply, hq]
  · exact composePinning_of_not_mem_range g q _ z hz

theorem optionChild_normal (J : PinningData A C) {W : Type u} [Fintype W] (f : Option W ↪ A)
    (p : A → Option C) (hp : ∀ w, p (f w) = none) (a : C) :
    optionChildData (restrictPinningData J f p) a =
      restrictPinningData J (someEmbedding.trans f) (Function.update p (f none) (some a)) := by
  rw [optionChildData_eq_restrictPinningData, restrictPinningData_restrict J f p _ _ hp]
  apply restrict_congr
  · intro w; rfl
  · intro z
    by_cases hz : z ∈ Set.range f
    · obtain ⟨w, rfl⟩ := hz
      rw [composePinning_apply]
      cases w with
      | none => simp only [rootOnlyPinning, Option.elim'_none, Function.update_self]
      | some o =>
        have hne : f (some o) ≠ f none := fun h => by simpa only [reduceCtorEq] using f.injective h
        rw [Function.update_of_ne hne, hp]
        rfl
    · rw [composePinning_of_not_mem_range f p _ z hz]
      have hne : z ≠ f none := fun h => hz ⟨none, h.symm⟩
      rw [Function.update_of_ne hne]

theorem childData_normal (J : PinningData A C) {W : Type u} [Fintype W] [DecidableEq W]
    (g : W ↪ A) (q : A → Option C) (hq : ∀ w, q (g w) = none) (w₀ : W) (c : C) :
    DoobPinning.childData (restrictPinningData J g q) w₀ c =
      restrictPinningData J ((Function.Embedding.subtype _).trans g)
        (Function.update q (g w₀) (some c)) := by
  unfold DoobPinning.childData DoobPinning.rootData
  rw [relabelData_eq_restrictPinningData, restrictPinningData_restrict J g q _ _ hq,
    composePinning_none_eq g q hq]
  rw [optionChild_normal J _ q (fun w => hq _) c]
  apply restrict_congr
  · intro u
    simp only [someEmbedding, DoobPinning.rootIndex, ne_eq, Equiv.symm_symm,
        Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, Equiv.optionSubtypeNe_apply,
        Option.casesOn'_some, Function.Embedding.subtype_apply]
  · intro z
    simp only [DoobPinning.rootIndex, ne_eq, Equiv.symm_symm, Function.Embedding.trans_apply,
        Function.Embedding.coeFn_mk, Equiv.optionSubtypeNe_apply, Option.casesOn'_none]

end NormalForm

section Sub
variable {A : Type u} [Fintype A] {C : Type v} [Fintype C]
variable {W : Type u} [Fintype W] [DecidableEq W]

def f₁ (f : Option W ↪ A) (w₀ : W) : Option (DoobPinning.Remaining w₀) ↪ A :=
  (Function.Embedding.optionMap (Function.Embedding.subtype _)).trans f

def e₂ (w₀ : W) : Option (DoobPinning.Remaining w₀) ↪ Option W :=
  (DoobPinning.rootIndex w₀).symm.toEmbedding.trans someEmbedding

def f₂ (f : Option W ↪ A) (w₀ : W) : Option (DoobPinning.Remaining w₀) ↪ A :=
  (e₂ w₀).trans f

@[simp] theorem f₁_none (f : Option W ↪ A) (w₀ : W) : f₁ f w₀ none = f none := rfl
@[simp] theorem f₁_some (f : Option W ↪ A) (w₀ : W) (u : DoobPinning.Remaining w₀) :
    f₁ f w₀ (some u) = f (some u.val) := rfl
@[simp] theorem f₂_none (f : Option W ↪ A) (w₀ : W) : f₂ f w₀ none = f (some w₀) := by
  simp only [f₂, e₂, DoobPinning.rootIndex, ne_eq, Equiv.symm_symm, someEmbedding,
      Function.Embedding.mk_trans_mk, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
      Function.comp_apply, Equiv.optionSubtypeNe_apply, Option.casesOn'_none]
@[simp] theorem f₂_some (f : Option W ↪ A) (w₀ : W) (u : DoobPinning.Remaining w₀) :
    f₂ f w₀ (some u) = f (some u.val) := by
  simp only [f₂, e₂, DoobPinning.rootIndex, ne_eq, Equiv.symm_symm, someEmbedding,
      Function.Embedding.mk_trans_mk, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
      Function.comp_apply, Equiv.optionSubtypeNe_apply, Option.casesOn'_some]

theorem range_f₁ (f : Option W ↪ A) (w₀ : W) (z : A) :
    z ∈ Set.range (f₁ f w₀) ↔ z ∈ Set.range f ∧ z ≠ f (some w₀) := by
  constructor
  · rintro ⟨y, rfl⟩
    cases y with
    | none => exact ⟨⟨none, rfl⟩, fun h => by simpa only [ne_eq, Function.Embedding.optionMap_apply,
        Function.Embedding.coe_subtype, Option.map_none, reduceCtorEq] using f.injective h⟩
    | some u =>
      refine ⟨⟨some u.val, rfl⟩, fun h => u.prop ?_⟩
      simpa only [ne_eq, Function.Embedding.optionMap_apply, Function.Embedding.coe_subtype,
          Option.map_some, Option.some.injEq] using f.injective h
  · rintro ⟨⟨y, rfl⟩, hne⟩
    cases y with
    | none => exact ⟨none, rfl⟩
    | some w =>
      have hw : w ≠ w₀ := fun h => hne (by rw [h])
      exact ⟨some ⟨w, hw⟩, rfl⟩

theorem range_f₂ (f : Option W ↪ A) (w₀ : W) (z : A) :
    z ∈ Set.range (f₂ f w₀) ↔ z ∈ Set.range f ∧ z ≠ f none := by
  constructor
  · rintro ⟨y, rfl⟩
    cases y with
    | none =>
      rw [f₂_none]
      exact ⟨⟨some w₀, rfl⟩, fun h => by simpa only [reduceCtorEq] using f.injective h⟩
    | some u =>
      rw [f₂_some]
      exact ⟨⟨some u.val, rfl⟩, fun h => by simpa only [ne_eq, reduceCtorEq] using f.injective h⟩
  · rintro ⟨⟨y, rfl⟩, hne⟩
    cases y with
    | none => exact absurd rfl hne
    | some w =>
      by_cases hw : w = w₀
      · subst hw; exact ⟨none, f₂_none f w⟩
      · exact ⟨some ⟨w, hw⟩, f₂_some f w₀ ⟨w, hw⟩⟩

theorem hp_update {W' : Type u} (f' : Option W' ↪ A) (f : Option W ↪ A) (p : A → Option C)
    (hp : ∀ z, p z = none ↔ z ∈ Set.range f) (z₀ : A)
    (hr : ∀ z, z ∈ Set.range f' ↔ z ∈ Set.range f ∧ z ≠ z₀) (c : C) :
    ∀ z, Function.update p z₀ (some c) z = none ↔ z ∈ Set.range f' := by
  intro z
  rw [hr]
  by_cases hz : z = z₀
  · subst hz; simp only [Function.update_self, reduceCtorEq, Set.mem_range, ne_eq,
      not_true_eq_false, and_false]
  · rw [Function.update_of_ne hz, hp]
    exact ⟨fun h => ⟨h, hz⟩, fun h => h.1⟩

theorem hp_f₁ (f : Option W ↪ A) (p : A → Option C) (hp : ∀ z, p z = none ↔ z ∈ Set.range f)
    (w₀ : W) (c : C) :
    ∀ z, Function.update p (f (some w₀)) (some c) z = none ↔ z ∈ Set.range (f₁ f w₀) :=
  hp_update _ f p hp _ (range_f₁ f w₀) c

theorem hp_f₂ (f : Option W ↪ A) (p : A → Option C) (hp : ∀ z, p z = none ↔ z ∈ Set.range f)
    (w₀ : W) (a : C) :
    ∀ z, Function.update p (f none) (some a) z = none ↔ z ∈ Set.range (f₂ f w₀) :=
  hp_update _ f p hp _ (range_f₂ f w₀) a

theorem Q1 (J : PinningData A C) (f : Option W ↪ A) (p : A → Option C)
    (hp : ∀ z, p z = none ↔ z ∈ Set.range f) (w₀ : W) (a c : C) :
    DoobPinning.childData (optionChildData (restrictPinningData J f p) a) w₀ c =
      optionChildData (restrictPinningData J (f₁ f w₀)
        (Function.update p (f (some w₀)) (some c))) a := by
  have hp0 : ∀ w, p (f w) = none := fun w => (hp _).mpr ⟨w, rfl⟩
  rw [optionChild_normal J f p hp0 a]
  rw [childData_normal J _ _ (fun w => by
    have hne : (someEmbedding.trans f) w ≠ f none := fun h => by
      simpa only [someEmbedding, Function.Embedding.coeFn_mk, reduceCtorEq] using f.injective h
    rw [Function.update_of_ne hne]; exact hp0 _) w₀ c]
  rw [optionChild_normal J (f₁ f w₀) _ (fun w => ((hp_f₁ f p hp w₀ c) _).mpr ⟨w, rfl⟩) a]
  apply restrict_congr
  · intro u; rfl
  · intro z
    have hne : f none ≠ f (some w₀) := fun h => by simpa only [reduceCtorEq] using f.injective h
    change Function.update (Function.update p (f none) (some a)) (f (some w₀)) (some c) z =
      Function.update (Function.update p (f (some w₀)) (some c)) (f none) (some a) z
    rw [Function.update_comm hne]

theorem Q2 (J : PinningData A C) (f : Option W ↪ A) (p : A → Option C)
    (hp : ∀ z, p z = none ↔ z ∈ Set.range f) (w₀ : W) (a c : C) :
    DoobPinning.childData (optionChildData (restrictPinningData J f p) a) w₀ c =
      optionChildData (restrictPinningData J (f₂ f w₀)
        (Function.update p (f none) (some a))) c := by
  have hp0 : ∀ w, p (f w) = none := fun w => (hp _).mpr ⟨w, rfl⟩
  rw [optionChild_normal J f p hp0 a]
  rw [childData_normal J _ _ (fun w => by
    have hne : (someEmbedding.trans f) w ≠ f none := fun h => by
      simpa only [someEmbedding, Function.Embedding.coeFn_mk, reduceCtorEq] using f.injective h
    rw [Function.update_of_ne hne]; exact hp0 _) w₀ c]
  rw [optionChild_normal J (f₂ f w₀) _ (fun w => ((hp_f₂ f p hp w₀ a) _).mpr ⟨w, rfl⟩) c]
  apply restrict_congr
  · intro u
    change f (some u.val) = f₂ f w₀ (some u)
    rw [f₂_some]
  · intro z
    rw [f₂_none]
    rfl

end Sub

section Extend
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [Nonempty C]

theorem ham_eq_sum (σ τ : V → C) : ham σ τ = ∑ u, if σ u = τ u then (0 : ℝ) else 1 := by
  unfold ham hamCard
  rw [Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro u _
  split_ifs <;> simp_all

theorem ham_extend (w₀ : V) (c c' : C) (σ τ : DoobPinning.Remaining w₀ → C) :
    ham (DoobPinning.extendColouring w₀ c σ) (DoobPinning.extendColouring w₀ c' τ) =
      ham σ τ + (if c = c' then 0 else 1) := by
  rw [ham_eq_sum, ham_eq_sum, Fintype.sum_eq_add_sum_subtype_ne _ w₀]
  simp only [DoobPinning.extendColouring_root, DoobPinning.extendColouring_remaining]
  rw [add_comm]

theorem W_given_le (w₀ : V) (c c' : C) (μ ν : FinDist (DoobPinning.Remaining w₀ → C)) :
    W ham (mapLaw μ (DoobPinning.extendColouring w₀ c))
      (mapLaw ν (DoobPinning.extendColouring w₀ c')) ≤
      W ham μ ν + (if c = c' then 0 else 1) := by
  refine (W_mapLaw_le _ _ ham ham_nonneg).trans ?_
  have he : (fun σ τ => ham (DoobPinning.extendColouring w₀ c σ)
      (DoobPinning.extendColouring w₀ c' τ)) =
      fun σ τ => ham σ τ + (if c = c' then (0 : ℝ) else 1) := by
    funext σ τ; exact ham_extend w₀ c c' σ τ
  rw [he]
  exact W_add_const_le ham ham_nonneg _ (by split_ifs <;> norm_num) μ ν

end Extend

section Breadth
variable {A : Type u} [Fintype A]

def breadth (G : SimpleGraph A) (R : ℕ) {W : Type u} [Fintype W] (f : Option W ↪ A) : ℕ :=
  (Finset.univ.filter fun w : W => G.edist (f none) (f (some w)) = R).card

theorem card_filter_comp_le {W : Type*} [Fintype W] (g : W → A) (hg : Function.Injective g)
    (P : A → Prop) :
    (Finset.univ.filter fun w => P (g w)).card ≤ (Finset.univ.filter P).card := by
  apply Finset.card_le_card_of_injOn g
  · intro w hw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
    exact hw
  · exact hg.injOn

end Breadth

section Instances

theorem partition_pos' {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [Nonempty C]
    (dC : DecidableEq C) (I : PinningData V C) {x : ℝ} (hx : 0 < x) :
    0 < @PinningData.partition V C _ _ _ dC I x :=
  @PinningData.partition_pos_of_parameter_pos V C _ _ _ dC I _ x hx

theorem law_eq_gibbs {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]
    [Nonempty C] (iC dC : DecidableEq C) (I : PinningData V C) (x : ℝ) (hx : 0 < x) (h0 : 0 ≤ x)
    (hZ : 0 < @PinningData.partition V C _ _ _ dC I x) :
    @DoobPinning.law V C _ _ _ iC _ I x hx = @PinningData.gibbs V C _ _ _ dC I x h0 hZ := by
  have h : iC = dC := Subsingleton.elim _ _
  subst h
  rfl

end Instances

section Main
variable {C : Type v} [Fintype C] [DecidableEq C] [Nonempty C]
variable {A : Type u} [Fintype A]

theorem degree_le_of_degreeBound (J : PinningData A C) {Δ : ℕ} (h : J.DegreeBound Δ) (z : A) :
    J.graph.degree z ≤ Δ := by
  have := h z
  unfold PinningData.constraintDegree at this
  omega

theorem breadth_le (J : PinningData A C) {Δ : ℕ} (hd : J.DegreeBound Δ) (R : ℕ)
    {W : Type u} [Fintype W] (f : Option W ↪ A) : breadth J.graph R f ≤ Δ ^ R :=
  (card_filter_comp_le (fun w => f (some w)) (fun _ _ h => by simpa only [Option.some.injEq] using f.injective h)
    (fun z => J.graph.edist (f none) z = R)).trans
    (sphere_card_le J.graph Δ (degree_le_of_degreeBound J hd) (f none) R)

theorem breadth_f₁_le (G : SimpleGraph A) (R : ℕ) {W : Type u} [Fintype W] [DecidableEq W]
    (f : Option W ↪ A) (w₀ : W) (hw₀ : G.edist (f none) (f (some w₀)) = R) :
    breadth G R (f₁ f w₀) ≤ breadth G R f - 1 := by
  unfold breadth
  have hmem : w₀ ∈ (Finset.univ.filter fun w : W => G.edist (f none) (f (some w)) = R) := by
    simp only [Finset.mem_filter, Finset.mem_univ, hw₀, and_self]
  rw [← Finset.card_erase_of_mem hmem]
  apply Finset.card_le_card_of_injOn (fun u => u.val)
  · intro u hu
    rw [Finset.mem_coe, Finset.mem_filter] at hu
    rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter]
    exact ⟨u.prop, Finset.mem_univ _, by simpa only [ne_eq, f₁_none, f₁_some] using hu.2⟩
  · intro u _ u' _ h
    exact Subtype.ext h

theorem lt_step (G : SimpleGraph A) {r y z : A} {R : ℕ} (hy : G.edist r y < R)
    (hadj : G.Adj y z) (hz : G.edist r z ≠ R) : G.edist r z < R := by
  have h1 : G.edist r z ≤ G.edist r y + 1 := by
    have := SimpleGraph.edist_triangle (G := G) (u := r) (v := y) (w := z)
    rwa [SimpleGraph.edist_eq_one_iff_adj.mpr hadj] at this
  have h2 : G.edist r y + 1 ≤ R := Order.add_one_le_of_lt hy
  exact lt_of_le_of_ne (h1.trans h2) hz

theorem separated_case (J : PinningData A C) {Δ R : ℕ} (hΔ : 2 ≤ Δ) (hR : 2 ≤ R)
    (hdeg : ∀ z, J.graph.degree z ≤ Δ) {x : ℝ} (hx : 0 < x) {W : Type u} [Fintype W]
    (f : Option W ↪ A) (p : A → Option C) (hℓ : breadth J.graph R f = 0) (a b : C) :
    FinDist.W ham (DoobPinning.law (optionChildData (restrictPinningData J f p) a) x hx)
      (DoobPinning.law (optionChildData (restrictPinningData J f p) b) x hx) ≤ (Δ : ℝ) ^ R := by
  have hno : ∀ w, J.graph.edist (f none) (f (some w)) ≠ R := by
    intro w hw
    have hmem : w ∈ (Finset.univ.filter fun w : W => J.graph.edist (f none) (f (some w)) = R) := by
      simp only [Finset.mem_filter, Finset.mem_univ, hw, and_self]
    unfold breadth at hℓ
    rw [Finset.card_eq_zero] at hℓ
    rw [hℓ] at hmem
    simp only [Finset.notMem_empty] at hmem
  let P : W → Prop := fun w => J.graph.edist (f none) (f (some w)) < R
  let I := restrictPinningData J f p
  have hsep : ∀ u w, (optionMiddleData I).graph.Adj u w → (P u ↔ P w) := by
    intro u w huw
    have hadj : J.graph.Adj (f (some u)) (f (some w)) := huw
    exact ⟨fun hu => lt_step J.graph hu hadj (hno w), fun hw => lt_step J.graph hw hadj.symm (hno u)⟩
  have hbc : ∀ w, ¬ P w → (optionChildData I a).boundaryCount w =
      (optionChildData I b).boundaryCount w := by
    intro w hw
    have hna : ¬ I.graph.Adj none (some w) := by
      intro hmem
      have hadj : J.graph.Adj (f none) (f (some w)) := hmem
      apply hw
      show J.graph.edist (f none) (f (some w)) < R
      rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
      exact_mod_cast (by omega : 1 < R)
    funext c
    rw [optionChildData_count, optionChildData_count]
    simp only [hna, false_and, ↓reduceIte, add_zero]
  have hm := potts_marginal_eq P (optionChildData I a).graph _ _ hx hsep hbc
  have hW := W_ham_le_of_common_marginal P _ _ hm
  refine le_trans hW ?_
  rw [Fintype.card_subtype]
  have hc := (card_filter_comp_le (fun w => f (some w)) (fun _ _ h => by simpa only [Option.some.injEq] using f.injective h)
    (fun z => J.graph.edist (f none) z < R)).trans (ball_card_le J.graph Δ hΔ hdeg (f none) R)
  exact_mod_cast hc

theorem recursion_case {Δ g R : ℕ} {x ε : ℝ} (hΔ : 3 ≤ Δ) (hR : 2 ≤ R) (hx : 0 < x)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / (8 * R * Real.log Δ))
    (hS : ZeroFreeness.Appendix.CLMM.FixedAmbientSphereDecay.{u,v} C Δ g R x ε)
    (J : PinningData A C) (hJd : J.DegreeBound Δ) (hJg : (g : ℕ∞) ≤ J.graph.egirth)
    {W : Type u} [Fintype W] (f : Option W ↪ A) (p : A → Option C)
    (hp : ∀ z, p z = none ↔ z ∈ Set.range f) (hℓ : breadth J.graph R f ≠ 0)
    (IH : ∀ (W' : Type u) [Fintype W'], Fintype.card W' < Fintype.card W →
      ∀ (f' : Option W' ↪ A) (p' : A → Option C), (∀ z, p' z = none ↔ z ∈ Set.range f') →
      ∀ a b : C,
        FinDist.W ham (DoobPinning.law (optionChildData (restrictPinningData J f' p') a) x hx)
          (DoobPinning.law (optionChildData (restrictPinningData J f' p') b) x hx) ≤
          Fb Δ R ε (breadth J.graph R f'))
    (a b : C) :
    FinDist.W ham (DoobPinning.law (optionChildData (restrictPinningData J f p) a) x hx)
      (DoobPinning.law (optionChildData (restrictPinningData J f p) b) x hx) ≤
      Fb Δ R ε (breadth J.graph R f) := by
  let S := Finset.univ.filter fun w : W => J.graph.edist (f none) (f (some w)) = R
  have hSne : S.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hℓ)
  let TV : W → ℝ := fun w => (1 / 2 : ℝ) * ∑ c,
    |ZeroFreeness.Appendix.CLMM.singleSiteMass (DoobPinning.law (optionChildData (restrictPinningData J f p) a) x hx) w c -
      ZeroFreeness.Appendix.CLMM.singleSiteMass (DoobPinning.law (optionChildData (restrictPinningData J f p) b) x hx) w c|
  obtain ⟨w₀, hw₀S, hmin⟩ := S.exists_min_image TV hSne
  have hw₀ : J.graph.edist (f none) (f (some w₀)) = R := (Finset.mem_filter.mp hw₀S).2
  have hinf : ZeroFreeness.Appendix.CLMM.ambientSphereInfluence J.graph f R
      (DoobPinning.law (optionChildData (restrictPinningData J f p) a) x hx)
      (DoobPinning.law (optionChildData (restrictPinningData J f p) b) x hx) ≤ ε := by
    have h := hS J hJd hJg f p hp a b hx.le (partition_pos' _ _ hx) (partition_pos' _ _ hx)
    convert h using 2 <;> exact law_eq_gibbs (V := W) (C := C) _ _ _ _ _ _ _
  have hsum : ZeroFreeness.Appendix.CLMM.ambientSphereInfluence J.graph f R
      (DoobPinning.law (optionChildData (restrictPinningData J f p) a) x hx)
      (DoobPinning.law (optionChildData (restrictPinningData J f p) b) x hx) = ∑ w ∈ S, TV w := by
    unfold ZeroFreeness.Appendix.CLMM.ambientSphereInfluence
    rw [Finset.sum_filter]
  have hℓpos : (0 : ℝ) < breadth J.graph R f := by exact_mod_cast Nat.pos_of_ne_zero hℓ
  have hTV : TV w₀ ≤ ε / breadth J.graph R f := by
    have h1 : S.card • TV w₀ ≤ ∑ w ∈ S, TV w := Finset.card_nsmul_le_sum S TV (TV w₀) hmin
    rw [nsmul_eq_mul] at h1
    rw [le_div_iff₀ hℓpos, mul_comm]
    have : (S.card : ℝ) = breadth J.graph R f := rfl
    rw [this] at h1
    linarith
  have hcard : Fintype.card (DoobPinning.Remaining w₀) < Fintype.card W :=
    DoobPinning.remaining_card_lt w₀
  have hFtop := Fb_top hΔ hR hε0 hε
  have hB : 0 < Fb Δ R ε (Δ ^ R) + 1 := by
    have : 0 ≤ Fb Δ R ε (Δ ^ R) := by
      unfold Fb; have := Lf_nonneg (Δ ^ R); positivity
    linarith
  have hsplit := W_le_split ham ham_nonneg
    (DoobPinning.law (optionChildData (restrictPinningData J f p) a) x hx)
    (DoobPinning.law (optionChildData (restrictPinningData J f p) b) x hx) (fun σ => σ w₀)
    (Fb Δ R ε (breadth J.graph R f - 1)) (Fb Δ R ε (Δ ^ R) + 1) hB ?_ ?_
  · have hTV' : (∑ c, |(marginal (DoobPinning.law (optionChildData (restrictPinningData J f p) a)
        x hx) (fun σ => σ w₀)).w c - (marginal (DoobPinning.law
        (optionChildData (restrictPinningData J f p) b) x hx) (fun σ => σ w₀)).w c|) / 2 =
        TV w₀ := by
      simp only [TV, one_div]
      rw [div_eq_inv_mul]
      rfl
    rw [hTV'] at hsplit
    have hstep := Fb_step (Δ := Δ) (R := R) hε0.le (Nat.one_le_iff_ne_zero.mpr hℓ)
    have hε' : 0 ≤ ε / breadth J.graph R f := div_nonneg hε0.le hℓpos.le
    calc _ ≤ _ := hsplit
      _ ≤ Fb Δ R ε (breadth J.graph R f - 1) +
          (Fb Δ R ε (Δ ^ R) + 1) * (ε / breadth J.graph R f) := by gcongr
      _ ≤ Fb Δ R ε (breadth J.graph R f - 1) +
          2 * (Δ : ℝ) ^ R * (ε / breadth J.graph R f) := by gcongr
      _ ≤ _ := hstep
  · intro c
    show FinDist.W ham (Doob.given (DoobPinning.law (optionChildData (restrictPinningData J f p) a)
      x hx) (fun σ => σ w₀) c) (Doob.given (DoobPinning.law
      (optionChildData (restrictPinningData J f p) b) x hx) (fun σ => σ w₀) c) ≤ _
    rw [DoobPinning.given_eq_child _ w₀ c x hx, DoobPinning.given_eq_child _ w₀ c x hx]
    refine (W_given_le w₀ c c _ _).trans ?_
    rw [if_pos rfl, add_zero, Q1 J f p hp w₀ a c, Q1 J f p hp w₀ b c]
    convert (IH _ hcard (f₁ f w₀) _ (hp_f₁ f p hp w₀ c) a b).trans
      (Fb_mono hε0.le (breadth_f₁_le J.graph R f w₀ hw₀)) using 3
  · intro c c' hcc'
    show FinDist.W ham (Doob.given (DoobPinning.law (optionChildData (restrictPinningData J f p) a)
      x hx) (fun σ => σ w₀) c) (Doob.given (DoobPinning.law
      (optionChildData (restrictPinningData J f p) b) x hx) (fun σ => σ w₀) c') ≤ _
    rw [DoobPinning.given_eq_child _ w₀ c x hx, DoobPinning.given_eq_child _ w₀ c' x hx]
    refine (W_given_le w₀ c c' _ _).trans ?_
    rw [if_neg hcc']
    have h1 : FinDist.W ham
        (DoobPinning.law (DoobPinning.childData
          (optionChildData (restrictPinningData J f p) a) w₀ c) x hx)
        (DoobPinning.law (DoobPinning.childData
          (optionChildData (restrictPinningData J f p) a) w₀ c') x hx) ≤ Fb Δ R ε (Δ ^ R) := by
      rw [Q2 J f p hp w₀ a c, Q2 J f p hp w₀ a c']
      convert (IH _ hcard (f₂ f w₀) _ (hp_f₂ f p hp w₀ a) c c').trans
        (Fb_mono hε0.le (breadth_le J hJd R _)) using 3
      rfl
    have h2 : FinDist.W ham
        (DoobPinning.law (DoobPinning.childData
          (optionChildData (restrictPinningData J f p) a) w₀ c') x hx)
        (DoobPinning.law (DoobPinning.childData
          (optionChildData (restrictPinningData J f p) b) w₀ c') x hx) ≤
          Fb Δ R ε (breadth J.graph R f - 1) := by
      rw [Q1 J f p hp w₀ a c', Q1 J f p hp w₀ b c']
      convert (IH _ hcard (f₁ f w₀) _ (hp_f₁ f p hp w₀ c') a b).trans
        (Fb_mono hε0.le (breadth_f₁_le J.graph R f w₀ hw₀)) using 3
      rfl
    have h3 := W_triangle ham_nonneg ham_nonneg ham_nonneg ham_triangle
      (DoobPinning.law (DoobPinning.childData
        (optionChildData (restrictPinningData J f p) a) w₀ c) x hx)
      (DoobPinning.law (DoobPinning.childData
        (optionChildData (restrictPinningData J f p) a) w₀ c') x hx)
      (DoobPinning.law (DoobPinning.childData
        (optionChildData (restrictPinningData J f p) b) w₀ c') x hx)
    linarith

theorem main_bound {Δ g R : ℕ} {x ε : ℝ} (hΔ : 3 ≤ Δ) (hR : 2 ≤ R) (hx : 0 < x)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / (8 * R * Real.log Δ))
    (hS : ZeroFreeness.Appendix.CLMM.FixedAmbientSphereDecay.{u,v} C Δ g R x ε)
    (J : PinningData A C) (hJd : J.DegreeBound Δ) (hJg : (g : ℕ∞) ≤ J.graph.egirth) :
    ∀ (n : ℕ) (W : Type u) [Fintype W], Fintype.card W = n →
      ∀ (f : Option W ↪ A) (p : A → Option C), (∀ z, p z = none ↔ z ∈ Set.range f) →
      ∀ a b : C,
        FinDist.W ham (DoobPinning.law (optionChildData (restrictPinningData J f p) a) x hx)
          (DoobPinning.law (optionChildData (restrictPinningData J f p) b) x hx) ≤
          Fb Δ R ε (breadth J.graph R f) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W _ hn f p hp a b
    by_cases hℓ : breadth J.graph R f = 0
    · rw [hℓ, Fb_zero]
      exact separated_case J (by omega) hR (degree_le_of_degreeBound J hJd) hx f p hℓ a b
    · apply recursion_case hΔ hR hx hε0 hε hS J hJd hJg f p hp hℓ _ a b
      intro W' _ hlt f' p' hp' a' b'
      exact ih _ (hn ▸ hlt) W' rfl f' p' hp' a' b'

end Main

theorem sphere_to_coupling (C : Type v) [Fintype C] [DecidableEq C] [Nonempty C] :
    ∀ (Δ g R : ℕ) (x ε : ℝ), 3 ≤ Δ → 2 ≤ R →
    ∀ (hx : 0 < x), x ≤ 1 → 0 < ε → ε ≤ 1 / (8 * R * Real.log Δ) →
    FixedAmbientSphereDecay.{u,v} C Δ g R x ε →
    ∀ {O : Type u} [Fintype O] (I : PinningData (Option O) C),
      I.DegreeBound Δ → (g : ℕ∞) ≤ I.graph.egirth → ∀ (a b : C)
      (ha : 0 < (optionChildData I a).partition x)
      (hb : 0 < (optionChildData I b).partition x),
      W ham ((optionChildData I a).gibbs x hx.le ha)
        ((optionChildData I b).gibbs x hx.le hb) ≤ 2 * (Δ : ℝ) ^ R := by
  intro Δ g R x ε hΔ hR hx _hx1 hε0 hε hS O _ I hId hIg a b ha hb
  have hmain := main_bound hΔ hR hx hε0 hε hS I hId hIg _ O rfl
    (Function.Embedding.refl (Option O)) (fun _ => none)
    (fun z => ⟨fun _ => ⟨z, rfl⟩, fun _ => rfl⟩) a b
  rw [restrictPinningData_id] at hmain
  have h2 := Fb_mono (Δ := Δ) (R := R) hε0.le
    (breadth_le I hId R (Function.Embedding.refl (Option O)))
  have h3 := Fb_top hΔ hR hε0 hε
  have h4 : FinDist.W ham (DoobPinning.law (optionChildData I a) x hx)
      (DoobPinning.law (optionChildData I b) x hx) ≤ 2 * (Δ : ℝ) ^ R := by linarith
  convert h4 using 2 <;> exact (law_eq_gibbs _ _ _ _ _ _ _).symm

end
end ZeroFreeness.Appendix.CLMM.Lemma513

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CLMM
open scoped BigOperators
open PottsCI PottsCI.FinDist ZeroFreeness.Potts Filter Set
open ZeroFreeness.Appendix.Girth

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

universe u v
variable {C : Type v} [Fintype C] [DecidableEq C] [Nonempty C]

inductive SameDomain : CavityTree C → CavityTree C → Prop where
  | node (d : ℕ) (b b' : C → ℕ) (t t' : Fin d → CavityTree C)
      (hb : (∑ c, b c) = ∑ c, b' c) (ht : ∀ i, SameDomain (t i) (t' i)) :
      SameDomain (.node d b t) (.node d b' t')

def TreeTID (Δ : ℕ) (x : ℝ) (hx : 0 < x) (A ρ : ℝ) : Prop :=
  ∀ (d : ℕ) (b : C → ℕ) (t : Fin d → CavityTree C),
    d + (∑ c, b c) ≤ Δ → (∀ i, (t i).DegreeBudget Δ) →
    ∀ (k : ℕ) (a z : C),
      (CavityTree.node d b t).levelTotalVariation x hx (k + 1) a z ≤ A * ρ ^ (k + 1)

def TreeRelative (Δ : ℕ) (x A ρ : ℝ) (K₀ : ℕ) : Prop :=
  ∀ (k : ℕ), K₀ ≤ k + 2 → ∀ (d : ℕ) (b : C → ℕ) (t t' : Fin d → CavityTree C),
    (∀ i, SameDomain (t i) (t' i)) → (∀ i, CavityTree.Agreement k (t i) (t' i)) →
    d + (∑ c, b c) ≤ Δ → (∀ i, (t i).DegreeBudget Δ) →
    (∀ i, (t' i).DegreeBudget Δ) → ∀ c,
      |(CavityTree.node d b t).probability x c /
        (CavityTree.node d b t').probability x c - 1| ≤ A * ρ ^ (k + 2)

structure Literature (C : Type v) [Fintype C] [DecidableEq C] [Nonempty C] : Prop where
  sphere_estimate : ∀ (Δ : ℕ) (x : ℝ) (hx : 0 < x) (_hx1 : x ≤ 1)
    (A B ρ : ℝ) (_hΔ : 3 ≤ Δ) (_hA : 0 < A) (_hB : 0 < B)
    (_hρ : 0 < ρ) (_hρ1 : ρ < 1) (K₀ : ℕ),
    TreeTID (C := C) Δ x hx A ρ → TreeRelative (C := C) Δ x B ρ K₀ →
    ∀ (R K : ℕ), 2 ≤ R → R < K → K₀ ≤ K →
      Real.log B / (1 - ρ) ≤ K →
      FixedAmbientSphereDecay.{u,v} C Δ (2 * K + 2) R x
        (2 * B * ρ ^ K * (Δ : ℝ) ^ R + A * ρ ^ R)

theorem choose_influence_radius {A ρ Δ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hΔ : 1 < Δ) (R₀ : ℕ) :
    ∃ R : ℕ, R₀ ≤ R ∧ 2 ≤ R ∧ A * ρ ^ R ≤ 1 / (16 * R * Real.log Δ) := by
  have hl := Real.log_pos hΔ
  have ht : Tendsto (fun n : ℕ => (16 * Real.log Δ * A) * ((n : ℝ) * ρ ^ n))
      atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_self_mul_const_pow_of_lt_one hρ hρ1).const_mul (16 * Real.log Δ * A)
  have he := ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨R, hsmall⟩ := (eventually_atTop.1 he)
  let r := max (max R R₀) 2
  have hrR : R ≤ r := le_trans (le_max_left _ _) (le_max_left _ _)
  have hr0 : R₀ ≤ r := le_trans (le_max_right _ _) (le_max_left _ _)
  have hr2 : 2 ≤ r := le_max_right _ _
  refine ⟨r, hr0, hr2, ?_⟩
  apply (le_div_iff₀ (by positivity : 0 < 16 * (r : ℝ) * Real.log Δ)).2
  linarith [hsmall r hrR]

theorem choose_cutting_depth {B ρ Δ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hΔ : 1 < Δ) (R : ℕ) (hR : 2 ≤ R) (K₀ Kmin : ℕ) :
    ∃ K : ℕ, K₀ ≤ K ∧ Kmin ≤ K ∧ R < K ∧
      Real.log B / (1 - ρ) ≤ K ∧
      2 * B * ρ ^ K * Δ ^ R ≤ 1 / (16 * R * Real.log Δ) := by
  have hl := Real.log_pos hΔ
  have heps : 0 < 1 / (16 * (R : ℝ) * Real.log Δ) := by positivity
  have ht : Tendsto (fun n : ℕ => 2 * B * ρ ^ n * Δ ^ R) atTop (nhds 0) := by
    simpa only [mul_zero,
        zero_mul] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ1).const_mul (2 * B)).mul_const (Δ ^ R)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds heps))
  obtain ⟨L, hL⟩ := exists_nat_gt (Real.log B / (1 - ρ))
  let K := max (max (max N K₀) Kmin) (max (R + 1) L)
  have hN' : N ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have h0 : K₀ ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hmin : Kmin ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hR' : R + 1 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hL' : L ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  exact ⟨K, h0, hmin, by omega, hL.le.trans (by exact_mod_cast hL'), (hN K hN').le⟩

theorem eventual_transfer (clmm : Literature.{u,v} C) (Δ : ℕ) (hΔ : 3 ≤ Δ)
    (A B ρ : ℝ) (hA : 0 < A) (hB : 0 < B) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (K₀ : ℕ) (J : Set ℝ)
    (hJ : ∀ x ∈ J, 0 < x ∧ x ≤ 1)
    (htree : ∀ (x : ℝ) (hxJ : x ∈ J),
      TreeTID (C := C) Δ x (hJ x hxJ).1 A ρ ∧ TreeRelative (C := C) Δ x B ρ K₀) :
    ∃ (g : ℕ) (cost : ℝ), 3 ≤ g ∧ 0 ≤ cost ∧
      ∀ (x : ℝ) (hxJ : x ∈ J), ∀ {O : Type u} [Fintype O] (I : PinningData (Option O) C),
        I.DegreeBound Δ → (g : ℕ∞) ≤ I.graph.egirth → ∀ (a b : C)
        (ha : 0 < (optionChildData I a).partition x)
        (hb : 0 < (optionChildData I b).partition x),
        W ham ((optionChildData I a).gibbs x (hJ x hxJ).1.le ha)
          ((optionChildData I b).gibbs x (hJ x hxJ).1.le hb) ≤ cost := by
  have hd : (1 : ℝ) < Δ := by exact_mod_cast (show 1 < Δ by omega)
  obtain ⟨R, _, hR, hsmallR⟩ := choose_influence_radius (A := A) hρ.le hρ1 hd 2
  obtain ⟨K, hK₀, _, hRK, hlog, hsmallK⟩ := choose_cutting_depth (B := B) hρ.le hρ1 hd R hR K₀ 2
  let ε := 2 * B * ρ ^ K * (Δ : ℝ) ^ R + A * ρ ^ R
  have heps : ε ≤ 1 / (8 * (R : ℝ) * Real.log Δ) := by
    have hhalf : 1 / (16 * (R : ℝ) * Real.log Δ) +
        1 / (16 * (R : ℝ) * Real.log Δ) = 1 / (8 * (R : ℝ) * Real.log Δ) := by ring
    exact (add_le_add hsmallK hsmallR).trans_eq hhalf
  refine ⟨2 * K + 2, 2 * (Δ : ℝ) ^ R, by omega, by positivity, ?_⟩
  intro x hx O _ I hI hg a b ha hb
  have hs : FixedAmbientSphereDecay.{u,v} C Δ (2 * K + 2) R x ε :=
    clmm.sphere_estimate Δ x (hJ x hx).1 (hJ x hx).2 A B ρ hΔ hA hB hρ hρ1
    K₀ (htree x hx).1 (htree x hx).2 R K hR hRK hK₀ hlog
  exact Lemma513.sphere_to_coupling C Δ (2 * K + 2) R x ε hΔ hR
    (hJ x hx).1 (hJ x hx).2 (by dsimp [ε]; positivity) heps hs I hI hg a b ha hb

end
end ZeroFreeness.Appendix.CLMM

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.CLMM.Eq10
open scoped BigOperators
open Finset ZeroFreeness.Appendix.Girth

noncomputable section
set_option linter.unusedSectionVars false

universe u v

section L519
variable {Y ι C : Type*} [Fintype Y] [Fintype C]

theorem lemma519_abstract (P Q : Y → ℝ) (Mf Mg : Y → ι → C → ℝ) (mf mg : ι → C → ℝ)
    (hP0 : ∀ y, 0 ≤ P y) (hQ0 : ∀ y, 0 ≤ Q y) (hP1 : ∑ y, P y = 1)
    (hMf0 : ∀ y i c, 0 ≤ Mf y i c) (hMg0 : ∀ y i c, 0 ≤ Mg y i c)
    (hMf1 : ∀ y i, ∑ c, Mf y i c ≤ 1) (hMg1 : ∀ y i, ∑ c, Mg y i c ≤ 1)
    (hmf : ∀ i c, mf i c = ∑ y, P y * Mf y i c) (hmg : ∀ i c, mg i c = ∑ y, Q y * Mg y i c)
    (S : Finset ι) (E2 : ℝ) (hE2 : 0 ≤ E2)
    (hloc : ∀ y, 0 < P y → 0 < Q y →
      ∑ i ∈ S, (1/2 : ℝ) * ∑ c, |Mf y i c - Mg y i c| ≤ E2) :
    ∑ i ∈ S, (1/2 : ℝ) * ∑ c, |mf i c - mg i c| ≤
      (S.card : ℝ) * ((1/2 : ℝ) * ∑ y, |P y - Q y|) + E2 := by
  set m : Y → ℝ := fun y => min (P y) (Q y) with hm
  have hm0 : ∀ y, 0 ≤ m y := fun y => le_min (hP0 y) (hQ0 y)
  have hmP : ∀ y, m y ≤ P y := fun y => min_le_left _ _
  have hmQ : ∀ y, m y ≤ Q y := fun y => min_le_right _ _
  have hPQ : ∀ y, (P y - m y) + (Q y - m y) = |P y - Q y| := by
    intro y
    simp only [hm]
    rcases le_total (P y) (Q y) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring

  have hpt : ∀ i c, |mf i c - mg i c| ≤ ∑ y, (m y * |Mf y i c - Mg y i c| +
      (P y - m y) * Mf y i c + (Q y - m y) * Mg y i c) := by
    intro i c
    rw [hmf, hmg, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    have he : P y * Mf y i c - Q y * Mg y i c =
        m y * (Mf y i c - Mg y i c) + (P y - m y) * Mf y i c - (Q y - m y) * Mg y i c := by ring
    rw [he]
    have h1 := abs_sub (m y * (Mf y i c - Mg y i c) + (P y - m y) * Mf y i c)
      ((Q y - m y) * Mg y i c)
    have h2 := abs_add_le (m y * (Mf y i c - Mg y i c)) ((P y - m y) * Mf y i c)
    rw [abs_mul, abs_of_nonneg (hm0 y)] at h2
    rw [abs_of_nonneg (mul_nonneg (by linarith [hmP y]) (hMf0 y i c))] at h2
    rw [abs_of_nonneg (mul_nonneg (by linarith [hmQ y]) (hMg0 y i c))] at h1
    linarith

  have hsite : ∀ i, (1/2 : ℝ) * ∑ c, |mf i c - mg i c| ≤
      ∑ y, m y * ((1/2 : ℝ) * ∑ c, |Mf y i c - Mg y i c|) + (1/2 : ℝ) * ∑ y, |P y - Q y| := by
    intro i
    have hs : ∑ c, |mf i c - mg i c| ≤
        ∑ y, (m y * ∑ c, |Mf y i c - Mg y i c|) + ∑ y, |P y - Q y| := by
      calc ∑ c, |mf i c - mg i c|
          ≤ ∑ c, ∑ y, (m y * |Mf y i c - Mg y i c| +
            (P y - m y) * Mf y i c + (Q y - m y) * Mg y i c) := Finset.sum_le_sum fun c _ => hpt i c
        _ = ∑ y, (m y * ∑ c, |Mf y i c - Mg y i c| +
            (P y - m y) * ∑ c, Mf y i c + (Q y - m y) * ∑ c, Mg y i c) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro y _
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ ∑ y, (m y * ∑ c, |Mf y i c - Mg y i c| + (P y - m y) + (Q y - m y)) := by
          apply Finset.sum_le_sum
          intro y _
          have a1 := mul_le_mul_of_nonneg_left (hMf1 y i) (by linarith [hmP y] : 0 ≤ P y - m y)
          have a2 := mul_le_mul_of_nonneg_left (hMg1 y i) (by linarith [hmQ y] : 0 ≤ Q y - m y)
          linarith
        _ = ∑ y, (m y * ∑ c, |Mf y i c - Mg y i c|) + ∑ y, |P y - Q y| := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro y _
          rw [← hPQ y]; ring
    have : ∑ y, m y * ((1/2 : ℝ) * ∑ c, |Mf y i c - Mg y i c|) =
        (1/2 : ℝ) * ∑ y, (m y * ∑ c, |Mf y i c - Mg y i c|) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
    rw [this]
    linarith

  have hmsum : ∑ y, m y ≤ 1 := by
    rw [← hP1]; exact Finset.sum_le_sum fun y _ => hmP y
  have hloc' : ∀ y, m y * (∑ i ∈ S, (1/2 : ℝ) * ∑ c, |Mf y i c - Mg y i c|) ≤ m y * E2 := by
    intro y
    rcases eq_or_lt_of_le (hm0 y) with h0 | hpos
    · rw [← h0]; simp only [one_div, zero_mul, Std.le_refl]
    · have hp : 0 < P y := lt_of_lt_of_le hpos (hmP y)
      have hq : 0 < Q y := lt_of_lt_of_le hpos (hmQ y)
      exact mul_le_mul_of_nonneg_left (hloc y hp hq) (hm0 y)
  calc ∑ i ∈ S, (1/2 : ℝ) * ∑ c, |mf i c - mg i c|
      ≤ ∑ i ∈ S, (∑ y, m y * ((1/2 : ℝ) * ∑ c, |Mf y i c - Mg y i c|) +
          (1/2 : ℝ) * ∑ y, |P y - Q y|) := Finset.sum_le_sum fun i _ => hsite i
    _ = ∑ y, m y * (∑ i ∈ S, (1/2 : ℝ) * ∑ c, |Mf y i c - Mg y i c|) +
          (S.card : ℝ) * ((1/2 : ℝ) * ∑ y, |P y - Q y|) := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    _ ≤ ∑ y, m y * E2 + (S.card : ℝ) * ((1/2 : ℝ) * ∑ y, |P y - Q y|) := by
      have := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hloc' y
      linarith
    _ ≤ E2 + (S.card : ℝ) * ((1/2 : ℝ) * ∑ y, |P y - Q y|) := by
      rw [← Finset.sum_mul]
      have := mul_le_mul_of_nonneg_right hmsum hE2
      linarith
    _ = _ := by ring

end L519

section Masses
variable {Ω Y ι C : Type*} [Fintype Ω] [Fintype Y] [DecidableEq Y] [Fintype C] [DecidableEq C]

def fibMass (f : Ω → ℝ) (π : Ω → Y) (y : Y) : ℝ := ∑ ω, if π ω = y then f ω else 0

def condMass (f : Ω → ℝ) (π : Ω → Y) (obs : ι → Ω → C) (y : Y) (i : ι) (c : C) : ℝ :=
  (∑ ω, if π ω = y ∧ obs i ω = c then f ω else 0) / fibMass f π y

def siteMass (f : Ω → ℝ) (obs : ι → Ω → C) (i : ι) (c : C) : ℝ :=
  (∑ ω, if obs i ω = c then f ω else 0) / ∑ ω, f ω

variable (f : Ω → ℝ) (π : Ω → Y) (obs : ι → Ω → C)

theorem fibMass_nonneg (hf : ∀ ω, 0 ≤ f ω) (y : Y) : 0 ≤ fibMass f π y :=
  Finset.sum_nonneg fun ω _ => by split_ifs; exact hf ω; exact le_rfl

theorem sum_fibMass : ∑ y, fibMass f π y = ∑ ω, f ω := by
  unfold fibMass
  rw [Finset.sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte]

theorem condMass_nonneg (hf : ∀ ω, 0 ≤ f ω) (y : Y) (i : ι) (c : C) :
    0 ≤ condMass f π obs y i c :=
  div_nonneg (Finset.sum_nonneg fun ω _ => by split_ifs; exact hf ω; exact le_rfl)
    (fibMass_nonneg f π hf y)

theorem sum_condMass_le (_hf : ∀ ω, 0 ≤ f ω) (y : Y) (i : ι) :
    ∑ c, condMass f π obs y i c ≤ 1 := by
  unfold condMass
  rw [← Finset.sum_div]
  have hnum : ∑ c, (∑ ω, if π ω = y ∧ obs i ω = c then f ω else 0) = fibMass f π y := by
    unfold fibMass
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases h : π ω = y
    · simp only [h, true_and, sum_ite_eq, mem_univ, ↓reduceIte]
    · simp only [h, false_and, ↓reduceIte, sum_const_zero]
  rw [hnum]
  by_cases h0 : fibMass f π y = 0
  · rw [h0]; simp only [div_zero, zero_le_one]
  · rw [div_self h0]

theorem siteMass_decomp (hf : ∀ ω, 0 ≤ f ω) (i : ι) (c : C) :
    siteMass f obs i c = ∑ y, (fibMass f π y / ∑ ω, f ω) * condMass f π obs y i c := by
  unfold siteMass
  have hpt : ∀ y, (fibMass f π y / ∑ ω, f ω) * condMass f π obs y i c =
      (∑ ω, if π ω = y ∧ obs i ω = c then f ω else 0) / ∑ ω, f ω := by
    intro y
    unfold condMass
    by_cases h0 : fibMass f π y = 0
    · have hz : (∑ ω, if π ω = y ∧ obs i ω = c then f ω else 0) = 0 := by
        apply le_antisymm _ (Finset.sum_nonneg fun ω _ => by split_ifs; exact hf ω; exact le_rfl)
        calc (∑ ω, if π ω = y ∧ obs i ω = c then f ω else 0) ≤ fibMass f π y := by
              unfold fibMass
              apply Finset.sum_le_sum
              intro ω _
              by_cases h1 : π ω = y
              · by_cases h2 : obs i ω = c <;> simp only [h1, h2, and_self, ↓reduceIte, Std.le_refl,
                  and_false, hf ω]
              · simp only [h1, false_and, ↓reduceIte, Std.le_refl]
          _ = 0 := h0
      rw [hz, h0]; simp only [zero_div, div_zero, mul_zero]
    · field_simp
  simp_rw [hpt]
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : obs i ω = c
  · simp only [h, ↓reduceIte, and_true, sum_ite_eq, mem_univ]
  · simp only [h, ↓reduceIte, and_false, sum_const_zero]

end Masses

section L520
variable {Y C : Type*} [Fintype Y]

theorem lemma520_abstract (P : Y → C → ℝ) (w : Y → ℝ)
    (hP : ∀ y c, 0 < P y c) (hw : ∀ y, 0 ≤ w y) (hW : 0 < ∑ y, w y)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hratio : ∀ y y' c, |P y c / P y' c - 1| ≤ ε) (a b : C) :
    (1/2 : ℝ) * ∑ y, |P y a * w y / (∑ y', P y' a * w y') -
      P y b * w y / (∑ y', P y' b * w y')| ≤ 2 * ε := by
  set W := ∑ y, w y
  set ma := ∑ y', P y' a * w y'
  set mb := ∑ y', P y' b * w y'
  have hpos : ∀ c, 0 < ∑ y', P y' c * w y' := by
    intro c
    have hex : ∃ y0, 0 < w y0 := by
      by_contra hc
      have : ∑ y, w y ≤ 0 := Finset.sum_nonpos fun y _ => not_lt.mp fun h => hc ⟨y, h⟩
      linarith
    obtain ⟨y0, hy0⟩ := hex
    have hle := Finset.single_le_sum (f := fun y' => P y' c * w y')
      (fun y' _ => mul_nonneg (hP y' c).le (hw y')) (Finset.mem_univ y0)
    exact lt_of_lt_of_le (mul_pos (hP y0 c) hy0) hle
  have hma := hpos a
  have hmb := hpos b

  have hA : ∀ y, (1 - ε) * ma ≤ P y a * W ∧ P y a * W ≤ (1 + ε) * ma := by
    intro y
    have hle : ∀ y', (1 - ε) * P y' a ≤ P y a ∧ P y a ≤ (1 + ε) * P y' a := by
      intro y'
      have h := abs_le.mp (hratio y y' a)
      have hp' := hP y' a
      have e1 : P y a / P y' a * P y' a = P y a := div_mul_cancel₀ _ hp'.ne'
      constructor <;> nlinarith
    constructor
    · rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro y' _
      have := mul_le_mul_of_nonneg_right (hle y').1 (hw y')
      linarith
    · rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro y' _
      have := mul_le_mul_of_nonneg_right (hle y').2 (hw y')
      linarith
  have hB : ∀ y, (1 - ε) * (P y b * W) ≤ mb ∧ mb ≤ (1 + ε) * (P y b * W) := by
    intro y
    have hle : ∀ y', (1 - ε) * P y b ≤ P y' b ∧ P y' b ≤ (1 + ε) * P y b := by
      intro y'
      have h := abs_le.mp (hratio y' y b)
      have hp' := hP y b
      have e1 : P y' b / P y b * P y b = P y' b := div_mul_cancel₀ _ hp'.ne'
      constructor <;> nlinarith
    constructor
    · rw [← mul_assoc, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro y' _
      have := mul_le_mul_of_nonneg_right (hle y').1 (hw y')
      linarith
    · rw [← mul_assoc, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro y' _
      have := mul_le_mul_of_nonneg_right (hle y').2 (hw y')
      linarith
  have hpt : ∀ y, |P y a * w y / ma - P y b * w y / mb| ≤ 3 * ε * (P y b * w y / mb) := by
    intro y
    set X := P y a * W / ma
    set Z := mb / (P y b * W)
    have hpb := hP y b
    have hpbW : 0 < P y b * W := mul_pos hpb hW
    have hX : |X - 1| ≤ ε := by
      apply abs_le.mpr
      have h1 := (hA y).1
      have h2 := (hA y).2
      constructor
      · have : 1 - ε ≤ X := by rw [le_div_iff₀ hma]; linarith
        linarith
      · have : X ≤ 1 + ε := by rw [div_le_iff₀ hma]; linarith
        linarith
    have hZ : |Z - 1| ≤ ε := by
      apply abs_le.mpr
      have h1 := (hB y).1
      have h2 := (hB y).2
      constructor
      · have : 1 - ε ≤ Z := by rw [le_div_iff₀ hpbW]; linarith
        linarith
      · have : Z ≤ 1 + ε := by rw [div_le_iff₀ hpbW]; linarith
        linarith
    have hXZ : |X * Z - 1| ≤ 3 * ε := by
      have he : X * Z - 1 = (X - 1) * Z + (Z - 1) := by ring
      rw [he]
      have hZ2 : |Z| ≤ 2 := by
        have := abs_le.mp hZ
        rw [abs_le]; constructor <;> linarith
      calc |(X - 1) * Z + (Z - 1)| ≤ |(X - 1) * Z| + |Z - 1| := abs_add_le _ _
        _ = |X - 1| * |Z| + |Z - 1| := by rw [abs_mul]
        _ ≤ ε * 2 + ε := by
          have := mul_le_mul hX hZ2 (abs_nonneg _) hε0
          linarith
        _ = 3 * ε := by ring
    have hkey : P y a * w y / ma - P y b * w y / mb = (P y b * w y / mb) * (X * Z - 1) := by
      have hma' : ma ≠ 0 := hma.ne'
      have hmb' : mb ≠ 0 := hmb.ne'
      have hW' : W ≠ 0 := hW.ne'
      have hpb' : P y b ≠ 0 := hpb.ne'
      simp only [X, Z]
      field_simp
    rw [hkey, abs_mul, abs_of_nonneg (div_nonneg (mul_nonneg hpb.le (hw y)) hmb.le)]
    have h0 : 0 ≤ P y b * w y / mb := div_nonneg (mul_nonneg hpb.le (hw y)) hmb.le
    nlinarith
  have hsum1 : ∑ y, P y b * w y / mb = 1 := by
    rw [← Finset.sum_div]; exact div_self hmb.ne'
  calc (1/2 : ℝ) * ∑ y, |P y a * w y / ma - P y b * w y / mb|
      ≤ (1/2 : ℝ) * ∑ y, 3 * ε * (P y b * w y / mb) := by
        apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hpt y) (by norm_num)
    _ = (3/2 : ℝ) * ε := by rw [← Finset.mul_sum, hsum1]; ring
    _ ≤ 2 * ε := by linarith

theorem small_of_log {B ρ : ℝ} {K : ℕ} (hB : 0 < B) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hK : Real.log B / (1 - ρ) ≤ K) : B * ρ ^ K ≤ 1 := by
  have h1 : Real.log B ≤ K * (1 - ρ) := (div_le_iff₀ (by linarith)).mp hK
  have h2 : Real.log ρ ≤ ρ - 1 := Real.log_le_sub_one_of_pos hρ
  have hpos : 0 < B * ρ ^ K := mul_pos hB (pow_pos hρ K)
  have hlog : Real.log (B * ρ ^ K) ≤ 0 := by
    rw [Real.log_mul hB.ne' (pow_pos hρ K).ne', Real.log_pow]
    have : (K : ℝ) * Real.log ρ ≤ K * (ρ - 1) :=
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg K)
    linarith
  have := Real.exp_le_exp.mpr hlog
  rwa [Real.exp_log hpos, Real.exp_zero] at this

end L520
set_option linter.unusedSectionVars false

section Girth
variable {A : Type*} (G : SimpleGraph A)

theorem edist_adj_le {r v w : A} (h : G.Adj v w) : G.edist r w ≤ G.edist r v + 1 := by
  calc G.edist r w ≤ G.edist r v + G.edist v w := G.edist_triangle
    _ = G.edist r v + 1 := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr h]

theorem edist_le_of_mem_support {r x v : A} (p : G.Walk r x) (hv : v ∈ p.support) :
    G.edist r v ≤ p.length := by
  classical
  calc G.edist r v ≤ (p.takeUntil v hv).length := SimpleGraph.edist_le _
    _ ≤ p.length := by exact_mod_cast p.length_takeUntil_le_length hv

theorem edist_lt_of_mem_edges {r u w : A} (p : G.Walk r u) (hne : u ≠ w)
    (he : s(u, w) ∈ p.edges) : G.edist r w < p.length := by
  classical
  have hw : w ∈ p.support := p.snd_mem_support_of_mem_edges he
  have hspec := p.take_spec hw
  have hlen : (p.takeUntil w hw).length + (p.dropUntil w hw).length = p.length := by
    conv_rhs => rw [← hspec]
    rw [SimpleGraph.Walk.length_append]
  have hpos : (p.dropUntil w hw).length ≠ 0 := by
    intro h0
    exact hne (SimpleGraph.Walk.eq_of_length_eq_zero h0).symm
  calc G.edist r w ≤ (p.takeUntil w hw).length := SimpleGraph.edist_le _
    _ < p.length := by exact_mod_cast (by omega)

theorem egirth_le_of_two_walks [DecidableEq A] {r u w : A} (h : G.Adj u w)
    (p : G.Walk r u) (q : G.Walk r w) (hp : s(u, w) ∉ p.edges) (hq : s(u, w) ∉ q.edges) :
    G.egirth ≤ p.length + q.length + 1 := by
  let W : G.Walk w u := q.reverse.append p
  have hW : s(u, w) ∉ W.edges := by
    simp only [W, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse,
      List.mem_append, List.mem_reverse, not_or]
    exact ⟨hq, hp⟩
  let B := W.bypass
  have hB : s(u, w) ∉ B.edges := fun hm => hW (W.edges_bypass_subset_edges hm)
  have hcyc : (SimpleGraph.Walk.cons h B).IsCycle :=
    (SimpleGraph.Walk.cons_isCycle_iff B h).mpr ⟨W.bypass_isPath, hB⟩
  have hlen : B.length ≤ W.length := W.length_bypass_le_length
  have hWlen : W.length = q.length + p.length := by
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
        Nat.add_left_cancel_iff, W]
  calc G.egirth ≤ (SimpleGraph.Walk.cons h B).length := G.egirth_le_length hcyc
    _ = B.length + 1 := by simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    _ ≤ p.length + q.length + 1 := by exact_mod_cast (by omega)

theorem egirth_le_of_same_layer {r u w : A} {j : ℕ} (h : G.Adj u w)
    (hu : G.edist r u = j) (hw : G.edist r w = j) : G.egirth ≤ 2 * j + 1 := by
  classical
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hu
  obtain ⟨q, hq⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hw
  have hpe : s(u, w) ∉ p.edges := by
    intro he
    have := edist_lt_of_mem_edges G p h.ne he
    rw [hw, hp] at this
    exact lt_irrefl _ this
  have hqe : s(u, w) ∉ q.edges := by
    intro he
    rw [Sym2.eq_swap] at he
    have := edist_lt_of_mem_edges G q h.ne.symm he
    rw [hu, hq] at this
    exact lt_irrefl _ this
  have := egirth_le_of_two_walks G h p q hpe hqe
  rw [hp, hq] at this
  calc G.egirth ≤ (j : ℕ∞) + j + 1 := this
    _ = 2 * j + 1 := by ring

theorem egirth_le_of_two_parents {r u w w' : A} {j : ℕ} (h : G.Adj u w) (h' : G.Adj u w')
    (hu : G.edist r u = (j + 1 : ℕ)) (hw : G.edist r w = j) (hw' : G.edist r w' = j)
    (hne : w ≠ w') : G.egirth ≤ 2 * j + 2 := by
  classical
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hw
  obtain ⟨q0, hq0⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hw'
  let q : G.Walk r u := q0.concat h'.symm
  have hqlen : q.length = j + 1 := by simp only [SimpleGraph.Walk.length_concat, hq0,
      Nat.add_left_cancel_iff, q]
  have hu_not : ∀ (x : A) (s : G.Walk r x), s.length = j → u ∉ s.support := by
    intro x s hs hmem
    have := edist_le_of_mem_support G s hmem
    rw [hu, hs] at this
    exact absurd (by exact_mod_cast this : j + 1 ≤ j) (by omega)
  have hpe : s(w, u) ∉ p.edges := by
    intro he
    exact hu_not w p hp (p.snd_mem_support_of_mem_edges he)
  have hqe : s(w, u) ∉ q.edges := by
    intro he
    simp only [q, SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at he
    rcases he with he | he
    · exact hu_not w' q0 hq0 (q0.snd_mem_support_of_mem_edges he)
    · rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hne h1
      · exact h.ne h1.symm
  have := egirth_le_of_two_walks G h.symm p q hpe hqe
  rw [hp, hqlen] at this
  calc G.egirth ≤ (j : ℕ∞) + ((j + 1 : ℕ) : ℕ∞) + 1 := this
    _ = 2 * j + 2 := by push_cast; ring

theorem card_sphere_le [Fintype A] [DecidableEq A] [DecidableRel G.Adj] (r : A) (Δ : ℕ)
    (hdeg : ∀ v, G.degree v ≤ Δ) (n : ℕ) :
    (univ.filter fun v => G.edist r v = n).card ≤ Δ ^ n := by
  induction n with
  | zero =>
    have : (univ.filter fun v => G.edist r v = ((0 : ℕ) : ℕ∞)) = {r} := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Nat.cast_zero]
      constructor
      · intro h; exact (SimpleGraph.edist_eq_zero_iff.mp h).symm
      · rintro rfl; exact SimpleGraph.edist_self
    rw [this]; simp only [card_singleton, pow_zero, Std.le_refl]
  | succ n ih =>
    have hsub : (univ.filter fun v => G.edist r v = ((n + 1 : ℕ) : ℕ∞)) ⊆
        (univ.filter fun v => G.edist r v = n).biUnion fun z => G.neighborFinset z := by
      intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv
      obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hv
      cases hpr : p.reverse with
      | nil =>
        have := congrArg SimpleGraph.Walk.length hpr
        simp only [SimpleGraph.Walk.length_reverse, hp, SimpleGraph.Walk.length_nil,
            Nat.add_eq_zero_iff, one_ne_zero, and_false] at this
      | @cons _ z _ hvz q =>
        have hql : q.length = n := by
          have := congrArg SimpleGraph.Walk.length hpr
          simp only [SimpleGraph.Walk.length_reverse, hp, SimpleGraph.Walk.length_cons] at this
          omega
        have hz1 : G.edist r z ≤ n := by
          have := SimpleGraph.edist_le q.reverse
          rw [SimpleGraph.Walk.length_reverse, hql] at this
          exact this
        have hz2 : (n + 1 : ℕ∞) ≤ G.edist r z + 1 := by
          have := edist_adj_le G (r := r) hvz.symm
          rw [hv] at this
          exact_mod_cast this
        have hz : G.edist r z = n := by
          obtain ⟨m, hm⟩ : ∃ m : ℕ, G.edist r z = m :=
            ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by simp only [ne_eq,
                ENat.natCast_ne_top, not_false_eq_true]) hz1) |>.imp fun _ h => h.symm
          rw [hm] at hz1 hz2 ⊢
          have h1 : m ≤ n := by exact_mod_cast hz1
          have h2 : n + 1 ≤ m + 1 := by exact_mod_cast hz2
          have : m = n := by omega
          rw [this]
        simp only [mem_biUnion, mem_filter, mem_univ, true_and, SimpleGraph.mem_neighborFinset]
        exact ⟨z, hz, hvz.symm⟩
    calc _ ≤ ((univ.filter fun v => G.edist r v = n).biUnion fun z => G.neighborFinset z).card :=
          card_le_card hsub
      _ ≤ ∑ z ∈ univ.filter (fun v => G.edist r v = n), (G.neighborFinset z).card :=
          card_biUnion_le
      _ ≤ ∑ z ∈ univ.filter (fun v => G.edist r v = n), Δ :=
          sum_le_sum fun z _ => by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg z
      _ = Δ * (univ.filter fun v => G.edist r v = n).card := by
          rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ Δ * Δ ^ n := Nat.mul_le_mul_left Δ ih
      _ = Δ ^ (n + 1) := by ring

end Girth
set_option linter.unusedSectionVars false

section Indep
variable {X : Type*} [Fintype X] [DecidableEq X] {C : Type*} [Fintype C] [DecidableEq C]
  [Nonempty C]

def DepOn (f : (X → C) → ℝ) (D : Set X) : Prop :=
  ∀ τ τ' : X → C, (∀ v ∈ D, τ v = τ' v) → f τ = f τ'

theorem DepOn.mono {f : (X → C) → ℝ} {D E : Set X} (h : DepOn f D) (hDE : D ⊆ E) :
    DepOn f E := fun τ τ' hτ => h τ τ' fun v hv => hτ v (hDE hv)

open Classical in
def mixCfg (D : Set X) (τ τ' : X → C) : X → C := fun v => if v ∈ D then τ v else τ' v

theorem sum_mul_sum_indep (f g : (X → C) → ℝ) (D : Set X) (hf : DepOn f D) (hg : DepOn g Dᶜ) :
    (∑ τ, f τ) * (∑ τ, g τ) = (Fintype.card (X → C) : ℝ) * ∑ τ, f τ * g τ := by
  classical
  let Φ : (X → C) × (X → C) → (X → C) × (X → C) :=
    fun p => (mixCfg D p.1 p.2, mixCfg D p.2 p.1)
  have hΦ : Function.Involutive Φ := by
    intro p
    ext v
    · simp only [Φ, mixCfg]; split_ifs <;> rfl
    · simp only [Φ, mixCfg]; split_ifs <;> rfl
  have h1 : ∀ τ τ', f τ * g τ' = f (mixCfg D τ τ') * g (mixCfg D τ τ') := by
    intro τ τ'
    rw [hf τ (mixCfg D τ τ') (fun v hv => by simp only [mixCfg, hv, ↓reduceIte]),
      hg τ' (mixCfg D τ τ') (fun v hv => by
        simp only [Set.mem_compl_iff] at hv; simp only [mixCfg, hv, ↓reduceIte])]
  calc (∑ τ, f τ) * (∑ τ, g τ) = ∑ τ, ∑ τ', f τ * g τ' := Finset.sum_mul_sum _ _ _ _
    _ = ∑ p : (X → C) × (X → C), (fun q => f q * g q) (Φ p).1 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro τ _
      apply Finset.sum_congr rfl; intro τ' _
      exact h1 τ τ'
    _ = ∑ p : (X → C) × (X → C), (fun q => f q * g q) p.1 :=
      Fintype.sum_equiv (hΦ.toPerm Φ) _ _ (fun p => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Finset.mul_sum]

def avg (f : (X → C) → ℝ) : ℝ := (∑ τ, f τ) / (Fintype.card (X → C) : ℝ)

theorem card_cfg_pos : (0 : ℝ) < (Fintype.card (X → C) : ℝ) := by
  exact_mod_cast Fintype.card_pos

theorem avg_mul {f g : (X → C) → ℝ} {D D' : Set X} (hf : DepOn f D) (hg : DepOn g D')
    (hD : Disjoint D D') : avg (fun τ => f τ * g τ) = avg f * avg g := by
  have hg' : DepOn g Dᶜ := hg.mono (fun v hv => Set.disjoint_right.mp hD hv)
  have h := sum_mul_sum_indep f g D hf hg'
  have hN := (card_cfg_pos (X := X) (C := C)).ne'
  unfold avg
  rw [div_mul_div_comm, h]
  field_simp

theorem depOn_prod {ι : Type*} (s : Finset ι) (f : ι → (X → C) → ℝ) (D : ι → Set X)
    (E : Set X) (hf : ∀ i ∈ s, DepOn (f i) (D i)) (hE : ∀ i ∈ s, D i ⊆ E) :
    DepOn (fun τ => ∏ i ∈ s, f i τ) E := by
  intro τ τ' hτ
  apply Finset.prod_congr rfl
  intro i hi
  exact (hf i hi).mono (hE i hi) τ τ' hτ

theorem avg_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → (X → C) → ℝ)
    (D : ι → Set X) (hf : ∀ i ∈ s, DepOn (f i) (D i))
    (hD : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (D i) (D j)) :
    avg (fun τ => ∏ i ∈ s, f i τ) = ∏ i ∈ s, avg (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    unfold avg
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self (card_cfg_pos (X := X) (C := C)).ne'
  | @insert j s hj ih =>
    have hf' : ∀ i ∈ s, DepOn (f i) (D i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hD' : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → Disjoint (D i) (D k) := fun i hi k hk hik =>
      hD i (Finset.mem_insert_of_mem hi) k (Finset.mem_insert_of_mem hk) hik
    rw [Finset.prod_insert hj]
    simp_rw [Finset.prod_insert hj]
    have hrest : DepOn (fun τ => ∏ i ∈ s, f i τ) (⋃ i ∈ s, D i) :=
      depOn_prod s f D _ hf' (fun i hi => Set.subset_biUnion_of_mem (u := D) hi)
    have hdisj : Disjoint (D j) (⋃ i ∈ s, D i) := by
      rw [Set.disjoint_iUnion_right]
      intro i
      rw [Set.disjoint_iUnion_right]
      intro hi
      exact hD j (Finset.mem_insert_self j s) i (Finset.mem_insert_of_mem hi)
        (fun h => hj (h ▸ hi))
    rw [avg_mul (hf j (Finset.mem_insert_self j s)) hrest hdisj, ih hf' hD']

theorem avg_indicator_coord (v : X) (c : C) :
    avg (fun τ : X → C => if τ v = c then (1 : ℝ) else 0) = 1 / (Fintype.card C : ℝ) := by
  have hswap : ∀ c', (∑ τ : X → C, if τ v = c then (1 : ℝ) else 0) =
      ∑ τ : X → C, if τ v = c' then (1 : ℝ) else 0 := by
    intro c'
    apply Fintype.sum_equiv (Equiv.piCongrRight fun _ => Equiv.swap c c')
    intro τ
    simp only [Equiv.piCongrRight_apply]
    by_cases h : τ v = c
    · simp only [h, ↓reduceIte, Pi.map_apply, Equiv.swap_apply_left]
    · have : Equiv.swap c c' (τ v) ≠ c' := by
        intro h'
        apply h
        have := congrArg (Equiv.swap c c') h'
        simpa only [Equiv.swap_apply_self, Equiv.swap_apply_right] using this
      simp only [h, ↓reduceIte, Pi.map_apply, this]
  have htot : ∑ c', (∑ τ : X → C, if τ v = c' then (1 : ℝ) else 0) =
      (Fintype.card (X → C) : ℝ) := by
    rw [Finset.sum_comm]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ, Fintype.card_pi, prod_const,
        nsmul_eq_mul, Nat.cast_pow, mul_one]
  simp_rw [← hswap] at htot
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htot
  unfold avg
  have hC : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hN := (card_cfg_pos (X := X) (C := C))
  rw [div_eq_div_iff hN.ne' hC.ne', ← htot]
  ring

theorem depOn_indicator_coord (v : X) (c : C) :
    DepOn (fun τ : X → C => if τ v = c then (1 : ℝ) else 0) {v} := by
  intro τ τ' h
  simp only [h v (Set.mem_singleton v)]

end Indep

section TreeBuild
variable {X : Type u} [Fintype X] [DecidableEq X] {C : Type v} [Fintype C] [DecidableEq C]
variable (H : SimpleGraph X) [DecidableRel H.Adj] (d : X → ℕ∞) (b : X → C → ℕ)

def down (v : X) : Finset X := univ.filter fun w => H.Adj v w ∧ d w = d v + 1

def child (v : X) (i : Fin (down H d v).card) : X := ((down H d v).equivFin.symm i).1

def tree (y : X → C) : ℕ → X → CavityTree C
  | 0, v => .node 0 (fun c => b v c + ((down H d v).filter fun w => y w = c).card) Fin.elim0
  | n + 1, v => .node (down H d v).card (b v) (fun i => tree y n (child H d v i))

def desc : ℕ → X → Finset X
  | 0, v => {v}
  | n + 1, v => insert v ((down H d v).biUnion (desc n))

def reader (y : X → C) : (n : ℕ) → (v : X) → (X → C) → (tree H d b y n v).Configuration
  | 0, v, τ => (τ v, fun i => Fin.elim0 i)
  | n + 1, v, τ => (τ v, fun i => reader y n (child H d v i) τ)

def label (y : X → C) : (n : ℕ) → (v : X) → (k : ℕ) → (tree H d b y n v).Level k → X
  | _, v, 0, _ => v
  | 0, _, _ + 1, ℓ => Fin.elim0 ℓ.1
  | n + 1, v, k + 1, ℓ => label y n (child H d v ℓ.1) k ℓ.2

theorem mem_down {v w : X} : w ∈ down H d v ↔ H.Adj v w ∧ d w = d v + 1 := by
  simp only [down, mem_filter, mem_univ, true_and]

theorem child_mem (v : X) (i : Fin (down H d v).card) : child H d v i ∈ down H d v :=
  ((down H d v).equivFin.symm i).2

theorem child_injective (v : X) : Function.Injective (child H d v) := by
  intro i i' h
  exact (down H d v).equivFin.symm.injective (Subtype.ext h)

theorem exists_child {v w : X} (hw : w ∈ down H d v) : ∃ i, child H d v i = w :=
  ⟨(down H d v).equivFin ⟨w, hw⟩, by simp only [child, Equiv.symm_apply_apply]⟩

theorem prod_child {M : Type*} [CommMonoid M] (v : X) (f : X → M) :
    ∏ i, f (child H d v i) = ∏ w ∈ down H d v, f w := by
  rw [← Finset.prod_coe_sort (down H d v)]
  exact Fintype.prod_equiv (down H d v).equivFin.symm _ _ (fun i => rfl)

theorem down_dist {v w : X} {j : ℕ} (hv : d v = j) (hw : w ∈ down H d v) :
    d w = ((j + 1 : ℕ) : ℕ∞) := by
  rw [((mem_down H d).mp hw).2, hv]; push_cast; rfl

theorem self_mem_desc (n : ℕ) (v : X) : v ∈ desc H d n v := by
  cases n <;> simp only [desc, mem_singleton, mem_insert, mem_biUnion, true_or]

theorem desc_subset {n : ℕ} {v w : X} (hw : w ∈ down H d v) :
    desc H d n w ⊆ desc H d (n + 1) v := by
  intro u hu
  simp only [desc, mem_insert, mem_biUnion]
  exact Or.inr ⟨w, hw, hu⟩

theorem mem_desc_dist : ∀ (n : ℕ) (v : X) (j : ℕ), d v = j → ∀ u ∈ desc H d n v,
    ∃ m, m ≤ n ∧ d u = ((j + m : ℕ) : ℕ∞) := by
  intro n
  induction n with
  | zero =>
    intro v j hv u hu
    simp only [desc, mem_singleton] at hu
    exact ⟨0, le_rfl, by rw [hu, hv]; simp⟩
  | succ n ih =>
    intro v j hv u hu
    simp only [desc, mem_insert, mem_biUnion] at hu
    rcases hu with rfl | ⟨w, hw, hu⟩
    · exact ⟨0, by omega, by rw [hv]; simp⟩
    · obtain ⟨m, hm, hdu⟩ := ih w (j + 1) (down_dist H d hv hw) u hu
      exact ⟨m + 1, by omega, by rw [hdu]; congr 1; omega⟩

theorem parent_exists : ∀ (n : ℕ) (v u : X), u ∈ desc H d n v → u ≠ v →
    ∃ p ∈ desc H d n v, u ∈ down H d p := by
  intro n
  induction n with
  | zero =>
    intro v u hu hne
    simp only [desc, mem_singleton] at hu
    exact absurd hu hne
  | succ n ih =>
    intro v u hu hne
    simp only [desc, mem_insert, mem_biUnion] at hu
    rcases hu with rfl | ⟨w, hw, hu⟩
    · exact absurd rfl hne
    · by_cases huw : u = w
      · subst huw
        exact ⟨v, self_mem_desc H d _ v, hw⟩
      · obtain ⟨p, hp, hup⟩ := ih w u hu huw
        exact ⟨p, desc_subset H d hw hp, hup⟩

section Unique
variable (L : ℕ)
  (hpar : ∀ (z w w' : X) (j : ℕ), H.Adj z w → H.Adj z w' → d z = ((j + 1 : ℕ) : ℕ∞) →
    d w = j → d w' = j → j + 1 ≤ L → w = w')
include hpar

theorem desc_unique : ∀ (n : ℕ) (w w' : X) (j : ℕ), d w = j → d w' = j → j + n ≤ L →
    ∀ u, u ∈ desc H d n w → u ∈ desc H d n w' → w = w' := by
  intro n
  induction n with
  | zero =>
    intro w w' j _ _ _ u hu hu'
    simp only [desc, mem_singleton] at hu hu'
    rw [← hu, hu']
  | succ n ih =>
    intro w w' j hw hw' hjn u hu hu'
    simp only [desc, mem_insert, mem_biUnion] at hu hu'
    rcases hu with rfl | ⟨z, hz, hu⟩ <;> rcases hu' with hu' | ⟨z', hz', hu'⟩
    · exact hu'
    · obtain ⟨m, _, hm⟩ := mem_desc_dist H d n z' (j + 1) (down_dist H d hw' hz') u hu'
      rw [hw] at hm
      have := (Nat.cast_injective (R := ℕ∞)) hm
      omega
    · subst hu'
      obtain ⟨m, _, hm⟩ := mem_desc_dist H d n z (j + 1) (down_dist H d hw hz) u hu
      rw [hw'] at hm
      have := (Nat.cast_injective (R := ℕ∞)) hm
      omega
    · have hzz : z = z' := ih z z' (j + 1) (down_dist H d hw hz) (down_dist H d hw' hz')
        (by omega) u hu hu'
      subst hzz
      exact hpar z w w' j ((mem_down H d).mp hz).1.symm ((mem_down H d).mp hz').1.symm
        (down_dist H d hw hz) hw hw' (by omega)

theorem desc_disjoint {n : ℕ} {v : X} {j : ℕ} (hv : d v = j) (hjn : j + 1 + n ≤ L)
    {w w' : X} (hw : w ∈ down H d v) (hw' : w' ∈ down H d v) (hne : w ≠ w') :
    Disjoint (desc H d n w) (desc H d n w') := by
  rw [Finset.disjoint_left]
  intro u hu hu'
  exact hne (desc_unique H d L hpar n w w' (j + 1) (down_dist H d hv hw) (down_dist H d hv hw')
    hjn u hu hu')

end Unique

theorem not_mem_desc_child {n : ℕ} {v w : X} {j : ℕ} (hv : d v = j) (hw : w ∈ down H d v) :
    v ∉ desc H d n w := by
  intro h
  obtain ⟨m, _, hm⟩ := mem_desc_dist H d n w (j + 1) (down_dist H d hv hw) v h
  rw [hv] at hm
  have := (Nat.cast_injective (R := ℕ∞)) hm
  omega

variable (y : X → C)

theorem reader_root (n : ℕ) (v : X) (τ : X → C) :
    (tree H d b y n v).rootColour (reader H d b y n v τ) = τ v := by
  cases n <;> rfl

theorem reader_congr : ∀ (n : ℕ) (v : X) (τ τ' : X → C), (∀ w ∈ desc H d n v, τ w = τ' w) →
    reader H d b y n v τ = reader H d b y n v τ' := by
  intro n
  induction n with
  | zero =>
    intro v τ τ' h
    have hv := h v (self_mem_desc H d 0 v)
    show ((τ v, fun i => Fin.elim0 i) : C × _) = (τ' v, fun i => Fin.elim0 i)
    rw [hv]
  | succ n ih =>
    intro v τ τ' h
    have hv := h v (self_mem_desc H d _ v)
    show ((τ v, fun i => reader H d b y n (child H d v i) τ) : C × _) =
      (τ' v, fun i => reader H d b y n (child H d v i) τ')
    rw [hv]
    congr 1
    funext i
    exact ih _ τ τ' fun w hw => h w (desc_subset H d (child_mem H d v i) hw)

theorem card_config_zero (v : X) :
    (Fintype.card (tree H d b y 0 v).Configuration : ℝ) = Fintype.card C := by
  have : Fintype.card (tree H d b y 0 v).Configuration =
      Fintype.card (C × ((i : Fin 0) → (Fin.elim0 i : CavityTree C).Configuration)) :=
    Fintype.card_congr (Equiv.refl _)
  rw [this, Fintype.card_prod, Fintype.card_pi]
  simp only [univ_eq_empty, prod_empty, mul_one]

theorem card_config_succ (n : ℕ) (v : X) :
    (Fintype.card (tree H d b y (n + 1) v).Configuration : ℝ) =
      Fintype.card C * ∏ i, (Fintype.card (tree H d b y n (child H d v i)).Configuration : ℝ) := by
  have : Fintype.card (tree H d b y (n + 1) v).Configuration =
      Fintype.card (C × ((i : Fin (down H d v).card) →
        (tree H d b y n (child H d v i)).Configuration)) :=
    Fintype.card_congr (Equiv.refl _)
  rw [this, Fintype.card_prod, Fintype.card_pi]
  push_cast
  rfl

variable [Nonempty C]

section Push
variable (L : ℕ)
  (hpar : ∀ (z w w' : X) (j : ℕ), H.Adj z w → H.Adj z w' → d z = ((j + 1 : ℕ) : ℕ∞) →
    d w = j → d w' = j → j + 1 ≤ L → w = w')
include hpar

open Classical in
theorem avg_reader : ∀ (n : ℕ) (v : X) (j : ℕ), d v = j → j + n ≤ L →
    ∀ ξ : (tree H d b y n v).Configuration,
      avg (fun τ => if reader H d b y n v τ = ξ then (1 : ℝ) else 0) =
        1 / (Fintype.card (tree H d b y n v).Configuration : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro v j _ _ ξ
    have hiff : ∀ τ : X → C, reader H d b y 0 v τ = ξ ↔ τ v = ξ.1 := by
      intro τ
      constructor
      · rintro rfl; rfl
      · intro h
        exact Prod.ext h (funext fun i => Fin.elim0 i)
    simp_rw [hiff]
    rw [avg_indicator_coord, card_config_zero]
  | succ n ih =>
    intro v j hv hjn ξ
    have hiff : ∀ τ : X → C, reader H d b y (n + 1) v τ = ξ ↔
        (τ v = ξ.1 ∧ ∀ i, reader H d b y n (child H d v i) τ = ξ.2 i) := by
      intro τ
      constructor
      · rintro rfl; exact ⟨rfl, fun i => rfl⟩
      · rintro ⟨h1, h2⟩
        exact Prod.ext h1 (funext h2)
    have hind : ∀ τ : X → C, (if reader H d b y (n + 1) v τ = ξ then (1 : ℝ) else 0) =
        (if τ v = ξ.1 then (1 : ℝ) else 0) *
          ∏ i, (if reader H d b y n (child H d v i) τ = ξ.2 i then (1 : ℝ) else 0) := by
      intro τ
      by_cases h1 : τ v = ξ.1
      · by_cases h2 : ∀ i, reader H d b y n (child H d v i) τ = ξ.2 i
        · rw [if_pos ((hiff τ).mpr ⟨h1, h2⟩), if_pos h1,
            Finset.prod_eq_one (fun i _ => if_pos (h2 i))]
          ring
        · push Not at h2
          obtain ⟨i, hi⟩ := h2
          rw [if_neg (fun h => hi (((hiff τ).mp h).2 i)),
            Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)]
          ring
      · rw [if_neg (fun h => h1 ((hiff τ).mp h).1), if_neg h1]
        ring
    simp_rw [hind]
    have hdep_i : ∀ i ∈ (univ : Finset (Fin (down H d v).card)),
        DepOn (fun τ => if reader H d b y n (child H d v i) τ = ξ.2 i then (1 : ℝ) else 0)
          (desc H d n (child H d v i) : Set X) := by
      intro i _ τ τ' h
      dsimp only
      rw [reader_congr H d b y n _ τ τ' (fun w hw => h w hw)]
    have hprod := avg_prod (univ : Finset (Fin (down H d v).card))
      (fun i τ => if reader H d b y n (child H d v i) τ = ξ.2 i then (1 : ℝ) else 0)
      (fun i => (desc H d n (child H d v i) : Set X)) hdep_i (by
        intro i _ i' _ hii'
        exact Finset.disjoint_coe.mpr (desc_disjoint H d L hpar hv (by omega)
          (child_mem H d v i) (child_mem H d v i') (fun h => hii' (child_injective H d v h))))
    have hdep_prod : DepOn (fun τ => ∏ i,
        (if reader H d b y n (child H d v i) τ = ξ.2 i then (1 : ℝ) else 0))
          (⋃ i, (desc H d n (child H d v i) : Set X)) :=
      depOn_prod _ _ _ _ hdep_i (fun i _ => Set.subset_iUnion
        (fun i => (desc H d n (child H d v i) : Set X)) i)
    have hdisj : Disjoint ({v} : Set X) (⋃ i, (desc H d n (child H d v i) : Set X)) := by
      rw [Set.disjoint_singleton_left, Set.mem_iUnion]
      rintro ⟨i, hi⟩
      exact not_mem_desc_child H d hv (child_mem H d v i) hi
    rw [avg_mul (depOn_indicator_coord v ξ.1) hdep_prod hdisj, hprod, avg_indicator_coord,
      card_config_succ]
    have hch : ∀ i, avg (fun τ => if reader H d b y n (child H d v i) τ = ξ.2 i then (1 : ℝ) else 0)
        = 1 / (Fintype.card (tree H d b y n (child H d v i)).Configuration : ℝ) := fun i =>
      ih (child H d v i) (j + 1) (down_dist H d hv (child_mem H d v i)) (by omega) (ξ.2 i)
    simp_rw [hch]
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
    field_simp

open Classical in
theorem sum_reader (n : ℕ) (v : X) (j : ℕ) (hv : d v = j) (hjn : j + n ≤ L)
    (F : (tree H d b y n v).Configuration → ℝ) :
    ∑ τ, F (reader H d b y n v τ) =
      ((Fintype.card (X → C) : ℝ) / Fintype.card (tree H d b y n v).Configuration) *
        ∑ ξ, F ξ := by
  have h1 : ∀ τ, F (reader H d b y n v τ) =
      ∑ ξ, (if reader H d b y n v τ = ξ then (1 : ℝ) else 0) * F ξ := by
    intro τ
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ξ _
  rw [← Finset.sum_mul]
  have := avg_reader H d b y L hpar n v j hv hjn ξ
  unfold avg at this
  have hN := card_cfg_pos (X := X) (C := C)
  rw [div_eq_iff hN.ne'] at this
  rw [this]
  ring

end Push

section Weight
variable (L : ℕ)
  (hpar : ∀ (z w w' : X) (j : ℕ), H.Adj z w → H.Adj z w' → d z = ((j + 1 : ℕ) : ℕ∞) →
    d w = j → d w' = j → j + 1 ≤ L → w = w')
include hpar

theorem cw_reader (x : ℝ) : ∀ (n : ℕ) (v : X) (j : ℕ), d v = j → j + n ≤ L →
    ∀ τ : X → C, (∀ w, d w = ((j + n + 1 : ℕ) : ℕ∞) → τ w = y w) →
    (tree H d b y n v).configurationWeight x (reader H d b y n v τ) =
      ∏ u ∈ desc H d n v, (x ^ b u (τ u) * ∏ w ∈ down H d u, (if τ u = τ w then x else 1)) := by
  intro n
  induction n with
  | zero =>
    intro v j hv _ τ hτ
    show x ^ (b v (τ v) + ((down H d v).filter fun w => y w = τ v).card) *
      ∏ i : Fin 0, _ = _
    rw [Fin.prod_univ_zero, mul_one]
    simp only [desc, Finset.prod_singleton]
    rw [pow_add]
    congr 1
    have hdown : ∀ w ∈ down H d v, τ w = y w := by
      intro w hw
      apply hτ
      rw [down_dist H d hv hw]
    rw [Finset.prod_congr rfl (fun w hw => by rw [hdown w hw]), Finset.prod_ite,
      Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 2
    ext w
    simp only [mem_filter, eq_comm]
  | succ n ih =>
    intro v j hv hjn τ hτ
    show x ^ (b v (τ v)) * ∏ i, ((if τ v = (tree H d b y n (child H d v i)).rootColour
        (reader H d b y n (child H d v i) τ) then x else 1) *
        (tree H d b y n (child H d v i)).configurationWeight x
          (reader H d b y n (child H d v i) τ)) = _
    have hch : ∀ i, (tree H d b y n (child H d v i)).configurationWeight x
        (reader H d b y n (child H d v i) τ) =
        ∏ u ∈ desc H d n (child H d v i),
          (x ^ b u (τ u) * ∏ w ∈ down H d u, (if τ u = τ w then x else 1)) := by
      intro i
      apply ih (child H d v i) (j + 1) (down_dist H d hv (child_mem H d v i)) (by omega) τ
      intro w hw
      apply hτ
      rw [hw]; congr 1; omega
    simp_rw [reader_root, hch]
    rw [prod_child H d v (fun w => (if τ v = τ w then x else 1) *
      ∏ u ∈ desc H d n w, (x ^ b u (τ u) * ∏ w ∈ down H d u, (if τ u = τ w then x else 1)))]
    rw [Finset.prod_mul_distrib]
    have hdisj : ((down H d v : Set X)).PairwiseDisjoint (desc H d n) := by
      intro w hw w' hw' hne
      exact desc_disjoint H d L hpar hv (by omega) hw hw' hne
    have hnot : v ∉ (down H d v).biUnion (desc H d n) := by
      simp only [mem_biUnion, not_exists, not_and]
      intro w hw hmem
      exact not_mem_desc_child H d hv hw hmem
    simp only [desc]
    rw [Finset.prod_insert hnot, Finset.prod_biUnion hdisj]
    ring

end Weight

section Budget

theorem card_down_succ_le {p v : X} {j : ℕ} (hpv : H.Adj p v) (hp : d p = j)
    (hv : d v = ((j + 1 : ℕ) : ℕ∞)) : (down H d v).card + 1 ≤ H.degree v := by
  have hpn : p ∉ down H d v := by
    intro hm
    have := ((mem_down H d).mp hm).2
    rw [hp, hv] at this
    norm_cast at this
    omega
  have hsub : insert p (down H d v) ⊆ H.neighborFinset v := by
    intro w hw
    rw [mem_insert] at hw
    rw [SimpleGraph.mem_neighborFinset]
    rcases hw with rfl | hw
    · exact hpv.symm
    · exact ((mem_down H d).mp hw).1
  have := card_le_card hsub
  rw [card_insert_of_notMem hpn, SimpleGraph.card_neighborFinset_eq_degree] at this
  exact this

theorem card_down_le (v : X) : (down H d v).card ≤ H.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply card_le_card
  intro w hw
  rw [SimpleGraph.mem_neighborFinset]
  exact ((mem_down H d).mp hw).1

theorem sum_filter_card (v : X) :
    ∑ c, ((down H d v).filter fun w => y w = c).card = (down H d v).card :=
  (Finset.card_eq_sum_card_fiberwise (fun w _ => Finset.mem_univ (y w))).symm

theorem tree_budget (Δ : ℕ) (hdeg : ∀ v, H.degree v + ∑ c, b v c ≤ Δ) :
    ∀ (n : ℕ) (v p : X) (j : ℕ), H.Adj p v → d p = j → d v = ((j + 1 : ℕ) : ℕ∞) →
      (tree H d b y n v).DegreeBudget Δ := by
  intro n
  induction n with
  | zero =>
    intro v p j hpv hp hv
    have hc := card_down_succ_le H d hpv hp hv
    have hs := sum_filter_card H d y v
    refine ⟨?_, fun i => Fin.elim0 i⟩
    rw [Finset.sum_add_distrib, hs]
    have := hdeg v
    omega
  | succ n ih =>
    intro v p j hpv hp hv
    have hc := card_down_succ_le H d hpv hp hv
    refine ⟨?_, fun i => ?_⟩
    · have := hdeg v
      omega
    · exact ih (child H d v i) v (j + 1) ((mem_down H d).mp (child_mem H d v i)).1 hv
        (down_dist H d hv (child_mem H d v i))

end Budget

section Domain

theorem tree_sameDomain (y' : X → C) : ∀ (n : ℕ) (v : X),
    ZeroFreeness.Appendix.CLMM.SameDomain (tree H d b y n v) (tree H d b y' n v) := by
  intro n
  induction n with
  | zero =>
    intro v
    refine ZeroFreeness.Appendix.CLMM.SameDomain.node 0 _ _ Fin.elim0 Fin.elim0 ?_ (fun i => Fin.elim0 i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_filter_card, sum_filter_card]
  | succ n ih =>
    intro v
    exact ZeroFreeness.Appendix.CLMM.SameDomain.node _ (b v) (b v) _ _ rfl (fun i => ih _)

theorem tree_agreement (y' : X → C) : ∀ (n : ℕ) (v : X),
    CavityTree.Agreement n (tree H d b y n v) (tree H d b y' n v) := by
  intro n
  induction n with
  | zero =>
    intro v
    refine CavityTree.Agreement.zero _ _ rfl ?_
    show ∑ c, (b v c + ((down H d v).filter fun w => y w = c).card) =
      ∑ c, (b v c + ((down H d v).filter fun w => y' w = c).card)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_filter_card, sum_filter_card]
  | succ n ih =>
    intro v
    exact CavityTree.Agreement.succ n _ (b v) _ _ (fun i => ih _)

end Domain

section Labels

theorem levelColour_reader : ∀ (k n : ℕ) (v : X) (ℓ : (tree H d b y n v).Level k) (τ : X → C),
    (tree H d b y n v).levelColour k ℓ (reader H d b y n v τ) = τ (label H d b y n v k ℓ) := by
  intro k
  induction k with
  | zero =>
    intro n v ℓ τ
    cases n <;> rfl
  | succ k ih =>
    intro n v ℓ τ
    cases n with
    | zero => exact Fin.elim0 ℓ.1
    | succ n => exact ih n (child H d v ℓ.1) ℓ.2 τ

theorem label_surj : ∀ (n : ℕ) (v : X) (j : ℕ), d v = j → ∀ (k : ℕ) (u : X),
    u ∈ desc H d n v → d u = ((j + k : ℕ) : ℕ∞) →
      ∃ ℓ : (tree H d b y n v).Level k, label H d b y n v k ℓ = u := by
  intro n
  induction n with
  | zero =>
    intro v j hv k u hu hdu
    simp only [desc, mem_singleton] at hu
    subst hu
    rw [hv] at hdu
    have hk : k = 0 := by have := (Nat.cast_injective (R := ℕ∞)) hdu; omega
    subst hk
    exact ⟨(), rfl⟩
  | succ n ih =>
    intro v j hv k u hu hdu
    simp only [desc, mem_insert, mem_biUnion] at hu
    rcases hu with rfl | ⟨w, hw, hu⟩
    · rw [hv] at hdu
      have hk : k = 0 := by have := (Nat.cast_injective (R := ℕ∞)) hdu; omega
      subst hk
      exact ⟨(), rfl⟩
    · obtain ⟨m, _, hm⟩ := mem_desc_dist H d n w (j + 1) (down_dist H d hv hw) u hu
      rw [hm] at hdu
      have hk : k = m + 1 := by have := (Nat.cast_injective (R := ℕ∞)) hdu; omega
      subst hk
      obtain ⟨i, rfl⟩ := exists_child H d hw
      obtain ⟨ℓ', hℓ'⟩ := ih (child H d v i) (j + 1) (down_dist H d hv hw) m u hu hm
      exact ⟨⟨i, ℓ'⟩, hℓ'⟩

end Labels

section Edges

theorem enat_eq_of_add_one {e : ℕ∞} {k : ℕ} (h : e + 1 = ((k + 1 : ℕ) : ℕ∞)) : e = k := by
  induction e using ENat.recTopCoe with
  | top =>
    rw [top_add] at h
    exact absurd h.symm (ENat.natCast_ne_top _)
  | coe a =>
    norm_cast at h
    rw [show a = k by omega]

theorem enat_near {e : ℕ∞} {m : ℕ} (h1 : e ≤ (m : ℕ∞) + 1) (h2 : (m : ℕ∞) ≤ e + 1) :
    ∃ k : ℕ, e = k ∧ k ≤ m + 1 ∧ m ≤ k + 1 := by
  induction e using ENat.recTopCoe with
  | top => simp only [top_le_iff, ENat.add_eq_top, ENat.natCast_ne_top, ENat.one_ne_top,
      or_self] at h1
  | coe a =>
    refine ⟨a, rfl, ?_, ?_⟩
    · exact_mod_cast h1
    · exact_mod_cast h2

variable (L : ℕ) (x₀ : X) (hx₀ : d x₀ = 0)
  (hstep : ∀ u w, H.Adj u w → d w ≤ d u + 1)
  (hlayer : ∀ (u w : X) (j : ℕ), H.Adj u w → d u = j → d w = j → j ≤ L → False)
  (hpar : ∀ (z w w' : X) (j : ℕ), H.Adj z w → H.Adj z w' → d z = ((j + 1 : ℕ) : ℕ∞) →
    d w = j → d w' = j → j + 1 ≤ L → w = w')
include hx₀ hstep hlayer hpar

theorem desc_root_dist {u : X} (hu : u ∈ desc H d L x₀) : ∃ m, m ≤ L ∧ d u = (m : ℕ∞) := by
  obtain ⟨m, hm, h⟩ := mem_desc_dist H d L x₀ 0 (by rw [hx₀]; rfl) u hu
  exact ⟨m, hm, by rw [h]; simp⟩

theorem edge_touch {a c : X} (hac : H.Adj a c) (ha : a ∈ desc H d L x₀) :
    ∃ u w, u ∈ desc H d L x₀ ∧ w ∈ down H d u ∧ s(u, w) = s(a, c) := by
  obtain ⟨m, hmL, hdm⟩ := desc_root_dist H d L x₀ hx₀ hstep hlayer hpar ha
  have h1 : d c ≤ (m : ℕ∞) + 1 := by rw [← hdm]; exact hstep a c hac
  have h2 : (m : ℕ∞) ≤ d c + 1 := by rw [← hdm]; exact hstep c a hac.symm
  obtain ⟨k, hk, hk1, hk2⟩ := enat_near h1 h2
  rcases (by omega : k = m + 1 ∨ k = m ∨ k + 1 = m) with hkm | hkm | hkm
  · refine ⟨a, c, ha, (mem_down H d).mpr ⟨hac, ?_⟩, rfl⟩
    rw [hk, hdm, hkm]; push_cast; rfl
  · exact (hlayer a c m hac hdm (by rw [hk, hkm]) hmL).elim
  · have hne : a ≠ x₀ := by
      intro h
      rw [h, hx₀] at hdm
      have : m = 0 := by exact_mod_cast hdm.symm
      omega
    obtain ⟨p, hp, hap⟩ := parent_exists H d L x₀ a ha hne
    have hdp : d p = k := by
      apply enat_eq_of_add_one
      rw [← ((mem_down H d).mp hap).2, hdm, hkm]
    have hdak : d a = ((k + 1 : ℕ) : ℕ∞) := by rw [hdm, hkm]
    have hpc : p = c := hpar a p c k ((mem_down H d).mp hap).1.symm hac hdak hdp hk (by omega)
    subst hpc
    exact ⟨p, a, hp, hap, Sym2.eq_swap⟩

open Classical in
theorem prod_edges_split (E : Finset (Sym2 X)) (hE : ∀ e, e ∈ E ↔ e ∈ H.edgeSet)
    (φ : Sym2 X → ℝ) :
    ∏ e ∈ E, φ e = (∏ u ∈ desc H d L x₀, ∏ w ∈ down H d u, φ s(u, w)) *
      ∏ e ∈ E.filter (fun e => ∀ z ∈ e, z ∉ desc H d L x₀), φ e := by
  set U := desc H d L x₀ with hU
  rw [← Finset.prod_filter_not_mul_prod_filter E (fun e => ∀ z ∈ e, z ∉ U)]
  congr 1
  rw [← Finset.prod_sigma U (down H d) (fun q => φ s(q.1, q.2))]
  symm
  apply Finset.prod_bij (fun q _ => s(q.1, q.2))
  · intro q hq
    rw [Finset.mem_sigma] at hq
    rw [Finset.mem_filter, hE]
    refine ⟨((mem_down H d).mp hq.2).1, ?_⟩
    intro hall
    exact hall q.1 (Sym2.mem_mk_left _ _) hq.1
  · intro q hq q' hq' heq
    rw [Finset.mem_sigma] at hq hq'
    obtain ⟨u, w⟩ := q
    obtain ⟨u', w'⟩ := q'
    simp only at hq hq' heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1; subst h2; rfl
    · exfalso
      subst h1; subst h2
      obtain ⟨m, _, hm⟩ := desc_root_dist H d L x₀ hx₀ hstep hlayer hpar hq.1
      have e1 := ((mem_down H d).mp hq.2).2
      have e2 := ((mem_down H d).mp hq'.2).2
      rw [hm, e1, hm] at e2
      norm_cast at e2
      omega
  · intro e he
    rw [Finset.mem_filter, hE] at he
    obtain ⟨heE, htouch⟩ := he
    induction e using Sym2.ind with
    | _ a c =>
      have hac : H.Adj a c := heE
      push Not at htouch
      obtain ⟨z, hz, hzU⟩ := htouch
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · obtain ⟨u, w, hu, hw, heq⟩ := edge_touch H d L x₀ hx₀ hstep hlayer hpar hac hzU
        exact ⟨⟨u, w⟩, Finset.mem_sigma.mpr ⟨hu, hw⟩, heq⟩
      · obtain ⟨u, w, hu, hw, heq⟩ := edge_touch H d L x₀ hx₀ hstep hlayer hpar hac.symm hzU
        exact ⟨⟨u, w⟩, Finset.mem_sigma.mpr ⟨hu, hw⟩, heq.trans Sym2.eq_swap⟩
  · intro q _
    rfl

end Edges

section Global
variable (I : PottsCI.PinningData X C) [DecidableRel I.graph.Adj] (L : ℕ) (x₀ : X)

def fibP (y' τ : X → C) : Prop := ∀ w, d w = ((L + 1 : ℕ) : ℕ∞) → τ w = y' w

open Classical in
def extW (x : ℝ) (τ : X → C) : ℝ :=
  (∏ u ∈ (desc I.graph d L x₀)ᶜ, x ^ I.boundaryCount u (τ u)) *
    ∏ e ∈ univ.filter (fun e => e ∈ I.graph.edgeSet ∧ ∀ z ∈ e, z ∉ desc I.graph d L x₀),
      PottsCI.PinningData.edgeFactor x τ e

theorem extW_depOn (x : ℝ) :
    DepOn (extW d I L x₀ x) ((desc I.graph d L x₀ : Set X))ᶜ := by
  intro τ τ' h
  unfold extW
  congr 1
  · apply Finset.prod_congr rfl
    intro u hu
    rw [h u (by simpa only [Set.mem_compl_iff, SetLike.mem_coe, mem_compl] using hu)]
  · apply Finset.prod_congr rfl
    intro e he
    rw [Finset.mem_filter] at he
    induction e using Sym2.ind with
    | _ a c =>
      have ha := he.2.2 a (Sym2.mem_mk_left a c)
      have hc := he.2.2 c (Sym2.mem_mk_right a c)
      rw [PottsCI.PinningData.edgeFactor_mk, PottsCI.PinningData.edgeFactor_mk,
        h a (by simpa only [Set.mem_compl_iff, SetLike.mem_coe] using ha),
            h c (by simpa only [Set.mem_compl_iff, SetLike.mem_coe] using hc)]

variable (hx₀ : d x₀ = 0)
  (hstep : ∀ u w, I.graph.Adj u w → d w ≤ d u + 1)
  (hlayer : ∀ (u w : X) (j : ℕ), I.graph.Adj u w → d u = j → d w = j → j ≤ L → False)
  (hpar : ∀ (z w w' : X) (j : ℕ), I.graph.Adj z w → I.graph.Adj z w' →
    d z = ((j + 1 : ℕ) : ℕ∞) → d w = j → d w' = j → j + 1 ≤ L → w = w')
include hx₀ hstep hlayer hpar

theorem weight_eq (x : ℝ) (τ : X → C) (hτ : fibP d L y τ) :
    I.weight x τ = extW d I L x₀ x τ *
      (tree I.graph d I.boundaryCount y L x₀).configurationWeight x
        (reader I.graph d I.boundaryCount y L x₀ τ) := by
  classical
  have hx₀' : d x₀ = ((0 : ℕ) : ℕ∞) := by rw [hx₀]; rfl
  rw [cw_reader I.graph d I.boundaryCount y L hpar x L x₀ 0 hx₀' (by omega) τ
    (fun w hw => hτ w (by rw [hw]; congr 1; omega))]
  have hw : I.weight x τ = (∏ u, x ^ I.boundaryCount u (τ u)) *
      ∏ e ∈ univ.filter (fun e => e ∈ I.graph.edgeSet), PottsCI.PinningData.edgeFactor x τ e := by
    unfold PottsCI.PinningData.weight
    congr 1
    apply Finset.prod_congr _ (fun _ _ => rfl)
    ext e; simp only [SimpleGraph.mem_edgeFinset, mem_filter, mem_univ, true_and]
  rw [hw]
  unfold extW
  rw [prod_edges_split I.graph d L x₀ hx₀ hstep hlayer hpar _
    (fun e => by simp only [mem_filter, mem_univ, true_and]) (PottsCI.PinningData.edgeFactor x τ)]
  rw [← Finset.prod_mul_prod_compl (desc I.graph d L x₀)
    (fun u => x ^ I.boundaryCount u (τ u))]
  rw [Finset.prod_mul_distrib]
  have hfilt : (univ.filter (fun e => e ∈ I.graph.edgeSet)).filter
      (fun e => ∀ z ∈ e, z ∉ desc I.graph d L x₀) =
      univ.filter (fun e => e ∈ I.graph.edgeSet ∧ ∀ z ∈ e, z ∉ desc I.graph d L x₀) := by
    rw [Finset.filter_filter]
  rw [hfilt]
  have hedge : ∏ u ∈ desc I.graph d L x₀, ∏ w ∈ down I.graph d u,
      PottsCI.PinningData.edgeFactor x τ s(u, w) =
      ∏ u ∈ desc I.graph d L x₀, ∏ w ∈ down I.graph d u, (if τ u = τ w then x else 1) := rfl
  rw [hedge]
  ring

open Classical in
theorem sum_factor (G1 : (X → C) → ℝ)
    (hG1 : DepOn G1 ((desc I.graph d L x₀ : Set X))ᶜ) (x : ℝ)
    (F : (tree I.graph d I.boundaryCount y L x₀).Configuration → ℝ) :
    ∑ τ, (if fibP d L y τ then G1 τ * extW d I L x₀ x τ else 0) *
        F (reader I.graph d I.boundaryCount y L x₀ τ) =
      (∑ τ, if fibP d L y τ then G1 τ * extW d I L x₀ x τ else 0) * (∑ ξ, F ξ) /
        Fintype.card (tree I.graph d I.boundaryCount y L x₀).Configuration := by
  classical
  set U := desc I.graph d L x₀
  have hfib : DepOn (fun τ => if fibP d L y τ then G1 τ * extW d I L x₀ x τ else 0)
      ((U : Set X))ᶜ := by
    intro τ τ' h
    have hiff : fibP d L y τ ↔ fibP d L y τ' := by
      have hw : ∀ w, d w = ((L + 1 : ℕ) : ℕ∞) → τ w = τ' w := by
        intro w hw
        apply h w
        intro hwU
        obtain ⟨m, hm, hdm⟩ := desc_root_dist I.graph d L x₀ hx₀ hstep hlayer hpar hwU
        rw [hdm] at hw
        have := (Nat.cast_injective (R := ℕ∞)) hw
        omega
      constructor
      · intro hf w hw'; rw [← hw w hw']; exact hf w hw'
      · intro hf w hw'; rw [hw w hw']; exact hf w hw'
    simp only [hiff, hG1 τ τ' h, extW_depOn d I L x₀ x τ τ' h]
  have hread : DepOn (fun τ => F (reader I.graph d I.boundaryCount y L x₀ τ))
      ((U : Set X))ᶜᶜ := by
    intro τ τ' h
    simp only [compl_compl] at h
    dsimp only
    rw [reader_congr I.graph d I.boundaryCount y L x₀ τ τ' (fun w hw => h w hw)]
  have hx₀' : d x₀ = ((0 : ℕ) : ℕ∞) := by rw [hx₀]; rfl
  have hind := sum_mul_sum_indep _ _ _ hfib hread
  rw [sum_reader I.graph d I.boundaryCount y L hpar L x₀ 0 hx₀' (by omega) F] at hind
  have hN := card_cfg_pos (X := X) (C := C)
  have hc : (0 : ℝ) < Fintype.card (tree I.graph d I.boundaryCount y L x₀).Configuration := by
    exact_mod_cast Fintype.card_pos
  rw [eq_div_iff hc.ne']
  set S1 := ∑ τ, (if fibP d L y τ then G1 τ * extW d I L x₀ x τ else 0) *
    F (reader I.graph d I.boundaryCount y L x₀ τ)
  set S2 := ∑ τ, if fibP d L y τ then G1 τ * extW d I L x₀ x τ else 0
  set S3 := ∑ ξ, F ξ
  set M := (Fintype.card (tree I.graph d I.boundaryCount y L x₀).Configuration : ℝ)
  set N := (Fintype.card (X → C) : ℝ)
  have := hind
  field_simp at this
  linarith

end Global

end TreeBuild
theorem ratio_cancel {X S r N : ℝ} (hS : S ≠ 0) (hr : r ≠ 0) (hN : N ≠ 0) :
    (X * r / N) / (S * r / N) = X / S := by
  field_simp

section Assembly
variable {C : Type v} [Fintype C] [DecidableEq C] [Nonempty C]
variable {O : Type u} [Fintype O] [DecidableEq O]
variable (I : PottsCI.PinningData (Option O) C) [DecidableRel I.graph.Adj]
  (d : Option O → ℕ∞) (L : ℕ)

def cz : C := Classical.arbitrary C

def proj (τ : Option O → C) : Option O → C :=
  fun v => if d v = ((L + 1 : ℕ) : ℕ∞) then τ v else cz

def fw (x : ℝ) (c : C) (τ : Option O → C) : ℝ := if τ none = c then I.weight x τ else 0

def obsv (o : O) (τ : Option O → C) : C := τ (some o)

def vmass (x : ℝ) (y : Option O → C) (c : C) (v : Option O) (c' : C) : ℝ :=
  ∑ τ, if proj d L τ = y ∧ τ v = c' then fw I x c τ else 0

theorem proj_idem (τ : Option O → C) : proj d L (proj d L τ) = proj d L τ := by
  funext v
  unfold proj
  split_ifs <;> rfl

theorem proj_eq_iff {y : Option O → C} (hy : proj d L y = y) (τ : Option O → C) :
    proj d L τ = y ↔ fibP d L y τ := by
  constructor
  · rintro rfl w hw
    unfold proj
    rw [if_pos hw]
  · intro h
    rw [← hy]
    funext v
    unfold proj
    split_ifs with hv
    · exact h v hv
    · rfl

theorem proj_fixed_of_eq {y τ : Option O → C} (h : proj d L τ = y) : proj d L y = y := by
  rw [← h, proj_idem]

theorem fibMass_eq_zero_of_not_fixed (x : ℝ) (c : C) {y : Option O → C}
    (hy : proj d L y ≠ y) : fibMass (fw I x c) (proj d L) y = 0 := by
  unfold fibMass
  apply Finset.sum_eq_zero
  intro τ _
  rw [if_neg]
  intro h
  exact hy (proj_fixed_of_eq d L h)

theorem fw_nonneg {x : ℝ} (hx : 0 ≤ x) (c : C) (τ : Option O → C) : 0 ≤ fw I x c τ := by
  unfold fw
  split_ifs
  · exact I.weight_nonneg hx τ
  · exact le_rfl

theorem sum_fw_pos {x : ℝ} (hx : 0 < x) (c : C) : 0 < ∑ τ, fw I x c τ := by
  classical
  let τ0 : Option O → C := fun v => c
  have hle := Finset.single_le_sum (f := fw I x c) (fun τ _ => fw_nonneg I hx.le c τ)
    (Finset.mem_univ τ0)
  have : fw I x c τ0 = I.weight x τ0 := by unfold fw; rw [if_pos rfl]
  rw [this] at hle
  exact lt_of_lt_of_le (I.weight_pos hx τ0) hle

theorem extW_pos {x : ℝ} (hx : 0 < x) (τ : Option O → C) (x₀ : Option O) :
    0 < extW d I L x₀ x τ := by
  unfold extW
  apply mul_pos (Finset.prod_pos fun u _ => pow_pos hx _)
  apply Finset.prod_pos
  intro e _
  induction e using Sym2.ind with
  | _ a c =>
    rw [PottsCI.PinningData.edgeFactor_mk]
    split_ifs
    · exact hx
    · exact one_pos

open Classical in
def Sfib (x : ℝ) (y : Option O → C) : ℝ :=
  ∑ τ, if fibP d L y τ then 1 * extW d I L none x τ else 0

open Classical in
theorem Sfib_pos {x : ℝ} (hx : 0 < x) (y : Option O → C) : 0 < Sfib I d L x y := by
  unfold Sfib
  have hyy : fibP d L y y := fun w _ => rfl
  have hnn : ∀ τ ∈ (univ : Finset (Option O → C)),
      0 ≤ (if fibP d L y τ then 1 * extW d I L none x τ else 0) := by
    intro τ _
    by_cases h : fibP d L y τ
    · rw [if_pos h, one_mul]; exact (extW_pos I d L hx τ none).le
    · rw [if_neg h]
  calc (0 : ℝ) < extW d I L none x y := extW_pos I d L hx y none
    _ = (if fibP d L y y then 1 * extW d I L none x y else 0) := by rw [if_pos hyy, one_mul]
    _ ≤ _ := Finset.single_le_sum (f := fun τ => if fibP d L y τ then 1 * extW d I L none x τ else 0)
        hnn (Finset.mem_univ y)

def rootInd (t : CavityTree C) (x : ℝ) (c : C) (ξ : t.Configuration) : ℝ :=
  (if t.rootColour ξ = c then 1 else 0) * t.configurationWeight x ξ

def levelInd (t : CavityTree C) (x : ℝ) (c : C) (k : ℕ) (ℓ : t.Level k) (c' : C)
    (ξ : t.Configuration) : ℝ :=
  (if t.rootColour ξ = c then 1 else 0) *
    ((if t.levelColour k ℓ ξ = c' then 1 else 0) * t.configurationWeight x ξ)

theorem sum_rootInd (t : CavityTree C) (x : ℝ) (c : C) :
    ∑ ξ, rootInd t x c ξ = t.rootWeight x c := by
  unfold rootInd CavityTree.rootWeight
  apply Finset.sum_congr rfl
  intro ξ _
  split_ifs <;> ring

theorem sum_levelInd {x : ℝ} (hx : 0 < x) (t : CavityTree C) (c : C) (k : ℕ) (ℓ : t.Level k)
    (c' : C) :
    ∑ ξ, levelInd t x c k ℓ c' ξ =
      t.levelMarginal k (t.rootConditionalLaw x hx c) ℓ c' * t.rootWeight x c := by
  have hr := (CavityTree.rootWeight_pos hx t c).ne'
  unfold levelInd CavityTree.levelMarginal CavityTree.rootConditionalLaw
  simp only
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ξ _
  split_ifs <;> simp only [one_mul, div_mul_cancel₀ _ hr, zero_mul, mul_zero, zero_div]

section Hyp
variable (hx₀ : d none = 0)
  (hstep : ∀ u w, I.graph.Adj u w → d w ≤ d u + 1)
  (hlayer : ∀ (u w : Option O) (j : ℕ), I.graph.Adj u w → d u = j → d w = j → j ≤ L → False)
  (hpar : ∀ (z w w' : Option O) (j : ℕ), I.graph.Adj z w → I.graph.Adj z w' →
    d z = ((j + 1 : ℕ) : ℕ∞) → d w = j → d w' = j → j + 1 ≤ L → w = w')
include hx₀ hstep hlayer hpar

open Classical in
theorem fibMass_fixed {x : ℝ} (y : Option O → C) (hy : proj d L y = y) (c : C) :
    fibMass (fw I x c) (proj d L) y =
      Sfib I d L x y * (tree I.graph d I.boundaryCount y L none).rootWeight x c /
        (Fintype.card (tree I.graph d I.boundaryCount y L none).Configuration : ℝ) := by
  have hpt : ∀ τ, (if proj d L τ = y then fw I x c τ else 0) =
      (if fibP d L y τ then (fun _ => (1 : ℝ)) τ * extW d I L none x τ else 0) *
        rootInd (tree I.graph d I.boundaryCount y L none) x c
          (reader I.graph d I.boundaryCount y L none τ) := by
    intro τ
    by_cases hf : fibP d L y τ
    · rw [if_pos ((proj_eq_iff d L hy τ).mpr hf), if_pos hf]
      unfold rootInd fw
      rw [reader_root, weight_eq d y I L none hx₀ hstep hlayer hpar x τ hf]
      split_ifs <;> ring
    · rw [if_neg (fun h => hf ((proj_eq_iff d L hy τ).mp h)), if_neg hf, zero_mul]
  calc fibMass (fw I x c) (proj d L) y
      = ∑ τ, (if fibP d L y τ then (fun _ => (1 : ℝ)) τ * extW d I L none x τ else 0) *
          rootInd (tree I.graph d I.boundaryCount y L none) x c
            (reader I.graph d I.boundaryCount y L none τ) :=
        Finset.sum_congr rfl (fun τ _ => hpt τ)
    _ = _ := sum_factor d y I L none hx₀ hstep hlayer hpar (fun _ => 1) (fun _ _ _ => rfl) x _
    _ = _ := by rw [sum_rootInd]; rfl

open Classical in
theorem vmass_label {x : ℝ} (y : Option O → C) (hy : proj d L y = y) (c c' : C) (r : ℕ)
    (ℓ : (tree I.graph d I.boundaryCount y L none).Level r) :
    vmass I d L x y c (label I.graph d I.boundaryCount y L none r ℓ) c' =
      Sfib I d L x y * (∑ ξ, levelInd (tree I.graph d I.boundaryCount y L none) x c r ℓ c' ξ) /
        (Fintype.card (tree I.graph d I.boundaryCount y L none).Configuration : ℝ) := by
  have hpt : ∀ τ, (if proj d L τ = y ∧ τ (label I.graph d I.boundaryCount y L none r ℓ) = c'
      then fw I x c τ else 0) =
      (if fibP d L y τ then (fun _ => (1 : ℝ)) τ * extW d I L none x τ else 0) *
        levelInd (tree I.graph d I.boundaryCount y L none) x c r ℓ c'
          (reader I.graph d I.boundaryCount y L none τ) := by
    intro τ
    by_cases hf : fibP d L y τ
    · rw [if_pos hf]
      unfold levelInd fw
      rw [reader_root, levelColour_reader, weight_eq d y I L none hx₀ hstep hlayer hpar x τ hf]
      have hp : proj d L τ = y := (proj_eq_iff d L hy τ).mpr hf
      simp only [hp, true_and]
      split_ifs <;> ring
    · rw [if_neg (fun h => hf ((proj_eq_iff d L hy τ).mp h.1)), if_neg hf, zero_mul]
  calc vmass I d L x y c (label I.graph d I.boundaryCount y L none r ℓ) c'
      = ∑ τ, (if fibP d L y τ then (fun _ => (1 : ℝ)) τ * extW d I L none x τ else 0) *
          levelInd (tree I.graph d I.boundaryCount y L none) x c r ℓ c'
            (reader I.graph d I.boundaryCount y L none τ) :=
        Finset.sum_congr rfl (fun τ _ => hpt τ)
    _ = _ := sum_factor d y I L none hx₀ hstep hlayer hpar (fun _ => 1) (fun _ _ _ => rfl) x _
    _ = _ := rfl

open Classical in
theorem vmass_out {x : ℝ} (y : Option O → C) (hy : proj d L y = y) (c c' : C) (v : Option O)
    (hv : v ∉ desc I.graph d L none) :
    vmass I d L x y c v c' =
      (∑ τ, if fibP d L y τ then (fun τ : Option O → C => if τ v = c' then (1 : ℝ) else 0) τ *
        extW d I L none x τ else 0) *
        (tree I.graph d I.boundaryCount y L none).rootWeight x c /
        (Fintype.card (tree I.graph d I.boundaryCount y L none).Configuration : ℝ) := by
  have hpt : ∀ τ, (if proj d L τ = y ∧ τ v = c' then fw I x c τ else 0) =
      (if fibP d L y τ then (fun τ : Option O → C => if τ v = c' then (1 : ℝ) else 0) τ *
        extW d I L none x τ else 0) *
        rootInd (tree I.graph d I.boundaryCount y L none) x c
          (reader I.graph d I.boundaryCount y L none τ) := by
    intro τ
    by_cases hf : fibP d L y τ
    · rw [if_pos hf]
      unfold rootInd fw
      rw [reader_root, weight_eq d y I L none hx₀ hstep hlayer hpar x τ hf]
      have hp : proj d L τ = y := (proj_eq_iff d L hy τ).mpr hf
      simp only [hp, true_and]
      split_ifs <;> ring
    · rw [if_neg (fun h => hf ((proj_eq_iff d L hy τ).mp h.1)), if_neg hf, zero_mul]
  have hG1 : DepOn (fun τ : Option O → C => if τ v = c' then (1 : ℝ) else 0)
      ((desc I.graph d L none : Set (Option O)))ᶜ := by
    intro τ τ' h
    dsimp only
    rw [h v (by simpa only [Set.mem_compl_iff, SetLike.mem_coe] using hv)]
  calc vmass I d L x y c v c'
      = ∑ τ, (if fibP d L y τ then (fun τ : Option O → C => if τ v = c' then (1 : ℝ) else 0) τ *
          extW d I L none x τ else 0) *
          rootInd (tree I.graph d I.boundaryCount y L none) x c
            (reader I.graph d I.boundaryCount y L none τ) :=
        Finset.sum_congr rfl (fun τ _ => hpt τ)
    _ = _ := sum_factor d y I L none hx₀ hstep hlayer hpar _ hG1 x _
    _ = _ := by rw [sum_rootInd]

theorem local_tv (Δ : ℕ) {x : ℝ} (hx : 0 < x) (A ρ : ℝ)
    (hTID : ZeroFreeness.Appendix.CLMM.TreeTID (C := C) Δ x hx A ρ) (k r : ℕ) (hL : L = k + 1)
    (hrL : r + 1 ≤ L) (hdegI : ∀ v, I.graph.degree v + ∑ c, I.boundaryCount v c ≤ Δ)
    (a b : C) (y : Option O → C) (hPa : 0 < fibMass (fw I x a) (proj d L) y) :
    ∑ o ∈ univ.filter (fun o : O => d (some o) = ((r + 1 : ℕ) : ℕ∞)),
      (1/2 : ℝ) * ∑ c', |condMass (fw I x a) (proj d L) obsv y o c' -
        condMass (fw I x b) (proj d L) obsv y o c'| ≤ A * ρ ^ (r + 1) := by
  classical
  have hy : proj d L y = y := by
    by_contra h
    rw [fibMass_eq_zero_of_not_fixed I d L x a h] at hPa
    exact lt_irrefl _ hPa
  have hcard : (0 : ℝ) < Fintype.card (tree I.graph d I.boundaryCount y L none).Configuration := by
    exact_mod_cast Fintype.card_pos
  have hS := Sfib_pos I d L hx y
  have hrw : ∀ c, 0 < (tree I.graph d I.boundaryCount y L none).rootWeight x c :=
    fun c => CavityTree.rootWeight_pos hx _ c
  have hin : ∀ (ℓ : (tree I.graph d I.boundaryCount y L none).Level (r + 1)) (c c' : C),
      vmass I d L x y c (label I.graph d I.boundaryCount y L none (r + 1) ℓ) c' /
        fibMass (fw I x c) (proj d L) y =
      (tree I.graph d I.boundaryCount y L none).levelMarginal (r + 1)
        ((tree I.graph d I.boundaryCount y L none).rootConditionalLaw x hx c) ℓ c' := by
    intro ℓ c c'
    rw [vmass_label I d L hx₀ hstep hlayer hpar y hy c c' (r + 1) ℓ,
      fibMass_fixed I d L hx₀ hstep hlayer hpar y hy c, sum_levelInd hx]
    have h1 := hS.ne'
    have h2 := (hrw c).ne'
    have h3 := hcard.ne'
    field_simp
  have hout : ∀ v, v ∉ desc I.graph d L none → ∀ c',
      vmass I d L x y a v c' / fibMass (fw I x a) (proj d L) y =
        vmass I d L x y b v c' / fibMass (fw I x b) (proj d L) y := by
    intro v hv c'
    rw [vmass_out I d L hx₀ hstep hlayer hpar y hy a c' v hv,
      vmass_out I d L hx₀ hstep hlayer hpar y hy b c' v hv,
      fibMass_fixed I d L hx₀ hstep hlayer hpar y hy a,
      fibMass_fixed I d L hx₀ hstep hlayer hpar y hy b,
      ratio_cancel hS.ne' (hrw a).ne' hcard.ne', ratio_cancel hS.ne' (hrw b).ne' hcard.ne']
  let g : Option O → ℝ := fun v => (1/2 : ℝ) * ∑ c', |vmass I d L x y a v c' /
    fibMass (fw I x a) (proj d L) y - vmass I d L x y b v c' / fibMass (fw I x b) (proj d L) y|
  have hg0 : ∀ v, 0 ≤ g v := fun v =>
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun c' _ => abs_nonneg _)
  have hgout : ∀ v, v ∉ desc I.graph d L none → g v = 0 := by
    intro v hv
    simp only [g, hout v hv, sub_self, abs_zero, Finset.sum_const_zero, mul_zero]
  have hgin : ∀ ℓ : (tree I.graph d I.boundaryCount y L none).Level (r + 1),
      g (label I.graph d I.boundaryCount y L none (r + 1) ℓ) =
      (1/2 : ℝ) * ∑ c', |(tree I.graph d I.boundaryCount y L none).levelMarginal (r + 1)
        ((tree I.graph d I.boundaryCount y L none).rootConditionalLaw x hx a) ℓ c' -
        (tree I.graph d I.boundaryCount y L none).levelMarginal (r + 1)
        ((tree I.graph d I.boundaryCount y L none).rootConditionalLaw x hx b) ℓ c'| := by
    intro ℓ
    simp only [g, hin]
  set Sites := univ.filter (fun o : O => d (some o) = ((r + 1 : ℕ) : ℕ∞))
  have hsub : (Sites.filter (fun o => some o ∈ desc I.graph d L none)).map
      Function.Embedding.some ⊆ univ.image (label I.graph d I.boundaryCount y L none (r + 1)) := by
    intro v hv
    rw [Finset.mem_map] at hv
    obtain ⟨o, ho, rfl⟩ := hv
    rw [Finset.mem_filter, Finset.mem_filter] at ho
    obtain ⟨ℓ, hℓ⟩ := label_surj I.graph d I.boundaryCount y L none 0 (by rw [hx₀]; rfl) (r + 1)
      (some o) ho.2 (by rw [ho.1.2]; congr 1; omega)
    exact Finset.mem_image.mpr ⟨ℓ, Finset.mem_univ _, hℓ⟩
  have hTV := (tree I.graph d I.boundaryCount y L none).levelTotalVariation x hx (r + 1) a b
  calc ∑ o ∈ Sites, (1/2 : ℝ) * ∑ c', |condMass (fw I x a) (proj d L) obsv y o c' -
        condMass (fw I x b) (proj d L) obsv y o c'|
      = ∑ o ∈ Sites, g (some o) := rfl
    _ = ∑ o ∈ Sites.filter (fun o => some o ∈ desc I.graph d L none), g (some o) := by
      refine (Finset.sum_filter_of_ne (fun o _ h => ?_)).symm
      by_contra hn
      exact h (hgout _ hn)
    _ = ∑ v ∈ (Sites.filter (fun o => some o ∈ desc I.graph d L none)).map
          Function.Embedding.some, g v := (Finset.sum_map _ Function.Embedding.some g).symm
    _ ≤ ∑ v ∈ univ.image (label I.graph d I.boundaryCount y L none (r + 1)), g v :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hg0 v)
    _ ≤ ∑ ℓ, g (label I.graph d I.boundaryCount y L none (r + 1) ℓ) :=
      Finset.sum_image_le_of_nonneg (fun v _ => hg0 v)
    _ = (tree I.graph d I.boundaryCount y L none).levelTotalVariation x hx (r + 1) a b := by
      unfold CavityTree.levelTotalVariation
      apply Finset.sum_congr rfl
      intro ℓ _
      rw [hgin ℓ]
    _ ≤ A * ρ ^ (r + 1) := by
      subst hL
      exact hTID (down I.graph d none).card (I.boundaryCount none)
        (fun i => tree I.graph d I.boundaryCount y k (child I.graph d none i))
        (by have := card_down_le I.graph d none; have := hdegI none; omega)
        (fun i => tree_budget I.graph d I.boundaryCount y Δ hdegI k _ none 0
          ((mem_down I.graph d).mp (child_mem I.graph d none i)).1 (by rw [hx₀]; rfl)
          (down_dist I.graph d (by rw [hx₀]; rfl) (child_mem I.graph d none i)))
        r a b

theorem tv_bound (Δ : ℕ) {x : ℝ} (hx : 0 < x) (B ρ : ℝ) (K₀ : ℕ)
    (hRel : ZeroFreeness.Appendix.CLMM.TreeRelative (C := C) Δ x B ρ K₀) (k : ℕ) (hL : L = k + 1)
    (hK₀ : K₀ ≤ k + 2) (hB : 0 < B) (hρ : 0 < ρ) (hε1 : B * ρ ^ (k + 2) ≤ 1)
    (hdegI : ∀ v, I.graph.degree v + ∑ c, I.boundaryCount v c ≤ Δ) (a b : C) :
    (1/2 : ℝ) * ∑ y, |fibMass (fw I x a) (proj d L) y / ∑ τ, fw I x a τ -
      fibMass (fw I x b) (proj d L) y / ∑ τ, fw I x b τ| ≤ 2 * (B * ρ ^ (k + 2)) := by
  classical
  let P : (Option O → C) → C → ℝ := fun y c => (tree I.graph d I.boundaryCount y L none).probability x c
  let w : (Option O → C) → ℝ := fun y => if proj d L y = y then
    Sfib I d L x y * (tree I.graph d I.boundaryCount y L none).partition x /
      (Fintype.card (tree I.graph d I.boundaryCount y L none).Configuration : ℝ) else 0
  have hfac : ∀ y c, fibMass (fw I x c) (proj d L) y = P y c * w y := by
    intro y c
    by_cases hy : proj d L y = y
    · rw [fibMass_fixed I d L hx₀ hstep hlayer hpar y hy c]
      simp only [P, w, if_pos hy]
      rw [CavityTree.probability_eq_gibbs hx]
      have h1 := ((tree I.graph d I.boundaryCount y L none).partition_pos hx).ne'
      have h2 : (Fintype.card (tree I.graph d I.boundaryCount y L none).Configuration : ℝ) ≠ 0 := by
        exact_mod_cast Fintype.card_ne_zero
      field_simp
    · rw [fibMass_eq_zero_of_not_fixed I d L x c hy]
      simp only [w, if_neg hy, mul_zero]
  have hsum : ∀ c, ∑ τ, fw I x c τ = ∑ y, P y c * w y := by
    intro c
    rw [← sum_fibMass (fw I x c) (proj d L)]
    exact Finset.sum_congr rfl (fun y _ => hfac y c)
  have hP : ∀ y c, 0 < P y c := by
    intro y c
    simp only [P]
    rw [CavityTree.probability_eq_gibbs hx]
    exact div_pos (CavityTree.rootWeight_pos hx _ c) (CavityTree.partition_pos hx _)
  have hw : ∀ y, 0 ≤ w y := by
    intro y
    simp only [w]
    split_ifs
    · apply div_nonneg (mul_nonneg (Sfib_pos I d L hx y).le
        (CavityTree.partition_pos hx _).le) (Nat.cast_nonneg _)
    · exact le_rfl
  have hW : 0 < ∑ y, w y := by
    let y0 := proj d L (fun _ => (cz : C))
    have hy0 : proj d L y0 = y0 := proj_idem d L _
    have hpos : 0 < w y0 := by
      simp only [w, if_pos hy0]
      apply div_pos (mul_pos (Sfib_pos I d L hx y0) (CavityTree.partition_pos hx _))
      exact_mod_cast Fintype.card_pos
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun y _ => hw y) (Finset.mem_univ y0))
  have hratio : ∀ y y' c, |P y c / P y' c - 1| ≤ B * ρ ^ (k + 2) := by
    intro y y' c
    subst hL
    have hroot : (down I.graph d none).card + ∑ c, I.boundaryCount none c ≤ Δ := by
      have := card_down_le I.graph d none; have := hdegI none; omega
    have hch : ∀ z : Option O → C, ∀ i, (tree I.graph d I.boundaryCount z k
        (child I.graph d none i)).DegreeBudget Δ := fun z i =>
      tree_budget I.graph d I.boundaryCount z Δ hdegI k _ none 0
        ((mem_down I.graph d).mp (child_mem I.graph d none i)).1 (by rw [hx₀]; rfl)
        (down_dist I.graph d (by rw [hx₀]; rfl) (child_mem I.graph d none i))
    exact hRel k hK₀ (down I.graph d none).card (I.boundaryCount none)
      (fun i => tree I.graph d I.boundaryCount y k (child I.graph d none i))
      (fun i => tree I.graph d I.boundaryCount y' k (child I.graph d none i))
      (fun i => tree_sameDomain I.graph d I.boundaryCount y y' k _)
      (fun i => tree_agreement I.graph d I.boundaryCount y y' k _)
      hroot (hch y) (hch y') c
  have hmain := lemma520_abstract P w hP hw hW (B * ρ ^ (k + 2))
    (mul_nonneg hB.le (pow_nonneg hρ.le _)) hε1 hratio a b
  simp_rw [hfac, hsum]
  exact hmain

theorem main_bound (Δ : ℕ) {x : ℝ} (hx : 0 < x) (A B ρ : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hρ : 0 < ρ) (K₀ : ℕ)
    (hTID : ZeroFreeness.Appendix.CLMM.TreeTID (C := C) Δ x hx A ρ)
    (hRel : ZeroFreeness.Appendix.CLMM.TreeRelative (C := C) Δ x B ρ K₀)
    (k r : ℕ) (hL : L = k + 1) (hrL : r + 1 ≤ L) (hK₀ : K₀ ≤ k + 2)
    (hε1 : B * ρ ^ (k + 2) ≤ 1)
    (hdegI : ∀ v, I.graph.degree v + ∑ c, I.boundaryCount v c ≤ Δ) (a b : C) :
    ∑ o ∈ univ.filter (fun o : O => d (some o) = ((r + 1 : ℕ) : ℕ∞)),
      (1/2 : ℝ) * ∑ c, |siteMass (fw I x a) obsv o c - siteMass (fw I x b) obsv o c| ≤
      ((univ.filter (fun o : O => d (some o) = ((r + 1 : ℕ) : ℕ∞))).card : ℝ) *
        (2 * (B * ρ ^ (k + 2))) + A * ρ ^ (r + 1) := by
  classical
  have hfa := sum_fw_pos I hx a
  have hfb := sum_fw_pos I hx b
  have h519 := lemma519_abstract
    (fun y => fibMass (fw I x a) (proj d L) y / ∑ τ, fw I x a τ)
    (fun y => fibMass (fw I x b) (proj d L) y / ∑ τ, fw I x b τ)
    (condMass (fw I x a) (proj d L) obsv) (condMass (fw I x b) (proj d L) obsv)
    (siteMass (fw I x a) obsv) (siteMass (fw I x b) obsv)
    (fun y => div_nonneg (fibMass_nonneg _ _ (fw_nonneg I hx.le a) y) hfa.le)
    (fun y => div_nonneg (fibMass_nonneg _ _ (fw_nonneg I hx.le b) y) hfb.le)
    (by rw [← Finset.sum_div, sum_fibMass]; exact div_self hfa.ne')
    (fun y i c => condMass_nonneg _ _ _ (fw_nonneg I hx.le a) y i c)
    (fun y i c => condMass_nonneg _ _ _ (fw_nonneg I hx.le b) y i c)
    (fun y i => sum_condMass_le _ _ _ (fw_nonneg I hx.le a) y i)
    (fun y i => sum_condMass_le _ _ _ (fw_nonneg I hx.le b) y i)
    (fun i c => siteMass_decomp _ (proj d L) _ (fw_nonneg I hx.le a) i c)
    (fun i c => siteMass_decomp _ (proj d L) _ (fw_nonneg I hx.le b) i c)
    (univ.filter (fun o : O => d (some o) = ((r + 1 : ℕ) : ℕ∞))) (A * ρ ^ (r + 1))
    (mul_nonneg hA.le (pow_nonneg hρ.le _))
    (fun y hPy _ => local_tv I d L hx₀ hstep hlayer hpar Δ hx A ρ hTID k r hL hrL hdegI a b y
      (by
        have := hPy
        rw [div_pos_iff_of_pos_right hfa] at this
        exact this))
  have htv := tv_bound I d L hx₀ hstep hlayer hpar Δ hx B ρ K₀ hRel k hL hK₀ hB hρ hε1 hdegI a b
  refine h519.trans ?_
  have hc : (0 : ℝ) ≤ ((univ.filter (fun o : O => d (some o) = ((r + 1 : ℕ) : ℕ∞))).card : ℝ) :=
    Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left htv hc
  linarith

end Hyp
end Assembly

section Bridge
open PottsCI ZeroFreeness.Potts ZeroFreeness.Appendix.CLMM

variable {C : Type v} [Fintype C] [DecidableEq C] [Nonempty C]

open Classical in
theorem singleSiteMass_eq {O : Type u} [Fintype O]
    (I : PinningData (Option O) C) {x : ℝ} (hx : 0 < x) (a : C) (hx' : 0 ≤ x)
    (ha : 0 < (optionChildData I a).partition x) (o : O) (c : C) :
    singleSiteMass ((optionChildData I a).gibbs x hx' ha) o c = siteMass (fw I x a) obsv o c := by
  have hb : (0 : ℝ) < x ^ I.boundaryCount none a := pow_pos hx _
  have hden : ∑ τ, fw I x a τ = x ^ I.boundaryCount none a * (optionChildData I a).partition x := by
    rw [GraphResponseRoot.sum_colorings, Finset.sum_eq_single a]
    · unfold PinningData.partition
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      unfold fw
      have h2 : GraphResponseRoot.join a σ none = a := rfl
      rw [if_pos h2, GraphResponseRoot.parent_weight]
    · intro a' _ ha'
      apply Finset.sum_eq_zero
      intro σ _
      unfold fw
      exact if_neg ha'
    · intro h; exact absurd (Finset.mem_univ a) h
  have hnum : (∑ τ, if obsv o τ = c then fw I x a τ else 0) =
      x ^ I.boundaryCount none a *
        ∑ σ : O → C, if σ o = c then (optionChildData I a).weight x σ else 0 := by
    rw [GraphResponseRoot.sum_colorings, Finset.sum_eq_single a]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      unfold fw obsv
      have h1 : GraphResponseRoot.join a σ (some o) = σ o := rfl
      have h2 : GraphResponseRoot.join a σ none = a := rfl
      rw [h1, h2, if_pos rfl, GraphResponseRoot.parent_weight]
      split_ifs <;> ring
    · intro a' _ ha'
      apply Finset.sum_eq_zero
      intro σ _
      unfold fw
      have h2 : GraphResponseRoot.join a' σ none = a' := rfl
      rw [h2, if_neg ha']
      split_ifs <;> rfl
    · intro h; exact absurd (Finset.mem_univ a) h
  unfold singleSiteMass siteMass
  rw [hden, hnum, mul_div_mul_left _ _ hb.ne', Finset.sum_div]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [PinningData.gibbs]
  split_ifs <;> simp only [zero_div]

theorem sphere_estimate_proof :
    ∀ (Δ : ℕ) (x : ℝ) (hx : 0 < x) (_hx1 : x ≤ 1)
      (A B ρ : ℝ) (_hΔ : 3 ≤ Δ) (_hA : 0 < A) (_hB : 0 < B)
      (_hρ : 0 < ρ) (_hρ1 : ρ < 1) (K₀ : ℕ),
      TreeTID (C := C) Δ x hx A ρ → TreeRelative (C := C) Δ x B ρ K₀ →
      ∀ (R K : ℕ), 2 ≤ R → R < K → K₀ ≤ K →
        Real.log B / (1 - ρ) ≤ K →
        FixedAmbientSphereDecay.{u,v} C Δ (2 * K + 2) R x
          (2 * B * ρ ^ K * (Δ : ℝ) ^ R + A * ρ ^ R) := by
  intro Δ x hx _hx1 A B ρ _hΔ hA hB hρ hρ1 K₀ hTID hRel R K hR hRK hK₀ hlog A' _ J hJd hJg O _ e pin hpin
  dsimp only
  intro a b hx' ha hb
  classical
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 2 := ⟨K - 2, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, R = r + 1 := ⟨R - 1, by omega⟩
  set I := restrictPinningData J e pin with hI
  let G := J.graph
  let d : Option O → ℕ∞ := fun v => G.edist (e none) (e v)
  have hadj : ∀ u w, I.graph.Adj u w ↔ G.Adj (e u) (e w) := fun u w => Iff.rfl
  have hg : ((2 * (k + 2) + 2 : ℕ) : ℕ∞) ≤ G.egirth := hJg
  have hx₀ : d none = 0 := SimpleGraph.edist_self
  have hstep : ∀ u w, I.graph.Adj u w → d w ≤ d u + 1 :=
    fun u w h => edist_adj_le G ((hadj u w).mp h)
  have hlayer : ∀ (u w : Option O) (j : ℕ), I.graph.Adj u w → d u = j → d w = j →
      j ≤ k + 1 → False := by
    intro u w j h hu hw hj
    have h1 := egirth_le_of_same_layer G ((hadj u w).mp h) hu hw
    have h2 : ((2 * (k + 2) + 2 : ℕ) : ℕ∞) ≤ ((2 * j + 1 : ℕ) : ℕ∞) := by
      refine hg.trans (h1.trans ?_); push_cast; exact le_rfl
    have h3 : 2 * (k + 2) + 2 ≤ 2 * j + 1 := by exact_mod_cast h2
    omega
  have hpar : ∀ (z w w' : Option O) (j : ℕ), I.graph.Adj z w → I.graph.Adj z w' →
      d z = ((j + 1 : ℕ) : ℕ∞) → d w = j → d w' = j → j + 1 ≤ k + 1 → w = w' := by
    intro z w w' j h h' hz hw hw' hj
    by_contra hne
    have hne' : e w ≠ e w' := fun heq => hne (e.injective heq)
    have h1 := egirth_le_of_two_parents G ((hadj z w).mp h) ((hadj z w').mp h') hz hw hw' hne'
    have h2 : ((2 * (k + 2) + 2 : ℕ) : ℕ∞) ≤ ((2 * j + 2 : ℕ) : ℕ∞) := by
      refine hg.trans (h1.trans ?_); push_cast; exact le_rfl
    have h3 : 2 * (k + 2) + 2 ≤ 2 * j + 2 := by exact_mod_cast h2
    omega
  have hdegI : ∀ v, I.graph.degree v + ∑ c, I.boundaryCount v c ≤ Δ :=
    ZeroFreeness.Appendix.CLMM.restrict_degreeBound J e pin hpin hJd
  have hε1 : B * ρ ^ (k + 2) ≤ 1 := small_of_log hB hρ hρ1 hlog
  have hmain := main_bound I d (k + 1) hx₀ hstep hlayer hpar Δ hx A B ρ hA hB hρ K₀ hTID hRel
    k r rfl (by omega) hK₀ hε1 hdegI a b

  have hcount : ((univ.filter (fun o : O => d (some o) = ((r + 1 : ℕ) : ℕ∞))).card : ℝ) ≤
      (Δ : ℝ) ^ (r + 1) := by
    have hdegG : ∀ v, J.graph.degree v ≤ Δ := by
      intro v
      have := hJd v
      unfold PinningData.constraintDegree at this
      exact le_trans (Nat.le_add_right _ _) this
    have h1 : (univ.filter (fun o : O => d (some o) = ((r + 1 : ℕ) : ℕ∞))).card ≤
        (univ.filter (fun v : A' => G.edist (e none) v = ((r + 1 : ℕ) : ℕ∞))).card := by
      apply Finset.card_le_card_of_injOn (fun o => e (some o))
      · intro o ho
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ho ⊢
        exact ho
      · intro o _ o' _ h
        exact Option.some_injective _ (e.injective h)
    have h2 := card_sphere_le J.graph (e none) Δ hdegG (r + 1)
    exact_mod_cast h1.trans h2

  have ha' : 0 < (optionChildData I a).partition x := by convert ha using 2
  have hb' : 0 < (optionChildData I b).partition x := by convert hb using 2
  have hrew : ambientSphereInfluence J.graph e (r + 1)
      ((optionChildData I a).gibbs x hx' ha') ((optionChildData I b).gibbs x hx' hb') =
      ∑ o ∈ univ.filter (fun o : O => d (some o) = ((r + 1 : ℕ) : ℕ∞)),
        (1/2 : ℝ) * ∑ c, |siteMass (fw I x a) obsv o c - siteMass (fw I x b) obsv o c| := by
    unfold ambientSphereInfluence
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro o _
    simp only [singleSiteMass_eq I hx a hx' ha', singleSiteMass_eq I hx b hx' hb']
    rfl
  have key : ambientSphereInfluence J.graph e (r + 1)
      ((optionChildData I a).gibbs x hx' ha') ((optionChildData I b).gibbs x hx' hb') ≤
      2 * B * ρ ^ (k + 2) * (Δ : ℝ) ^ (r + 1) + A * ρ ^ (r + 1) := by
    rw [hrew]
    refine hmain.trans ?_
    have hBK : 0 ≤ 2 * (B * ρ ^ (k + 2)) := by positivity
    have := mul_le_mul_of_nonneg_right hcount hBK
    linarith
  convert key using 3

end Bridge

end
end ZeroFreeness.Appendix.CLMM.Eq10

namespace ZeroFreeness.Appendix.CLMM
universe u v

theorem literature (C : Type v) [Fintype C] [DecidableEq C] [Nonempty C] :
    Literature.{u,v} C :=
  ⟨Eq10.sphere_estimate_proof⟩

end ZeroFreeness.Appendix.CLMM

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth.CavityTree

open scoped BigOperators
open Finset PottsCI

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]

def mean (x : ℝ) (hx : 0 < x) (t : CavityTree C) (F : t.Configuration → ℝ) : ℝ :=
  ∑ σ, (t.gibbs x hx).w σ * F σ

def conditionalMean (x : ℝ) (hx : 0 < x) (t : CavityTree C)
    (F : t.Configuration → ℝ) (a : C) : ℝ :=
  ∑ σ, (t.rootConditionalLaw x hx a).w σ * F σ

theorem mean_eq_sum_div (x : ℝ) (hx : 0 < x) (t : CavityTree C)
    (F : t.Configuration → ℝ) :
    t.mean x hx F = (∑ σ, t.configurationWeight x σ * F σ) / t.partition x := by
  simp only [mean, gibbs, div_mul_eq_mul_div, Finset.sum_div]

theorem conditionalMean_eq_sum_div (x : ℝ) (hx : 0 < x) (t : CavityTree C)
    (F : t.Configuration → ℝ) (a : C) :
    t.conditionalMean x hx F a =
      (∑ σ, (if t.rootColour σ = a then t.configurationWeight x σ else 0) * F σ) /
        t.rootWeight x a := by
  simp only [conditionalMean, rootConditionalLaw, div_mul_eq_mul_div, Finset.sum_div]

theorem mean_eq_sum_probability_conditionalMean (x : ℝ) (hx : 0 < x)
    (t : CavityTree C) (F : t.Configuration → ℝ) :
    t.mean x hx F = ∑ a, t.probability x a * t.conditionalMean x hx F a := by
  simp_rw [mean_eq_sum_div, conditionalMean_eq_sum_div, probability_eq_gibbs hx]
  have hterm (a : C) :
      t.rootWeight x a / t.partition x *
        ((∑ σ, (if t.rootColour σ = a then t.configurationWeight x σ else 0) * F σ) /
          t.rootWeight x a) =
        (∑ σ, (if t.rootColour σ = a then t.configurationWeight x σ else 0) * F σ) /
          t.partition x := by
    field_simp [(t.rootWeight_pos hx a).ne']
  simp_rw [hterm]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]

theorem conditionalMean_sum (x : ℝ) (hx : 0 < x) (t : CavityTree C)
    {ι : Type*} [Fintype ι] (F : ι → t.Configuration → ℝ) (a : C) :
    t.conditionalMean x hx (fun σ => ∑ i, F i σ) a =
      ∑ i, t.conditionalMean x hx (F i) a := by
  simp only [conditionalMean, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem sum_prod_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] (w : ∀ i, κ i → ℝ)
    (i : ι) (F : κ i → ℝ) :
    (∑ σ : (j : ι) → κ j, (∏ j, w j (σ j)) * F (σ i)) =
      (∑ s, w i s * F s) * ∏ j ∈ Finset.univ.erase i, ∑ s, w j s := by
  classical
  let w' := Function.update w i (fun s => w i s * F s)
  have hpoint (σ : (j : ι) → κ j) :
      (∏ j, w' j (σ j)) = (∏ j, w j (σ j)) * F (σ i) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have he : (∏ j ∈ Finset.univ.erase i, w' j (σ j)) =
        ∏ j ∈ Finset.univ.erase i, w j (σ j) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp only [w', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [he]
    simp only [w', Function.update_self]
    ring
  simp_rw [← hpoint]
  rw [← Fintype.prod_sum, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [w', Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp only [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem conditionalMean_node_eq (x : ℝ) (hx : 0 < x) (d : ℕ)
    (b : C → ℕ) (child : Fin d → CavityTree C)
    (F : ((i : Fin d) → (child i).Configuration) → ℝ) (a : C) :
    (CavityTree.node d b child).conditionalMean x hx (fun σ => F σ.2) a =
      (∑ σ : (i : Fin d) → (child i).Configuration,
        (∏ i, (if a = (child i).rootColour (σ i) then x else 1) *
          (child i).configurationWeight x (σ i)) * F σ) /
        (∏ i : Fin d, ((child i).partition x - (1 - x) * (child i).rootWeight x a)) := by
  classical
  rw [conditionalMean_eq_sum_div]
  change (∑ σ : C × ((i : Fin d) → (child i).Configuration),
    (if σ.1 = a then x ^ b σ.1 * ∏ i,
      (if σ.1 = (child i).rootColour (σ.2 i) then x else 1) *
        (child i).configurationWeight x (σ.2 i) else 0) * F σ.2) / _ = _
  simp_rw [ite_mul, zero_mul]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, rootWeight_node]
  exact mul_div_mul_left _ _ (pow_pos hx (b a)).ne'

theorem conditionalMean_child_eq_ratio (x : ℝ) (hx : 0 < x) (d : ℕ)
    (b : C → ℕ) (child : Fin d → CavityTree C) (i : Fin d)
    (F : (child i).Configuration → ℝ) (a : C) :
    (CavityTree.node d b child).conditionalMean x hx (fun σ => F (σ.2 i)) a =
      (∑ σ, ((if a = (child i).rootColour σ then x else 1) *
        (child i).configurationWeight x σ) * F σ) /
          ((child i).partition x - (1 - x) * (child i).rootWeight x a) := by
  classical
  have hZ (j : Fin d) :
      0 < ∑ σ, (if a = (child j).rootColour σ then x else 1) *
        (child j).configurationWeight x σ := by
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro σ _
    exact mul_pos (by split_ifs <;> positivity) ((child j).configurationWeight_pos hx σ)
  rw [conditionalMean_node_eq x hx d b child (fun σ => F (σ i)) a]
  simp_rw [← edge_partition]
  rw [sum_prod_coordinate
    (fun (j : Fin d) (σ : (child j).Configuration) =>
      (if a = (child j).rootColour σ then x else 1) * (child j).configurationWeight x σ) i F,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact mul_div_mul_right _ _ (Finset.prod_pos (fun j _ => hZ j)).ne'

theorem conditionalMean_child (x : ℝ) (hx : 0 < x) (d : ℕ)
    (b : C → ℕ) (child : Fin d → CavityTree C) (i : Fin d)
    (F : (child i).Configuration → ℝ) (a : C) :
    (CavityTree.node d b child).conditionalMean x hx (fun σ => F (σ.2 i)) a =
      ((child i).mean x hx F - (1 - x) * (child i).probability x a *
        (child i).conditionalMean x hx F a) /
          (1 - (1 - x) * (child i).probability x a) := by
  rw [conditionalMean_child_eq_ratio, mean_eq_sum_div, conditionalMean_eq_sum_div,
    probability_eq_gibbs hx]
  have hnum :
      (∑ σ, ((if a = (child i).rootColour σ then x else 1) *
        (child i).configurationWeight x σ) * F σ) =
      (∑ σ, (child i).configurationWeight x σ * F σ) - (1 - x) *
        ∑ σ, (if (child i).rootColour σ = a then (child i).configurationWeight x σ else 0) *
          F σ := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    by_cases h : a = (child i).rootColour σ
    · rw [if_pos h, if_pos h.symm]
      ring
    · rw [if_neg h, if_neg (Ne.symm h)]
      ring
  have hZ : (child i).partition x ≠ 0 := ((child i).partition_pos hx).ne'
  have hR : (child i).rootWeight x a ≠ 0 := ((child i).rootWeight_pos hx a).ne'
  rw [hnum]
  field_simp [hZ, hR]

end

end ZeroFreeness.Appendix.Girth.CavityTree

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth.CavityTree

open scoped BigOperators
open Finset PottsCI

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]

def levelObservable (t : CavityTree C) (k : ℕ) (h : t.Level k → C → ℝ)
    (σ : t.Configuration) : ℝ :=
  ∑ v, h v (t.levelColour k v σ)

omit [Fintype C] [DecidableEq C] [Nonempty C] in
theorem levelObservable_zero (t : CavityTree C) (h : t.Level 0 → C → ℝ)
    (σ : t.Configuration) : t.levelObservable 0 h σ = h () (t.rootColour σ) := by
  cases t with
  | node d b child =>
    change (∑ v : Unit, h v σ.1) = h () σ.1
    simp only [univ_unique, PUnit.default_eq_unit, sum_singleton]

omit [Fintype C] [DecidableEq C] [Nonempty C] in
theorem levelObservable_succ (d : ℕ) (b : C → ℕ) (child : Fin d → CavityTree C)
    (k : ℕ) (h : (CavityTree.node d b child).Level (k + 1) → C → ℝ)
    (σ : (CavityTree.node d b child).Configuration) :
    (CavityTree.node d b child).levelObservable (k + 1) h σ =
      ∑ i, (child i).levelObservable k (fun v => h ⟨i, v⟩) (σ.2 i) := by
  change (∑ v : (i : Fin d) × (child i).Level k,
    h v ((child v.1).levelColour k v.2 (σ.2 v.1))) = _
  rw [Fintype.sum_sigma]
  rfl

omit [Nonempty C] in
theorem sum_levelMarginal_mul (t : CavityTree C) (k : ℕ)
    (μ : FinDist t.Configuration) (h : t.Level k → C → ℝ) :
    (∑ v, ∑ c, t.levelMarginal k μ v c * h v c) =
      ∑ σ, μ.w σ * t.levelObservable k h σ := by
  classical
  have hv (v : t.Level k) :
      (∑ c, t.levelMarginal k μ v c * h v c) =
        ∑ σ, μ.w σ * h v (t.levelColour k v σ) := by
    unfold levelMarginal
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [ite_mul, zero_mul]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte]
  simp_rw [hv]
  rw [Finset.sum_comm]
  simp only [levelObservable, Finset.mul_sum]

theorem level_influence_eq_observable_difference (x : ℝ) (hx : 0 < x)
    (t : CavityTree C) (k : ℕ) (h : t.Level k → C → ℝ) (a : C) :
    (∑ v, ∑ c, t.influenceBlock x hx k v a c * h v c) =
      (∑ σ, (t.rootConditionalLaw x hx a).w σ * t.levelObservable k h σ) -
        ∑ σ, (t.gibbs x hx).w σ * t.levelObservable k h σ := by
  simp only [influenceBlock, sub_mul, Finset.sum_sub_distrib]
  rw [sum_levelMarginal_mul, sum_levelMarginal_mul]

theorem rootConditionalLaw_mean_root (x : ℝ) (hx : 0 < x)
    (t : CavityTree C) (f : C → ℝ) (a : C) :
    (∑ σ, (t.rootConditionalLaw x hx a).w σ * f (t.rootColour σ)) = f a := by
  classical
  calc
    _ = ∑ σ, (t.rootConditionalLaw x hx a).w σ * f a := by
      apply Finset.sum_congr rfl
      intro σ _
      by_cases hσ : t.rootColour σ = a
      · rw [hσ]
      · simp only [rootConditionalLaw, hσ, if_false, zero_div, zero_mul]
    _ = f a := by
      rw [← Finset.sum_mul, (t.rootConditionalLaw x hx a).sum_one, one_mul]

theorem gibbs_mean_root (x : ℝ) (hx : 0 < x)
    (t : CavityTree C) (f : C → ℝ) :
    (∑ σ, (t.gibbs x hx).w σ * f (t.rootColour σ)) =
      ∑ c, t.probability x c * f c := by
  classical
  symm
  simp_rw [t.probability_eq_gibbs_marginal hx, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [ite_mul, zero_mul]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte]

end
end ZeroFreeness.Appendix.Girth.CavityTree

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth.CavityTree

open scoped BigOperators
open Finset PottsCI

set_option linter.unusedSectionVars false

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]

def centeredMean (x : ℝ) (hx : 0 < x) (t : CavityTree C) (F : t.Configuration → ℝ)
    (a : C) : ℝ :=
  t.conditionalMean x hx F a - t.mean x hx F

def edgeCentered (x : ℝ) (hx : 0 < x) (t : CavityTree C) (F : t.Configuration → ℝ)
    (c : C) : ℝ :=
  (1 - x) * t.probability x c / (1 - (1 - x) * t.probability x c) * t.centeredMean x hx F c

theorem probability_pos' {x : ℝ} (hx : 0 < x) (t : CavityTree C) (c : C) :
    0 < t.probability x c := by
  rw [t.probability_eq_gibbs hx c]
  exact div_pos (t.rootWeight_pos hx c) (t.partition_pos hx)

theorem probability_le_one' {x : ℝ} (hx : 0 < x) (t : CavityTree C) (c : C) :
    t.probability x c ≤ 1 := (t.probabilityLaw x hx).le_one c

theorem edge_den_pos {x : ℝ} (hx : 0 < x) (t : CavityTree C) (c : C) :
    0 < 1 - (1 - x) * t.probability x c := by
  have h1 := probability_pos' hx t c
  have h2 := probability_le_one' hx t c
  linarith [mul_pos hx h1]

theorem sqrt_mul_sqrt_div {m : ℝ} (hm : 0 ≤ m) (e D : ℝ) :
    Real.sqrt m * (Real.sqrt m / e * D) = m / e * D := by
  rw [← mul_assoc, mul_div_assoc', Real.mul_self_sqrt hm]

omit [Nonempty C] in
theorem sum_center_ite (P ψ : C → ℝ) (K : ℝ) (a : C) :
    (∑ b, K * (P b - if b = a then 1 else 0) * ψ b) = K * ((∑ b, P b * ψ b) - ψ a) := by
  have hpt (b : C) : K * (P b - if b = a then 1 else 0) * ψ b =
      K * (P b * ψ b) - if b = a then K * ψ a else 0 := by
    split_ifs with hb
    · subst hb; ring
    · ring
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  ring

theorem node_centeredMean (x : ℝ) (hx : 0 < x) (d : ℕ) (b : C → ℕ)
    (child : Fin d → CavityTree C) (F : ∀ i, (child i).Configuration → ℝ) (a : C) :
    (CavityTree.node d b child).centeredMean x hx (fun σ => ∑ i, F i (σ.2 i)) a =
      ∑ i, ((∑ c, (CavityTree.node d b child).probability x c *
        (child i).edgeCentered x hx (F i) c) - (child i).edgeCentered x hx (F i) a) := by
  let T := CavityTree.node d b child
  have hc (c : C) : T.conditionalMean x hx (fun σ => ∑ i, F i (σ.2 i)) c =
      ∑ i, ((child i).mean x hx (F i) - (child i).edgeCentered x hx (F i) c) := by
    rw [conditionalMean_sum x hx T (fun i σ => F i (σ.2 i))]
    apply Finset.sum_congr rfl
    intro i _
    rw [conditionalMean_child x hx d b child i (F i) c]
    have hden := (edge_den_pos hx (child i) c).ne'
    unfold edgeCentered centeredMean
    field_simp
    ring
  have hp : (∑ c, T.probability x c) = 1 := (T.probabilityLaw x hx).sum_one
  have hm : T.mean x hx (fun σ => ∑ i, F i (σ.2 i)) =
      ∑ i, ((child i).mean x hx (F i) -
        ∑ c, T.probability x c * (child i).edgeCentered x hx (F i) c) := by
    rw [mean_eq_sum_probability_conditionalMean]
    simp_rw [hc, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hp, one_mul]
  change T.conditionalMean x hx _ a - T.mean x hx _ = _
  rw [hc a, hm, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem levelObservable_succ_fun (d : ℕ) (b : C → ℕ) (child : Fin d → CavityTree C)
    (k : ℕ) (h : (CavityTree.node d b child).Level (k + 1) → C → ℝ) :
    (CavityTree.node d b child).levelObservable (k + 1) h =
      fun σ => ∑ i, (child i).levelObservable k (fun v => h ⟨i, v⟩) (σ.2 i) :=
  funext (levelObservable_succ d b child k h)

theorem levelResponse_eq {Δ : ℕ} (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1)
    (hq : Δ + 3 ≤ Fintype.card C) (k : ℕ) (t : CavityTree C) (ht : t.DegreeBudget Δ)
    (h : t.Level k → C → ℝ) (a : C) :
    levelResponse x hx hx1 hq t ht k h a =
      Real.sqrt ((1 - x) * t.probability x a) / (1 - (1 - x) * t.probability x a) *
        t.centeredMean x hx (t.levelObservable k h) a := by
  induction k generalizing t a with
  | zero =>
    simp only [levelResponse, terminalInfluenceAction, centerByLaw, expectReal]
    congr 1
    simp only [centeredMean, conditionalMean, mean, levelObservable_zero]
    rw [rootConditionalLaw_mean_root, gibbs_mean_root]
    rfl
  | succ k ih =>
    cases t with
    | node d b child =>
      let I := localData x d b child hx hx1 hq ht
      let P : C → ℝ := (CavityTree.node d b child).probability x
      let F : ∀ i, (child i).Configuration → ℝ := fun i =>
        (child i).levelObservable k (fun v => h ⟨i, v⟩)
      let ψ : Fin d → C → ℝ := fun i => (child i).edgeCentered x hx (F i)
      have hPa : P a < 1 := I.law_lt_one a
      have hPa0 : 0 < P a := probability_pos' hx _ a
      have hx0 : 0 ≤ 1 - x := by linarith
      change scaledRowFactor (1 - x) (P a) *
          blockAction I.law (fun i c => (1 - x) * (child i).probability x c)
            (fun i => levelResponse x hx hx1 hq (child i) (ht.2 i) k (fun v => h ⟨i, v⟩)) a = _
      have hblock : blockAction I.law (fun i c => (1 - x) * (child i).probability x c)
            (fun i => levelResponse x hx hx1 hq (child i) (ht.2 i) k (fun v => h ⟨i, v⟩)) a =
          ∑ i, Real.sqrt (P a) / (1 - P a) * ((∑ c, P c * ψ i c) - ψ i a) := by
        unfold blockAction
        apply Finset.sum_congr rfl
        intro i _
        rw [← sum_center_ite P (ψ i) (Real.sqrt (P a) / (1 - P a)) a]
        apply Finset.sum_congr rfl
        intro c _
        beta_reduce
        rw [ih (child i) (ht.2 i) (fun v => h ⟨i, v⟩) c]
        have hm0 : 0 ≤ (1 - x) * (child i).probability x c :=
          mul_nonneg hx0 (probability_pos' hx (child i) c).le
        simp only [transformedBlock, potentialDiagonal, ψ, edgeCentered, F]
        change Real.sqrt (P a) / (1 - P a) * (P c - if c = a then 1 else 0) *
            Real.sqrt ((1 - x) * (child i).probability x c) *
            (Real.sqrt ((1 - x) * (child i).probability x c) /
              (1 - (1 - x) * (child i).probability x c) * _) = _
        rw [mul_assoc _ (Real.sqrt _), sqrt_mul_sqrt_div hm0]
      rw [hblock, ← Finset.mul_sum, levelObservable_succ_fun,
        node_centeredMean x hx d b child F a]
      have hne : 1 - P a ≠ 0 := by linarith
      unfold scaledRowFactor
      rw [Real.sqrt_mul hx0]
      field_simp
      rfl

theorem rootLevelResponse_eq {Δ : ℕ} (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1)
    (hq : Δ + 3 ≤ Fintype.card C) (d : ℕ) (b : C → ℕ) (child : Fin d → CavityTree C)
    (ht : ∀ i, (child i).DegreeBudget Δ) (k : ℕ)
    (h : (CavityTree.node d b child).Level (k + 1) → C → ℝ) (a : C) :
    rootLevelResponse x hx hx1 hq ((CavityTree.node d b child).probabilityLaw x hx)
        d child ht k h a =
      (CavityTree.node d b child).centeredMean x hx
        ((CavityTree.node d b child).levelObservable (k + 1) h) a := by
  rw [levelObservable_succ_fun, node_centeredMean]
  unfold rootLevelResponse
  apply Finset.sum_congr rfl
  intro i _
  have hsq (c : C) : Real.sqrt ((1 - x) * (child i).probability x c) *
      levelResponse x hx hx1 hq (child i) (ht i) k (fun v => h ⟨i, v⟩) c =
      (child i).edgeCentered x hx ((child i).levelObservable k (fun v => h ⟨i, v⟩)) c := by
    rw [levelResponse_eq]
    have hm0 : 0 ≤ (1 - x) * (child i).probability x c :=
      mul_nonneg (by linarith) (probability_pos' hx (child i) c).le
    unfold edgeCentered
    exact sqrt_mul_sqrt_div hm0 _ _
  have hfun : (fun c => Real.sqrt ((1 - x) * (child i).probability x c) *
      levelResponse x hx hx1 hq (child i) (ht i) k (fun v => h ⟨i, v⟩) c) =
      fun c => (child i).edgeCentered x hx
        ((child i).levelObservable k (fun v => h ⟨i, v⟩)) c := funext hsq
  change -centerByLaw ((CavityTree.node d b child).probabilityLaw x hx)
    (fun c => Real.sqrt ((1 - x) * (child i).probability x c) *
      levelResponse x hx hx1 hq (child i) (ht i) k (fun v => h ⟨i, v⟩) c) a = _
  rw [hfun]
  unfold centerByLaw expectReal
  change -(_ - ∑ c, (CavityTree.node d b child).probability x c * _) = _
  ring

theorem clmmInfluenceIdentity (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] :
    CLMMInfluenceIdentity C := by
  refine ⟨fun {Δ} x hx hx1 hq d b child _hroot ht k h a => ?_⟩
  rw [level_influence_eq_observable_difference, rootLevelResponse_eq]
  rfl

end

end ZeroFreeness.Appendix.Girth.CavityTree

end

section
set_option autoImplicit true

namespace ZeroFreeness.Appendix.Girth

open scoped BigOperators
open PottsCI PottsCI.FinDist ZeroFreeness.Potts ZeroFreeness.Potts.Separator Set Metric
open CavityTree

noncomputable section

attribute [local instance] Classical.propDecidable

universe u v
variable {C : Type v} [Fintype C] [Nonempty C]

theorem high_girth_soft_coupling
    (Δ : ℕ) (hΔ : 3 ≤ Δ) (hq : Δ + 3 ≤ Fintype.card C) :
    ∃ (g : ℕ) (K : ℝ), 3 ≤ g ∧ 0 ≤ K ∧ SoftLargeGirthCoupling.{u,v} C Δ g K := by
  let q : ℝ := Fintype.card C
  let ρ := decayRate q
  let A := totalInfluenceConstant Δ q / ρ
  let B := 2 * relativeMixingConstant Δ q / ρ ^ 2
  have hq0 : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hd0 : (0 : ℝ) < Δ := by exact_mod_cast (show 0 < Δ by omega)
  have hr : 0 < ρ := decayRate_pos q
  have hr1 : ρ < 1 := decayRate_lt_one hq0
  have hA : 0 < A := by
    dsimp [A, totalInfluenceConstant]
    positivity
  have hB : 0 < B := by
    dsimp [B, relativeMixingConstant]
    have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
    positivity
  obtain ⟨k₀, hk₀⟩ := eventual_ratio_spatial_mixing (C := C) hq
  have htree : ∀ (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1),
      CLMM.TreeTID (C := C) Δ x hx.1 A ρ ∧
      CLMM.TreeRelative (C := C) Δ x B ρ (k₀ + 2) := by
    intro x hx
    constructor
    · intro d b t hd ht k a z
      have he : A * ρ ^ (k + 1) = totalInfluenceConstant Δ q * ρ ^ k := by
        dsimp [A]
        rw [pow_succ]
        field_simp
      rw [he]
      exact total_influence_decay (clmmInfluenceIdentity C) x hx.1 hx.2 hq d b t hd ht k a z
    · intro k hk d b t t' _ hs hd ht ht' c
      have he : B * ρ ^ (k + 2) = 2 * relativeMixingConstant Δ q * ρ ^ k := by
        dsimp [B]
        rw [pow_add]
        field_simp
      rw [he]
      exact hk₀ k (by omega) d b t t' hs x hx.1 hx.2 hd ht ht' c
  obtain ⟨g, K, hg, hK, hcouple⟩ := CLMM.eventual_transfer (CLMM.literature C) Δ hΔ A B ρ hA hB hr hr1
    (k₀ + 2) (Ioo 0 1) (fun _ hx => ⟨hx.1, hx.2.le⟩) htree
  refine ⟨g, K, hg, hK, ?_⟩
  intro O _ I hd hgI a b x hx hx1
  exact hcouple x ⟨hx, hx1⟩ I hd hgI a b
    ((optionChildData I a).partition_pos_of_parameter_pos hx)
    ((optionChildData I b).partition_pos_of_parameter_pos hx)

theorem high_girth_coupling
    (Δ : ℕ) (hΔ : 3 ≤ Δ) (hq : Δ + 3 ≤ Fintype.card C) :
    ∃ (g : ℕ) (K : ℝ), 3 ≤ g ∧ 0 ≤ K ∧
      ∀ x : PinningData.NonnegativeParameter, (x : ℝ) ≤ 1 →
        (largeGirthFamily.{u,v} C g).RootCouplingBound Δ (by omega) x K := by
  obtain ⟨g, K, hg, hK, hsoft⟩ := high_girth_soft_coupling Δ hΔ hq
  exact ⟨g, K, hg, hK, fun x hx => closed_root_coupling_of_soft (by omega) hK hsoft x hx⟩

end

end ZeroFreeness.Appendix.Girth

end

section
set_option autoImplicit true

namespace ZeroFreeness.LeeYang
open PottsCI ZeroFreeness.Potts ZeroFreeness.Appendix ZeroFreeness.Appendix.Girth
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
universe u v
variable {C : Type v} [Fintype C] [Nonempty C]

theorem high_girth_field_transfer
    (Δ : ℕ) (hΔ : 3 ≤ Δ) (hq : Δ + 3 ≤ Fintype.card C) :
    ∃ g : ℕ, 3 ≤ g ∧ ∃ θ > 0, θ ≤ (1 / 2 : ℝ) ∧
      ∀ {V : Type u} [Fintype V] (I : PinningData V C),
        (g : ℕ∞) ≤ I.graph.egirth → I.DegreeBound Δ → ∀ ℓ : V → C → ℂ,
        (∀ v c, ‖ℓ v c - 1‖ ≤ θ) → fieldPartition I ℓ ≠ 0 := by
  obtain ⟨g, K, hg, _, hcouple⟩ := high_girth_coupling Δ hΔ hq
  obtain ⟨θ, hθ, hθ1, hn⟩ := uniform_field_transfer_closed
    (largeGirthFamily.{u,v} C g) Δ (by omega) K
    (hcouple PinningData.hardParameter (by norm_num [PinningData.hardParameter]))
  exact ⟨g, hg, θ, hθ, hθ1, hn⟩

theorem high_girth_residual_original_field_transfer
    (Δ : ℕ) (hΔ : 3 ≤ Δ) (hq : Δ + 3 ≤ Fintype.card C) :
    ∃ g : ℕ, 3 ≤ g ∧ ∃ θ > 0, θ ≤ (1 / 2 : ℝ) ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        (∀ v, G.degree v ≤ Δ) → ∀ (tau : PartialColouring V C),
        (g : ℕ∞) ≤ (tau.toPinningData G).graph.egirth → ∀ ℓ : V → C → ℂ,
        (∀ (v : tau.FreeVertex) c, ‖ℓ v.val c - 1‖ ≤ θ) →
        normalizedFieldPartition tau G ℓ ≠ 0 ∧
          ((∀ v : tau.domain, ℓ v.val (tau.colour v) ≠ 0) →
            (fullFieldPartition tau G ℓ ≠ 0 ↔ ProperPinning tau G)) := by
  obtain ⟨g, hg, θ, hθ, hθ1, hn⟩ := high_girth_field_transfer Δ hΔ hq
  refine ⟨g, hg, θ, hθ, hθ1, ?_⟩
  intro V _ G hd tau hfree ℓ hℓ
  have hnorm : normalizedFieldPartition tau G ℓ ≠ 0 := by
    rw [normalizedFieldPartition_eq]
    exact hn _ hfree (tau.degreeBound_of_original G hd) (fun v => ℓ v.val) hℓ
  exact ⟨hnorm, fun hp => fullFieldPartition_ne_zero_iff_proper tau G ℓ hp hnorm⟩

theorem high_girth_original_field_transfer
    (Δ : ℕ) (hΔ : 3 ≤ Δ) (hq : Δ + 3 ≤ Fintype.card C) :
    ∃ g : ℕ, 3 ≤ g ∧ ∃ θ > 0, θ ≤ (1 / 2 : ℝ) ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        (g : ℕ∞) ≤ G.egirth → (∀ v, G.degree v ≤ Δ) →
        ∀ (tau : PartialColouring V C) (ℓ : V → C → ℂ),
        (∀ (v : tau.FreeVertex) c, ‖ℓ v.val c - 1‖ < θ) →
        normalizedFieldPartition tau G ℓ ≠ 0 ∧
          ((∀ v : tau.domain, ℓ v.val (tau.colour v) ≠ 0) →
            (fullFieldPartition tau G ℓ ≠ 0 ↔ ProperPinning tau G)) := by
  obtain ⟨g, hg, θ, hθ, hθ1, hn⟩ :=
    high_girth_residual_original_field_transfer Δ hΔ hq
  refine ⟨g, hg, θ, hθ, hθ1, ?_⟩
  intro V _ G hG hd tau ℓ hℓ
  have hfree : (g : ℕ∞) ≤ (tau.toPinningData G).graph.egirth :=
    hG.trans (SimpleGraph.Embedding.comap
      (⟨Subtype.val, Subtype.val_injective⟩ : tau.FreeVertex ↪ V) G).isContained.egirth_le
  exact hn G hd tau hfree ℓ (fun v c => (hℓ v c).le)

end
end ZeroFreeness.LeeYang

end

open Classical

namespace PottsCIZeroFree.Supplement

open PottsCIZeroFree

noncomputable section

section t52_bridge

variable {V : Type} [Fintype V] {q : ℕ}

def t52_tau (Λ : Set V) (τ : V → Fin q) : PottsCI.PartialColouring V (Fin q) where
  domain := Finset.univ.filter (· ∈ Λ)
  colour := fun v => τ v.1

theorem t52_mem_domain (Λ : Set V) (τ : V → Fin q) (v : V) :
    v ∈ (t52_tau Λ τ).domain ↔ v ∈ Λ := by
  simp only [t52_tau, Finset.mem_filter, Finset.mem_univ, true_and]

theorem t52_colour (Λ : Set V) (τ : V → Fin q) (v : (t52_tau Λ τ).domain) :
    (t52_tau Λ τ).colour v = τ v.1 := rfl

def t52_freeEquiv (Λ : Set V) (τ : V → Fin q) :
    (t52_tau Λ τ).FreeVertex ≃ {v // v ∉ Λ} :=
  Equiv.subtypeEquivRight (fun v => by
    change v ∉ (t52_tau Λ τ).domain ↔ v ∉ Λ
    rw [t52_mem_domain])

@[simp] theorem t52_freeEquiv_val (Λ : Set V) (τ : V → Fin q)
    (v : (t52_tau Λ τ).FreeVertex) : (t52_freeEquiv Λ τ v).1 = v.1 := rfl

theorem t52_extend (Λ : Set V) (τ : V → Fin q) (φ : {v // v ∉ Λ} → Fin q) (v : V) :
    (t52_tau Λ τ).extend (φ ∘ t52_freeEquiv Λ τ) v = extend Λ τ φ v := by
  by_cases hv : v ∈ Λ
  · have hv' : v ∈ (t52_tau Λ τ).domain := (t52_mem_domain Λ τ v).2 hv
    rw [PottsCI.PartialColouring.extend_of_mem _ _ hv']
    simp only [t52_colour, extend, hv, ↓reduceDIte]
  · have hv' : v ∉ (t52_tau Λ τ).domain := fun h => hv ((t52_mem_domain Λ τ v).1 h)
    rw [PottsCI.PartialColouring.extend_of_not_mem _ _ hv']
    simp only [Function.comp_apply, extend, hv, ↓reduceDIte]
    rfl

abbrev t52_data (G : SimpleGraph V) (Λ : Set V) (τ : V → Fin q) :
    PottsCI.PinningData (t52_tau Λ τ).FreeVertex (Fin q) :=
  @PottsCI.PartialColouring.toPinningData V (Fin q) _ (fun a b => Classical.propDecidable (a = b))
    (t52_tau Λ τ) G

theorem t52_freeProper_iff (G : SimpleGraph V) (Λ : Set V) (τ : V → Fin q)
    (φ : {v // v ∉ Λ} → Fin q) :
    FreeProper G Λ τ φ ↔ (t52_data G Λ τ).HardAdmissible (φ ∘ t52_freeEquiv Λ τ) := by
  unfold PottsCI.PinningData.HardAdmissible
  constructor
  · intro h
    refine ⟨fun u v huv => ?_, fun u => ?_⟩
    · have hadj : G.Adj u.1 v.1 := huv
      have hu : u.1 ∉ Λ := (t52_freeEquiv Λ τ u).2
      have := h u.1 v.1 hadj (Or.inl hu)
      rw [← t52_extend, ← t52_extend] at this
      rwa [PottsCI.PartialColouring.extend_of_not_mem _ _ u.2,
        PottsCI.PartialColouring.extend_of_not_mem _ _ v.2] at this
    · simp only [PottsCI.PartialColouring.toPinningData_boundaryCount,
        PottsCI.PartialColouring.boundaryCount, PottsCI.PartialColouring.pinnedNeighbours,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_filter,
        Finset.mem_univ, true_and]
      intro p hp hc
      have hu : u.1 ∉ Λ := (t52_freeEquiv Λ τ u).2
      have := h u.1 p.1 hp (Or.inl hu)
      rw [← t52_extend, ← t52_extend] at this
      rw [PottsCI.PartialColouring.extend_of_not_mem _ _ u.2,
        PottsCI.PartialColouring.extend_of_mem _ _ p.2] at this
      exact this hc.symm
  · rintro ⟨hfree, hbd⟩ u v huv huv'
    rw [← t52_extend, ← t52_extend]
    by_cases hu : u ∈ (t52_tau Λ τ).domain <;> by_cases hv : v ∈ (t52_tau Λ τ).domain
    · exfalso
      rcases huv' with h | h
      · exact h ((t52_mem_domain Λ τ u).1 hu)
      · exact h ((t52_mem_domain Λ τ v).1 hv)
    · rw [PottsCI.PartialColouring.extend_of_mem _ _ hu,
        PottsCI.PartialColouring.extend_of_not_mem _ _ hv]
      intro heq
      have h0 := hbd ⟨v, hv⟩
      simp only [PottsCI.PartialColouring.toPinningData_boundaryCount,
        PottsCI.PartialColouring.boundaryCount, PottsCI.PartialColouring.pinnedNeighbours,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_filter,
        Finset.mem_univ, true_and] at h0
      exact h0 (x := ⟨u, hu⟩) huv.symm heq
    · rw [PottsCI.PartialColouring.extend_of_not_mem _ _ hu,
        PottsCI.PartialColouring.extend_of_mem _ _ hv]
      intro heq
      have h0 := hbd ⟨u, hu⟩
      simp only [PottsCI.PartialColouring.toPinningData_boundaryCount,
        PottsCI.PartialColouring.boundaryCount, PottsCI.PartialColouring.pinnedNeighbours,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_filter,
        Finset.mem_univ, true_and] at h0
      exact h0 (x := ⟨v, hv⟩) huv heq.symm
    · rw [PottsCI.PartialColouring.extend_of_not_mem _ _ hu,
        PottsCI.PartialColouring.extend_of_not_mem _ _ hv]
      exact hfree ⟨u, hu⟩ ⟨v, hv⟩ huv

theorem t52_fieldNormPinned_eq (G : SimpleGraph V) (Λ : Set V) (τ : V → Fin q)
    (lam : V → Fin q → ℂ) :
    fieldNormPinned G Λ τ lam =
      ZeroFreeness.LeeYang.normalizedFieldPartition (t52_tau Λ τ) G lam := by
  unfold fieldNormPinned ZeroFreeness.LeeYang.normalizedFieldPartition
  symm
  refine Fintype.sum_equiv ((t52_freeEquiv Λ τ).arrowCongr (Equiv.refl (Fin q))) _ _ ?_
  intro σ
  have hσ : σ = ((t52_freeEquiv Λ τ).arrowCongr (Equiv.refl (Fin q)) σ) ∘ t52_freeEquiv Λ τ := by
    funext v
    simp only [Function.comp_apply, Equiv.arrowCongr_apply, Equiv.coe_refl, Equiv.symm_apply_apply,
        id_eq]
  have hprod : (∏ v : (t52_tau Λ τ).FreeVertex, lam v.1 (σ v)) =
      ∏ u : {v // v ∉ Λ}, lam u.1 (((t52_freeEquiv Λ τ).arrowCongr (Equiv.refl (Fin q)) σ) u) := by
    refine Fintype.prod_equiv (t52_freeEquiv Λ τ) _ _ ?_
    intro v
    simp only [t52_freeEquiv_val, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply,
        Equiv.symm_apply_apply, id_eq]
  have h1 := t52_freeProper_iff G Λ τ ((t52_freeEquiv Λ τ).arrowCongr (Equiv.refl (Fin q)) σ)
  rw [← hσ] at h1
  have hc := h1.trans (ZeroFreeness.LeeYang.hardAdmissible_toPinningData_iff (t52_tau Λ τ) G σ)
  by_cases h : FreeProper G Λ τ ((t52_freeEquiv Λ τ).arrowCongr (Equiv.refl (Fin q)) σ)
  · rw [if_pos h, if_pos (hc.1 h), hprod]
  · rw [if_neg h, if_neg (fun h' => h (hc.2 h'))]

theorem t52_fieldPinned_eq (G : SimpleGraph V) (Λ : Set V) (τ : V → Fin q)
    (lam : V → Fin q → ℂ) :
    fieldPinned G Λ τ lam =
      ZeroFreeness.LeeYang.fullFieldPartition (t52_tau Λ τ) G lam := by
  have key : ∀ σ : V → Fin q,
      σ ∈ Finset.univ.filter (fun σ : V → Fin q => ∀ v ∈ Λ, σ v = τ v) ↔
        (t52_tau Λ τ).Extends σ := by
    intro σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, PottsCI.PartialColouring.Extends]
    constructor
    · intro h v hv
      exact (h v ((t52_mem_domain Λ τ v).1 hv)).trans (t52_colour Λ τ ⟨v, hv⟩).symm
    · intro h v hv
      exact (h v ((t52_mem_domain Λ τ v).2 hv)).trans (t52_colour Λ τ _)
  rw [ZeroFreeness.LeeYang.fullFieldPartition_eq_proper_extensions]
  unfold fieldPinned
  have h := Finset.sum_subtype (F := inferInstance) _ key
    (fun σ => if (∀ u v, G.Adj u v → σ u ≠ σ v) then ∏ v, lam v (σ v) else 0)
  rw [Finset.sum_filter] at h
  rw [Finset.sum_filter]
  refine Eq.trans ?_ (h.trans ?_)
  · refine Finset.sum_congr rfl (fun σ _ => ?_)
    by_cases h1 : ∀ v ∈ Λ, σ v = τ v <;> by_cases h2 : ∀ u v, G.Adj u v → σ u ≠ σ v
    · rw [if_pos ⟨h2, h1⟩, if_pos h1, if_pos h2]
    · rw [if_neg (fun h => h2 h.1), if_pos h1, if_neg h2]
    · rw [if_neg (fun h => h1 h.2), if_neg h1]
    · rw [if_neg (fun h => h1 h.2), if_neg h1]
  · exact Finset.sum_congr rfl (fun σ _ => by split_ifs <;> rfl)

theorem t52_properPinning (G : SimpleGraph V) (Λ : Set V) (τ : V → Fin q)
    (h : pinnedMono G Λ τ = 0) : ZeroFreeness.LeeYang.ProperPinning (t52_tau Λ τ) G := by
  rw [ZeroFreeness.LeeYang.properPinning_iff]
  intro u v huv heq
  unfold pinnedMono at h
  rw [Set.ncard_eq_zero (Set.toFinite _)] at h
  have hmem : s(u.1, v.1) ∈ {e : Sym2 V | e ∈ G.edgeSet ∧ (∀ w ∈ e, w ∈ Λ) ∧ (e.map τ).IsDiag} := by
    refine ⟨huv, ?_, ?_⟩
    · intro w hw
      rcases Sym2.mem_iff.1 hw with rfl | rfl
      · exact (t52_mem_domain Λ τ _).1 u.2
      · exact (t52_mem_domain Λ τ _).1 v.2
    · rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
      exact heq
  rw [h] at hmem
  exact hmem

omit [Fintype V] in

theorem t52_degree_le {G : SimpleGraph V} {Δ : ℕ} (h : MaxDegLE G Δ) (v : V)
    {inst : Fintype (G.neighborSet v)} : @SimpleGraph.degree V G v inst ≤ Δ := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact h v

theorem t52_clauses {G : SimpleGraph V} {θ : ℝ} (hθ1 : θ ≤ 1 / 2)
    (h : ∀ (tau : PottsCI.PartialColouring V (Fin q)) (ℓ : V → Fin q → ℂ),
      (∀ (v : tau.FreeVertex) c, ‖ℓ v.val c - 1‖ < θ) →
      ZeroFreeness.LeeYang.normalizedFieldPartition tau G ℓ ≠ 0 ∧
        ((∀ v : tau.domain, ℓ v.val (tau.colour v) ≠ 0) →
          (ZeroFreeness.LeeYang.fullFieldPartition tau G ℓ ≠ 0 ↔
            ZeroFreeness.LeeYang.ProperPinning tau G)))
    (Λ : Set V) (τ : V → Fin q) (lam : V → Fin q → ℂ) :
      ((∀ u, u ∉ Λ → ∀ c, ‖lam u c - 1‖ < θ) → fieldNormPinned G Λ τ lam ≠ 0) ∧
      (pinnedMono G Λ τ = 0 → (∀ u, u ∉ Λ → ∀ c, ‖lam u c - 1‖ < θ) →
        (∀ v ∈ Λ, lam v (τ v) ≠ 0) → fieldPinned G Λ τ lam ≠ 0) ∧
      (pinnedMono G Λ τ = 0 → (∀ u c, ‖lam u c - 1‖ < θ) → fieldPinned G Λ τ lam ≠ 0) := by
  have hfree : (∀ u, u ∉ Λ → ∀ c, ‖lam u c - 1‖ < θ) →
      ∀ (v : (t52_tau Λ τ).FreeVertex) c, ‖lam v.val c - 1‖ < θ :=
    fun hl v c => hl v.1 (t52_freeEquiv Λ τ v).2 c
  have hclause2 : pinnedMono G Λ τ = 0 → (∀ u, u ∉ Λ → ∀ c, ‖lam u c - 1‖ < θ) →
      (∀ v ∈ Λ, lam v (τ v) ≠ 0) → fieldPinned G Λ τ lam ≠ 0 := by
    intro hm hl hp
    rw [t52_fieldPinned_eq]
    refine ((h (t52_tau Λ τ) lam (hfree hl)).2 (fun v => ?_)).2 (t52_properPinning G Λ τ hm)
    rw [t52_colour]
    exact hp v.1 ((t52_mem_domain Λ τ v.1).1 v.2)
  refine ⟨fun hl => ?_, hclause2, fun hm hl => ?_⟩
  · rw [t52_fieldNormPinned_eq]
    exact (h (t52_tau Λ τ) lam (hfree hl)).1
  · refine hclause2 hm (fun u _ c => hl u c) (fun v _ => ?_)
    intro hz
    have hh := hl v (τ v)
    rw [hz] at hh
    norm_num at hh
    linarith

theorem t52_of_girth {Δ g : ℕ} {θ : ℝ} (hθ1 : θ ≤ 1 / 2)
    (h : ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        (g : ℕ∞) ≤ G.egirth → (∀ v, G.degree v ≤ Δ) →
        ∀ (tau : PottsCI.PartialColouring V (Fin q)) (ℓ : V → Fin q → ℂ),
        (∀ (v : tau.FreeVertex) c, ‖ℓ v.val c - 1‖ < θ) →
        ZeroFreeness.LeeYang.normalizedFieldPartition tau G ℓ ≠ 0 ∧
          ((∀ v : tau.domain, ℓ v.val (tau.colour v) ≠ 0) →
            (ZeroFreeness.LeeYang.fullFieldPartition tau G ℓ ≠ 0 ↔
              ZeroFreeness.LeeYang.ProperPinning tau G))) :
    PolydiscZeroFree q
      (fun {V} [Fintype V] (G : SimpleGraph V) => MaxDegLE G Δ ∧ (g : ℕ∞) ≤ G.egirth) θ := by
  intro V _ G hG Λ τ lam
  exact t52_clauses hθ1 (fun tau ℓ hℓ => h G hG.2 (fun v => t52_degree_le hG.1 v) tau ℓ hℓ)
    Λ τ lam

end t52_bridge

end

end PottsCIZeroFree.Supplement

namespace PottsCIZeroFree.Supplement

open PottsCIZeroFree

theorem t52_polydisc_high_girth (q Δ : ℕ) (hΔ : 3 ≤ Δ) (hq : Δ + 3 ≤ q) :
    ∃ gLY : ℕ, 3 ≤ gLY ∧ ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧
      PolydiscZeroFree q
        (fun {V} [Fintype V] (G : SimpleGraph V) => MaxDegLE G Δ ∧ (gLY : ℕ∞) ≤ G.egirth) θ := by
  have hq' : Δ + 3 ≤ Fintype.card (Fin q) := by
    rw [Fintype.card_fin]; exact hq
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  obtain ⟨g, hg, θ, hθ, hθ1, h⟩ :=
    ZeroFreeness.LeeYang.high_girth_original_field_transfer.{0, 0} (C := Fin q) Δ hΔ hq'
  exact ⟨g, hg, θ, hθ, hθ1, t52_of_girth hθ1 h⟩

end PottsCIZeroFree.Supplement

open PottsCIZeroFree PottsCIZeroFree.Supplement in
theorem solution (q Δ : ℕ) (hΔ : 3 ≤ Δ) (hq : Δ + 3 ≤ q) :
    ∃ gLY : ℕ, 3 ≤ gLY ∧ ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧
      PolydiscZeroFree q
        (fun {V} [Fintype V] (G : SimpleGraph V) => MaxDegLE G Δ ∧ (gLY : ℕ∞) ≤ G.egirth) θ :=
  PottsCIZeroFree.Supplement.t52_polydisc_high_girth q Δ hΔ hq
