-- Prove2me | solution 1 for QuantumCycleColoring.FourColor.collision_eq_energy
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:48:56.06164+00:00
-- url     : https://prove2.me/submissions/fedf933f-06ec-4dba-8760-f46eb9751220

import Mathlib
import Definitions.hex_f9.hex_35.Def_FuchsVdGraaf_IsPOVM
import Definitions.hex_21.hex_b2.Def_QuantumCycleColoring_FourColor_MatrixAnalysis
import Definitions.hex_f3.hex_38.Def_QuantumCycleColoring_FourColor_CycleAlgorithm
import Theorems.hex_87.hex_72.Thm_QuantumCycleColoring_FourColor_lemma_4_7

open scoped Kronecker ComplexOrder
open QuantumCycleColoring.FourColor
open Matrix

namespace QuantumCycleColoring.FourColor.CE

lemma zmod_ne (n : ℕ) [NeZero n] (hn : 3 ≤ n) (k : ℕ) (hk1 : 0 < k) (hk2 : k < n) :
    ((k : ℕ) : ZMod n) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact absurd (Nat.le_of_dvd hk1 h) (by omega)

lemma one_ne (n : ℕ) [NeZero n] (hn : 3 ≤ n) : (1 : ZMod n) ≠ 0 := by
  have := zmod_ne n hn 1 (by omega) (by omega)
  simpa using this

lemma two_ne (n : ℕ) [NeZero n] (hn : 3 ≤ n) : (2 : ZMod n) ≠ 0 := by
  have := zmod_ne n hn 2 (by omega) (by omega)
  simpa using this

/-- Summing the product of POVM entries over all colourings with `c ℓ = c (ℓ+1) = i`. -/
lemma color_sum {q : ℕ} {β : Type} [Fintype β] [DecidableEq β] (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (P : Fin q → Matrix β β ℂ) (hsum : ∑ k, P k = 1) (ℓ : ZMod n) (i : Fin q)
    (u v : ZMod n → β) :
    ∑ c ∈ Finset.univ.filter (fun c : ZMod n → Fin q => c ℓ = i ∧ c (ℓ + 1) = i),
        ∏ j : ZMod n, P (c j) (u j) (v j) =
      ∏ j : ZMod n, (if j = ℓ ∨ j = ℓ + 1 then P i else 1) (u j) (v j) := by
  have hne : ℓ ≠ ℓ + 1 := by
    intro h
    have := one_ne n hn
    apply this
    have h2 : ℓ + 1 - ℓ = 0 := by rw [← h]; ring
    simpa using h2
  rw [Finset.sum_filter]
  have hpt : ∀ c : ZMod n → Fin q, (if c ℓ = i ∧ c (ℓ + 1) = i then
      ∏ j : ZMod n, P (c j) (u j) (v j) else 0) =
      ∏ j : ZMod n, ((if j = ℓ ∨ j = ℓ + 1 then (if c j = i then (1 : ℂ) else 0) else 1) *
        P (c j) (u j) (v j)) := by
    intro c
    rw [Finset.prod_mul_distrib]
    have hind : ∏ j : ZMod n, (if j = ℓ ∨ j = ℓ + 1 then (if c j = i then (1 : ℂ) else 0)
        else 1) = if c ℓ = i ∧ c (ℓ + 1) = i then 1 else 0 := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => j = ℓ ∨ j = ℓ + 1)]
      have h1 : Finset.univ.filter (fun j : ZMod n => j = ℓ ∨ j = ℓ + 1) = {ℓ, ℓ + 1} := by
        ext j; simp
      rw [h1, Finset.prod_pair hne]
      simp only [true_or, or_true, if_true]
      rw [Finset.prod_eq_one (fun j hj => by
        rw [Finset.mem_filter] at hj
        rw [if_neg hj.2]), mul_one]
      split_ifs <;> simp_all
    rw [hind]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun c _ => hpt c)]
  rw [← Fintype.prod_sum (fun j k => (if j = ℓ ∨ j = ℓ + 1 then (if k = i then (1 : ℂ) else 0)
    else 1) * P k (u j) (v j))]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j = ℓ ∨ j = ℓ + 1
  · simp only [hj, if_true, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
  · simp only [hj, if_false, one_mul]
    rw [← Matrix.sum_apply, hsum]


/-- The three special nodes `ℓ - 1, ℓ, ℓ + 1`. -/
def inK {n : ℕ} (ℓ : ZMod n) (j : ZMod n) : Prop := j = ℓ - 1 ∨ j = ℓ ∨ j = ℓ + 1

instance {n : ℕ} (ℓ : ZMod n) : DecidablePred (inK ℓ) := fun j => by
  unfold inK; infer_instance

lemma dist_facts (n : ℕ) [NeZero n] (hn : 3 ≤ n) (ℓ : ZMod n) :
    ℓ - 1 ≠ ℓ ∧ ℓ - 1 ≠ ℓ + 1 ∧ ℓ ≠ ℓ + 1 ∧ ℓ + 2 ≠ ℓ ∧ ℓ + 2 ≠ ℓ + 1 := by
  have h1 := one_ne n hn
  have h2 := two_ne n hn
  refine ⟨fun h => h1 ?_, fun h => h2 ?_, fun h => h1 ?_, fun h => h2 ?_, fun h => h1 ?_⟩
  · linear_combination -h
  · linear_combination -h
  · linear_combination -h
  · linear_combination h
  · linear_combination h

/-- Splitting a configuration on the cycle into the three special nodes and the rest. -/
def splitE (n : ℕ) [NeZero n] (hn : 3 ≤ n) (ℓ : ZMod n) (β : Type) :
    (ZMod n → β) ≃ (β × (β × β)) × ({j : ZMod n // ¬ inK ℓ j} → β) where
  toFun x := ((x (ℓ - 1), (x ℓ, x (ℓ + 1))), fun j => x j.1)
  invFun pr := fun j =>
    if h1 : j = ℓ - 1 then pr.1.1 else if h2 : j = ℓ then pr.1.2.1
    else if h3 : j = ℓ + 1 then pr.1.2.2 else pr.2 ⟨j, by simp only [inK]; tauto⟩
  left_inv x := by
    funext j
    simp only
    split_ifs with h1 h2 h3
    · rw [h1]
    · rw [h2]
    · rw [h3]
    · rfl
  right_inv pr := by
    obtain ⟨d1, d2, d3, -, -⟩ := dist_facts n hn ℓ
    obtain ⟨⟨a, b, c⟩, r⟩ := pr
    simp only [Prod.mk.injEq]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp
    · simp [Ne.symm d1]
    · simp [Ne.symm d2, Ne.symm d3]
    · funext ⟨j, hj⟩
      simp only [inK, not_or] at hj
      simp [hj.1, hj.2.1, hj.2.2]

lemma splitE_symm_apply (n : ℕ) [NeZero n] (hn : 3 ≤ n) (ℓ : ZMod n) (β : Type)
    (p : β × (β × β)) (r : {j : ZMod n // ¬ inK ℓ j} → β) :
    ((splitE n hn ℓ β).symm (p, r) (ℓ - 1) = p.1) ∧
    ((splitE n hn ℓ β).symm (p, r) ℓ = p.2.1) ∧
    ((splitE n hn ℓ β).symm (p, r) (ℓ + 1) = p.2.2) ∧
    (∀ j (hj : ¬ inK ℓ j), (splitE n hn ℓ β).symm (p, r) j = r ⟨j, hj⟩) := by
  obtain ⟨d1, d2, d3, -, -⟩ := dist_facts n hn ℓ
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [splitE]
  · simp [splitE, Ne.symm d1]
  · simp [splitE, Ne.symm d2, Ne.symm d3]
  · intro j hj
    have hj' := hj
    simp only [inK, not_or] at hj'
    simp [splitE, hj'.1, hj'.2.1, hj'.2.2]


/-- Three copies `(A₁B₁)(A₂B₂)(A₃B₃)` of the bipartite register. -/
abbrev I3 (d : Type) := (d × d) × ((d × d) × (d × d))

/-- `T = I_{A₁} ⊗ P_{B₁A₂} ⊗ P_{B₂A₃} ⊗ I_{B₃}`. -/
def T3 {d : Type} [DecidableEq d] (P : Matrix (d × d) (d × d) ℂ) : Matrix (I3 d) (I3 d) ℂ :=
  Matrix.of fun p p' =>
  (if p.1.1 = p'.1.1 then (1 : ℂ) else 0) * P (p.1.2, p.2.1.1) (p'.1.2, p'.2.1.1) *
    P (p.2.1.2, p.2.2.1) (p'.2.1.2, p'.2.2.1) * (if p.2.2.2 = p'.2.2.2 then 1 else 0)

lemma K_eval (n : ℕ) [NeZero n] (hn : 3 ≤ n) (ℓ : ZMod n) {d : Type} [Fintype d]
    [DecidableEq d] (P : Matrix (d × d) (d × d) ℂ) (p p' : I3 d)
    (r r' : {j : ZMod n // ¬ inK ℓ j} → d × d) :
    ∏ j : ZMod n, (if j = ℓ ∨ j = ℓ + 1 then P else 1)
        ((((splitE n hn ℓ (d × d)).symm (p, r)) (j - 1)).2,
          (((splitE n hn ℓ (d × d)).symm (p, r)) j).1)
        ((((splitE n hn ℓ (d × d)).symm (p', r')) (j - 1)).2,
          (((splitE n hn ℓ (d × d)).symm (p', r')) j).1) =
      T3 P p p' * (if r = r' then 1 else 0) := by
  set x := (splitE n hn ℓ (d × d)).symm (p, r) with hxdef
  set y := (splitE n hn ℓ (d × d)).symm (p', r') with hydef
  obtain ⟨hx1, hx2, hx3, hxr⟩ := splitE_symm_apply n hn ℓ (d × d) p r
  obtain ⟨hy1, hy2, hy3, hyr⟩ := splitE_symm_apply n hn ℓ (d × d) p' r'
  rw [← hxdef] at hx1 hx2 hx3 hxr
  rw [← hydef] at hy1 hy2 hy3 hyr
  obtain ⟨d1, d2, d3, d4, d5⟩ := dist_facts n hn ℓ
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => j = ℓ ∨ j = ℓ + 1)]
  have h1 : Finset.univ.filter (fun j : ZMod n => j = ℓ ∨ j = ℓ + 1) = {ℓ, ℓ + 1} := by
    ext j; simp
  rw [h1, Finset.prod_pair d3]
  simp only [true_or, or_true, if_true]
  rw [show ℓ + 1 - 1 = ℓ by ring, hx1, hx2, hx3, hy1, hy2, hy3]
  have h2 : ∀ j ∈ Finset.univ.filter (fun j : ZMod n => ¬(j = ℓ ∨ j = ℓ + 1)),
      (if j = ℓ ∨ j = ℓ + 1 then P else 1) (((x (j - 1)).2, (x j).1))
        (((y (j - 1)).2, (y j).1)) =
      if ((x (j - 1)).2, (x j).1) = ((y (j - 1)).2, (y j).1) then 1 else 0 := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [if_neg hj.2, Matrix.one_apply]
  rw [Finset.prod_congr rfl h2, Finset.prod_boole]
  have hiff : (∀ j ∈ Finset.univ.filter (fun j : ZMod n => ¬(j = ℓ ∨ j = ℓ + 1)),
      ((x (j - 1)).2, (x j).1) = ((y (j - 1)).2, (y j).1)) ↔
      (p.1.1 = p'.1.1 ∧ p.2.2.2 = p'.2.2.2 ∧ r = r') := by
    constructor
    · intro H
      have H' : ∀ j, ¬(j = ℓ ∨ j = ℓ + 1) → (x (j - 1)).2 = (y (j - 1)).2 ∧ (x j).1 = (y j).1 :=
        fun j hj => Prod.mk.inj (H j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
      refine ⟨?_, ?_, ?_⟩
      · have := (H' (ℓ - 1) (fun h => h.elim d1 d2)).2
        rwa [hx1, hy1] at this
      · have := (H' (ℓ + 2) (fun h => h.elim d4 d5)).1
        rwa [show ℓ + 2 - 1 = ℓ + 1 by ring, hx3, hy3] at this
      · funext ⟨k, hk⟩
        have hk' : ¬(k = ℓ - 1 ∨ k = ℓ ∨ k = ℓ + 1) := hk
        rw [← hxr k hk, ← hyr k hk]
        have hA := (H' k (fun h => hk' (Or.inr h))).2
        have hB := (H' (k + 1) (by
          rintro (h | h)
          · apply hk'; left; linear_combination h
          · apply hk'; right; left; linear_combination h)).1
        rw [show k + 1 - 1 = k by ring] at hB
        exact Prod.ext hA hB
    · rintro ⟨ha1, hb3, hr⟩ j hj
      rw [Finset.mem_filter] at hj
      have hj := hj.2
      rw [Prod.mk.injEq]
      constructor
      · by_cases hk3 : j - 1 = ℓ + 1
        · rw [hk3, hx3, hy3]; exact hb3
        · have hk : ¬ inK ℓ (j - 1) := by
            simp only [inK]
            rintro (h | h | h)
            · apply hj; left; linear_combination h
            · apply hj; right; linear_combination h
            · exact hk3 h
          rw [hxr _ hk, hyr _ hk, hr]
      · by_cases hl1 : j = ℓ - 1
        · rw [hl1, hx1, hy1]; exact ha1
        · have hk : ¬ inK ℓ j := by
            simp only [inK]
            exact fun h => h.elim hl1 hj
          rw [hxr _ hk, hyr _ hk, hr]
  simp only [hiff, T3, Matrix.of_apply]
  by_cases ha : p.1.1 = p'.1.1 <;> by_cases hb : p.2.2.2 = p'.2.2.2 <;> by_cases hr : r = r' <;>
    simp [ha, hb, hr] <;> ring


/-- `Φ = Ψ ⊗ Ψ ⊗ Ψ`. -/
def phi3 {d : Type} (Ψ : d × d → ℂ) : I3 d → ℂ := fun p => Ψ p.1 * (Ψ p.2.1 * Ψ p.2.2)

lemma sum_ite_cc {ι : Type} [Fintype ι] (c : Prop) [Decidable c] (f : ι → ℂ) :
    ∑ i, (if c then f i else 0) = if c then ∑ i, f i else 0 := by
  split_ifs <;> simp

lemma sum10 {α : Type} [Fintype α] (f : α → α → α → α → α → α → α → α → α → α → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ e, ∑ g, ∑ h, ∑ i, ∑ j, ∑ k, ∑ l, f a b c e g h i j k l) =
      ∑ t : α × α × α × α × α × α × α × α × α × α,
        f t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1
          t.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2 := by
  simp only [Fintype.sum_prod_type]

/-- The re-indexing matching the two ten-fold sums. -/
def perm10 (α : Type) : (α × α × α × α × α × α × α × α × α × α) ≃
    (α × α × α × α × α × α × α × α × α × α) where
  toFun := fun ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9⟩ => (y9, y0, y1, y2, y3, y8, y4, y5, y6, y7)
  invFun := fun ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9⟩ => (x1, x2, x3, x4, x6, x7, x8, x9, x5, x0)
  left_inv := fun ⟨_, _, _, _, _, _, _, _, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _, _, _, _, _, _, _, _⟩ => rfl

lemma trace_eq_form {d : Type} [Fintype d] [DecidableEq d] (P : Matrix (d × d) (d × d) ℂ)
    (Ψ : d × d → ℂ) :
    Matrix.trace ((P ⊗ₖ P) * Matrix.reindex (regAssoc d) (regAssoc d)
      ((ptraceA (ketBra Ψ) ⊗ₖ ketBra Ψ) ⊗ₖ ptraceB (ketBra Ψ))) =
      ∑ p : I3 d, ∑ p' : I3 d, star (phi3 Ψ p) * T3 P p p' * phi3 Ψ p' := by
  conv_lhs => simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, regAssoc,
    Equiv.coe_fn_symm_mk, ketBra, Matrix.vecMulVec_apply, ptraceA, ptraceB, Finset.sum_mul,
    Finset.mul_sum, Pi.star_apply]
  conv_rhs => simp only [phi3, T3, Matrix.of_apply, Fintype.sum_prod_type, star_mul', mul_ite,
    ite_mul, mul_one, one_mul, mul_zero, zero_mul, sum_ite_cc, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [sum10, sum10]
  refine Fintype.sum_equiv (perm10 d) _ _ (fun t => ?_)
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9⟩ := t
  simp only [perm10, Equiv.coe_fn_mk]
  ring

lemma prod_split (n : ℕ) [NeZero n] (hn : 3 ≤ n) (ℓ : ZMod n) (g : ZMod n → ℂ) :
    ∏ j : ZMod n, g j = g (ℓ - 1) * (g ℓ * g (ℓ + 1)) *
      ∏ k : {j : ZMod n // ¬ inK ℓ j}, g k.1 := by
  obtain ⟨d1, d2, d3, -, -⟩ := dist_facts n hn ℓ
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (inK ℓ)]
  have h1 : Finset.univ.filter (inK ℓ) = {ℓ - 1, ℓ, ℓ + 1} := by
    ext j; simp [inK]
  rw [h1, Finset.prod_insert (by simp [d1, d2]), Finset.prod_insert (by simp [d3]),
    Finset.prod_singleton]
  congr 1
  exact Finset.prod_subtype _ (fun j => by simp) g

lemma norm_one {d : Type} [Fintype d] (Λ : Matrix d d ℂ) (hΛF : frobNorm Λ = 1) :
    ∑ β : d × d, vecM (conjM Λ) β * star (vecM (conjM Λ) β) = 1 := by
  have h : ∑ i, ∑ j, ‖Λ i j‖ ^ 2 = 1 := by
    have h0 : 0 ≤ ∑ i, ∑ j, ‖Λ i j‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
    have := hΛF
    rw [frobNorm, Real.sqrt_eq_one] at this
    exact this
  have h2 : ∀ β : d × d, vecM (conjM Λ) β * star (vecM (conjM Λ) β) =
      ((‖Λ β.1 β.2‖ ^ 2 : ℝ) : ℂ) := by
    intro β
    simp only [vecM, conjM, Matrix.map_apply, star_star]
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [h2, Fintype.sum_prod_type]
  rw [← Complex.ofReal_one, ← h]
  push_cast
  rfl


lemma prodPsi (n : ℕ) [NeZero n] (hn : 3 ≤ n) (ℓ : ZMod n) {d : Type} (Ψ : d × d → ℂ)
    (p : I3 d) (r : {j : ZMod n // ¬ inK ℓ j} → d × d) :
    ∏ j : ZMod n, Ψ ((splitE n hn ℓ (d × d)).symm (p, r) j) =
      phi3 Ψ p * ∏ k : {j : ZMod n // ¬ inK ℓ j}, Ψ (r k) := by
  obtain ⟨hx1, hx2, hx3, hxr⟩ := splitE_symm_apply n hn ℓ (d × d) p r
  rw [prod_split n hn ℓ, hx1, hx2, hx3]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [hxr k.1 k.2]

lemma main_identity (n : ℕ) [NeZero n] (hn : 3 ≤ n) (ℓ : ZMod n) {d : Type} [Fintype d]
    [DecidableEq d] {q : ℕ} (P : Fin q → Matrix (d × d) (d × d) ℂ) (hsum : ∑ k, P k = 1)
    (i : Fin q) (Ψ : d × d → ℂ) (hΨ : ∑ β : d × d, Ψ β * star (Ψ β) = 1) :
    ∑ c ∈ Finset.univ.filter (fun c : ZMod n → Fin q => c ℓ = i ∧ c (ℓ + 1) = i),
      ∑ x : ZMod n → d × d, ∑ y : ZMod n → d × d,
        (∏ j : ZMod n, P (c j) ((x (j - 1)).2, (x j).1) ((y (j - 1)).2, (y j).1)) *
          ∏ j : ZMod n, ketBra Ψ (y j) (x j) =
      ∑ p : I3 d, ∑ p' : I3 d, star (phi3 Ψ p) * T3 (P i) p p' * phi3 Ψ p' := by
  -- move the colouring sum inside and evaluate it
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ.filter _) (t := Finset.univ)]
  simp_rw [← Finset.sum_mul]
  simp_rw [color_sum n hn P hsum ℓ i]
  -- re-index both configurations
  rw [← (splitE n hn ℓ (d × d)).symm.sum_comp]
  simp_rw [← (splitE n hn ℓ (d × d)).symm.sum_comp (fun y =>
    (∏ j : ZMod n, (if j = ℓ ∨ j = ℓ + 1 then P i else 1)
      ((((splitE n hn ℓ (d × d)).symm _) (j - 1)).2, (((splitE n hn ℓ (d × d)).symm _) j).1)
      (((y (j - 1)).2, (y j).1))) *
      ∏ j : ZMod n, ketBra Ψ (y j) (((splitE n hn ℓ (d × d)).symm _) j))]
  simp only [Fintype.sum_prod_type (α₁ := I3 d) (α₂ := {j : ZMod n // ¬ inK ℓ j} → d × d)]
  simp only [K_eval n hn ℓ (P i)]
  have hR : ∀ (p : I3 d) (r : {j : ZMod n // ¬ inK ℓ j} → d × d) (p' : I3 d)
      (r' : {j : ZMod n // ¬ inK ℓ j} → d × d),
      ∏ j : ZMod n, ketBra Ψ ((splitE n hn ℓ (d × d)).symm (p', r') j)
        ((splitE n hn ℓ (d × d)).symm (p, r) j) =
      (phi3 Ψ p' * ∏ k : {j : ZMod n // ¬ inK ℓ j}, Ψ (r' k)) *
        star (phi3 Ψ p * ∏ k : {j : ZMod n // ¬ inK ℓ j}, Ψ (r k)) := by
    intro p r p' r'
    simp only [ketBra, Matrix.vecMulVec_apply, Pi.star_apply]
    rw [Finset.prod_mul_distrib, ← star_prod, prodPsi, prodPsi]
  simp only [hR]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hRr : ∑ r : {j : ZMod n // ¬ inK ℓ j} → d × d,
      (∏ k : {j : ZMod n // ¬ inK ℓ j}, Ψ (r k)) *
        star (∏ k : {j : ZMod n // ¬ inK ℓ j}, Ψ (r k)) = 1 := by
    simp_rw [star_prod, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (_ : {j : ZMod n // ¬ inK ℓ j}) (β : d × d) => Ψ β * star (Ψ β))]
    simp only [hΨ, Finset.prod_const_one]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p' _ => ?_
  calc ∑ r : {j : ZMod n // ¬ inK ℓ j} → d × d, T3 (P i) p p' *
        ((phi3 Ψ p' * ∏ k : {j : ZMod n // ¬ inK ℓ j}, Ψ (r k)) *
          star (phi3 Ψ p * ∏ k : {j : ZMod n // ¬ inK ℓ j}, Ψ (r k)))
      = (star (phi3 Ψ p) * T3 (P i) p p' * phi3 Ψ p') *
          ∑ r : {j : ZMod n // ¬ inK ℓ j} → d × d,
            (∏ k : {j : ZMod n // ¬ inK ℓ j}, Ψ (r k)) *
              star (∏ k : {j : ZMod n // ¬ inK ℓ j}, Ψ (r k)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [star_mul']
        ring
    _ = star (phi3 Ψ p) * T3 (P i) p p' * phi3 Ψ p' := by rw [hRr, mul_one]

end QuantumCycleColoring.FourColor.CE

open QuantumCycleColoring.FourColor.CE

/-- §6.1, proof of Theorem 6.1, display on p.41 (Gur–Li, STOC 2027 #515): for the normal-form
algorithm with state `|Ψ⟩ = vec(Λ̄)` (PSD `Λ`, `‖Λ‖_F = 1`) and a `q`-outcome POVM (`q ≥ 2`) `{P_i}` on
`ℂ^d ⊗ ℂ^d`, on every directed `n`-cycle with `n ≥ 3`, for every node `ℓ` and colour `i`,
`Pr[c_ℓ = c_{ℓ+1} = i] = E_Λ(P_i)`, the left side being the marginal of the Born-rule output
distribution of all `n` nodes. -/
theorem solution (q : ℕ) (hq : 2 ≤ q) {d : Type} [Fintype d] [DecidableEq d]
    (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1)
    (P : Fin q → Matrix (d × d) (d × d) ℂ) (hP : FuchsVdGraaf.IsPOVM P)
    (n : ℕ) [NeZero n] (hn : 3 ≤ n) (ℓ : ZMod n) (i : Fin q) :
    ∑ c ∈ Finset.univ.filter (fun c : ZMod n → Fin q => c ℓ = i ∧ c (ℓ + 1) = i),
        outputProb n (vecConjState Λ) P c = energy Λ (P i) := by
  obtain ⟨hpsd, hsum⟩ := hP
  have hPi := hpsd i
  have hPIi : (1 - P i).PosSemidef := by
    have h : 1 - P i = ∑ k ∈ Finset.univ.erase i, P k := by
      rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      abel
    rw [h]
    exact Matrix.posSemidef_sum _ (fun k _ => hpsd k)
  obtain ⟨-, h47⟩ := QuantumCycleColoring.FourColor.lemma_4_7 (P i) hPi hPIi Λ hΛ hΛF
  have hE : energy Λ (P i) = (∑ p : I3 d, ∑ p' : I3 d, star (phi3 (vecM (conjM Λ)) p) *
      T3 (P i) p p' * phi3 (vecM (conjM Λ)) p').re := by
    rw [← trace_eq_form, ← h47]
    simp
  rw [hE, ← main_identity n hn ℓ P hsum i (vecM (conjM Λ)) (norm_one Λ hΛF)]
  simp only [outputProb, vecConjState, Complex.re_sum]
