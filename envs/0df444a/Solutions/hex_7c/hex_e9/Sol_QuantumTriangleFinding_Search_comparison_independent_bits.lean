-- Prove2me | solution 1 for QuantumTriangleFinding.Search.comparison_independent_bits
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T22:11:34.315925+00:00
-- url     : https://prove2.me/submissions/aadc06de-6cea-45a8-9ccd-277a820a8b0f

import Definitions.hex_19.hex_dd.Def_QuantumTriangleFinding_Search_ConditionalOperators

set_option autoImplicit false
open scoped BigOperators
noncomputable section
namespace QuantumTriangleFinding.Search

theorem bern_factor {n : ℕ} (p : ℝ) (u : Fin n → Bool) (b : Bool) :
    bernoulli p (Fin.snoc u b) = bernoulli p u * (if b then p else 1 - p) := by
  unfold bernoulli
  rw [Fin.prod_univ_castSucc]
  simp [Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc]

theorem bern_pos {I : Type} [Fintype I] {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (x : I → Bool) : 0 < bernoulli p x := by
  unfold bernoulli
  apply Finset.prod_pos
  intro i _
  split_ifs <;> linarith

theorem bern_nonneg {I : Type} [Fintype I] {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (x : I → Bool) : 0 ≤ bernoulli p x :=
  (bern_pos hp hp1 x).le

theorem isProb_iff {X : Type} [Fintype X] (ρ : X → ℝ) :
    IsProbability ρ ↔ (∀ v, 0 ≤ ρ v) ∧ ∑ v, ρ v = 1 := Iff.rfl

theorem sum_snoc {n : ℕ} (F : (Fin (n+1) → Bool) → ℝ) :
    ∑ x, F x = ∑ u, (F (Fin.snoc u false) + F (Fin.snoc u true)) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ => Bool)) F]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Fintype.sum_bool]
  apply Finset.sum_congr rfl
  intro u _
  simp [Fin.snocEquiv]
  ring

theorem eventProb_snoc {n : ℕ} (p : ℝ) (Ω : Set (Fin (n+1) → Bool)) :
    eventProb (bernoulli p) Ω =
      eventProb (bernoulli p) {u | Fin.snoc u false ∈ Ω} * (1 - p) +
      eventProb (bernoulli p) {u | Fin.snoc u true ∈ Ω} * p := by
  classical
  unfold eventProb
  rw [sum_snoc]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    rw [bern_factor]
    simp
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    rw [bern_factor]
    simp

theorem eventProb_pos_of_nonempty {I : Type} [Fintype I] {p : ℝ} (hp : 0 < p)
    (hp1 : p < 1) {Ω : Set (I → Bool)} (hne : Ω.Nonempty) :
    0 < eventProb (bernoulli p) Ω := by
  classical
  unfold eventProb
  obtain ⟨x, hx⟩ := hne
  apply Finset.sum_pos' (fun y _ => by
    split_ifs with hy
    · exact bern_nonneg hp hp1 y
    · exact le_rfl) ⟨x, Finset.mem_univ x, by rw [if_pos hx]; exact bern_pos hp hp1 x⟩

theorem cond_mem {I : Type} [Fintype I] (ρ : (I → Bool) → ℝ) {A : Set (I → Bool)}
    {x : I → Bool} (h : x ∈ A) :
    condition ρ A x = ρ x / eventProb ρ A := by
  classical
  unfold condition
  rw [if_pos h]

theorem cond_not_mem {I : Type} [Fintype I] (ρ : (I → Bool) → ℝ) {A : Set (I → Bool)}
    {x : I → Bool} (h : x ∉ A) :
    condition ρ A x = 0 := by
  classical
  unfold condition
  rw [if_neg h]

theorem cond_nonneg {I : Type} [Fintype I] {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {Ω : Set (I → Bool)} (hne : Ω.Nonempty) (x : I → Bool) :
    0 ≤ condition (bernoulli p) Ω x := by
  by_cases hx : x ∈ Ω
  · rw [cond_mem _ hx]
    exact div_nonneg (bern_nonneg hp hp1 x) (eventProb_pos_of_nonempty hp hp1 hne).le
  · rw [cond_not_mem _ hx]


theorem cond_total {I : Type} [Fintype I] {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {Ω : Set (I → Bool)} (hne : Ω.Nonempty) :
    ∑ x, condition (bernoulli p) Ω x = 1 := by
  classical
  have hZ : eventProb (bernoulli p) Ω ≠ 0 := ne_of_gt (eventProb_pos_of_nonempty hp hp1 hne)
  rw [show (∑ x, condition (bernoulli p) Ω x) =
      ∑ x, (if x ∈ Ω then bernoulli p x else 0) / eventProb (bernoulli p) Ω from by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ Ω
    · rw [if_pos hx, cond_mem _ hx]
    · rw [if_neg hx, cond_not_mem _ hx]; simp]
  rw [← Finset.sum_div]
  have hev : eventProb (bernoulli p) Ω = ∑ x, if x ∈ Ω then bernoulli p x else 0 := rfl
  rw [hev]
  exact div_self hZ

theorem bitsLE_snoc {n : ℕ} {x y : Fin (n+1) → Bool} :
    BitsLE x y ↔ BitsLE (Fin.init x) (Fin.init y) ∧ (x (Fin.last n) = true → y (Fin.last n) = true) := by
  constructor
  · intro h
    constructor
    · intro i hi
      have := h i.castSucc hi
      simpa [Fin.init] using this
    · intro hx
      exact h (Fin.last n) hx
  · rintro ⟨h1, h2⟩ i hi
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · have := h1 j hi
      simpa [Fin.init] using this
    · exact h2 hi

theorem bitsLE_snoc_of {n : ℕ} {u v : Fin n → Bool} {a b : Bool}
    (h : BitsLE u v) (hab : a = true → b = true) :
    BitsLE (Fin.snoc u a) (Fin.snoc v b) := by
  intro i hi
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · simp only [Fin.snoc_castSucc] at hi ⊢
    exact h j hi
  · simp only [Fin.snoc_last] at hi ⊢
    exact hab hi

theorem downward_snoc {n : ℕ} {Ω : Set (Fin (n + 1) → Bool)} (hdown : DownwardClosed Ω) :
    DownwardClosed {u : Fin n → Bool | Fin.snoc u false ∈ Ω} ∧
    DownwardClosed {u : Fin n → Bool | Fin.snoc u true ∈ Ω} := by
  constructor <;> intro x y hxy hy
  · exact hdown (bitsLE_snoc_of hxy (by simp)) hy
  · exact hdown (bitsLE_snoc_of hxy (by simp)) hy

theorem increasing_snoc {n : ℕ} {A : Set (Fin (n + 1) → Bool)} (hA : Increasing A) :
    Increasing {u : Fin n → Bool | Fin.snoc u false ∈ A} ∧
    Increasing {u : Fin n → Bool | Fin.snoc u true ∈ A} := by
  constructor <;> intro x y hxy hx
  · exact hA (bitsLE_snoc_of hxy (by simp)) hx
  · exact hA (bitsLE_snoc_of hxy (by simp)) hx

theorem eventProb_mono {X : Type} [Fintype X] (ρ : X → ℝ) (hρ : ∀ x, 0 ≤ ρ x)
    {A B : Set X} (hAB : A ⊆ B) : eventProb ρ A ≤ eventProb ρ B := by
  classical
  unfold eventProb
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : x ∈ A
  · rw [if_pos hx, if_pos (hAB hx)]
  · rw [if_neg hx]
    split_ifs
    · exact hρ x
    · exact le_rfl

theorem bern_total {I : Type} [Fintype I] (p : ℝ) : ∑ x : I → Bool, bernoulli p x = 1 := by
  classical
  have h : (@Finset.univ (I → Bool) bitsFintype) = (@Finset.univ (I → Bool) Pi.instFintype) := by
    ext y
    simp
  unfold bernoulli
  rw [h, ← Fintype.prod_sum (fun (i : I) (b : Bool) => if b then p else 1 - p)]
  simp

theorem eventProb_le_one {I : Type} [Fintype I] {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (Ω : Set (I → Bool)) : eventProb (bernoulli p) Ω ≤ 1 := by
  classical
  have hnn : 0 ≤ ∑ x, (if x ∈ Ω then (0:ℝ) else bernoulli p x) := by
    apply Finset.sum_nonneg
    intro y _
    split_ifs
    · exact le_rfl
    · exact bern_nonneg hp hp1 y
  have hsplit : eventProb (bernoulli p) Ω +
      (∑ x, if x ∈ Ω then (0:ℝ) else bernoulli p x) = 1 := by
    rw [← bern_total (I := I) p]
    unfold eventProb
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : y ∈ Ω <;> simp [hy]
  linarith


theorem sum_pair_snoc {n : ℕ} (F : ((Fin (n+1) → Bool) × (Fin (n+1) → Bool)) → ℝ) :
    ∑ z, F z =
    ∑ u, ∑ v, ∑ a, ∑ b, F (Fin.snoc u a, Fin.snoc v b) := by
  classical
  let e : ((Fin n → Bool) × (Fin n → Bool)) × (Bool × Bool) ≃
      ((Fin (n+1) → Bool) × (Fin (n+1) → Bool)) := {
    toFun := fun p => (Fin.snoc p.1.1 p.2.1, Fin.snoc p.1.2 p.2.2)
    invFun := fun q => ((Fin.init q.1, Fin.init q.2), (q.1 (Fin.last n), q.2 (Fin.last n)))
    left_inv := by
      intro ⟨⟨u, v⟩, ⟨a, b⟩⟩
      simp [Fin.init_snoc, Fin.snoc_last]
    right_inv := by
      intro ⟨x, y⟩
      simp only [Prod.mk.injEq]
      exact ⟨Fin.snoc_init_self (q := x), Fin.snoc_init_self (q := y)⟩ }
  rw [← Equiv.sum_comp e F]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rfl

theorem ext_row_of {n : ℕ} (πk : ((Fin n → Bool) × (Fin n → Bool)) → ℝ) (c : ℝ) (a b : Bool)
    (x : Fin (n+1) → Bool) :
    (∑ y : Fin (n+1) → Bool, c * πk (Fin.init x, Fin.init y)
      * (if x (Fin.last n) = a ∧ y (Fin.last n) = b then (1:ℝ) else 0))
    = if x (Fin.last n) = a then c * (∑ v, πk (Fin.init x, v)) else 0 := by
  classical
  by_cases hx : x (Fin.last n) = a
  · rw [if_pos hx, sum_snoc]
    have hterm : ∀ u : Fin n → Bool,
        c * πk (Fin.init x, Fin.init (Fin.snoc u false : Fin (n+1) → Bool))
          * (if x (Fin.last n) = a ∧ (Fin.snoc u false : Fin (n+1) → Bool) (Fin.last n) = b then (1:ℝ) else 0)
        + c * πk (Fin.init x, Fin.init (Fin.snoc u true : Fin (n+1) → Bool))
          * (if x (Fin.last n) = a ∧ (Fin.snoc u true : Fin (n+1) → Bool) (Fin.last n) = b then (1:ℝ) else 0)
        = c * πk (Fin.init x, u) := by
      intro u
      simp only [Fin.init_snoc, Fin.snoc_last]
      cases a <;> cases b <;> simp [hx]
    rw [Finset.sum_congr rfl (fun u _ => hterm u), ← Finset.mul_sum]
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro y _
    rw [if_neg (fun h => hx h.1)]
    simp

theorem ext_col_of {n : ℕ} (πk : ((Fin n → Bool) × (Fin n → Bool)) → ℝ) (c : ℝ) (a b : Bool)
    (y : Fin (n+1) → Bool) :
    (∑ x : Fin (n+1) → Bool, c * πk (Fin.init x, Fin.init y)
      * (if x (Fin.last n) = a ∧ y (Fin.last n) = b then (1:ℝ) else 0))
    = if y (Fin.last n) = b then c * (∑ u, πk (u, Fin.init y)) else 0 := by
  classical
  by_cases hy : y (Fin.last n) = b
  · rw [if_pos hy, sum_snoc]
    have hterm : ∀ u : Fin n → Bool,
        c * πk (Fin.init (Fin.snoc u false : Fin (n+1) → Bool), Fin.init y)
          * (if (Fin.snoc u false : Fin (n+1) → Bool) (Fin.last n) = a ∧ y (Fin.last n) = b then (1:ℝ) else 0)
        + c * πk (Fin.init (Fin.snoc u true : Fin (n+1) → Bool), Fin.init y)
          * (if (Fin.snoc u true : Fin (n+1) → Bool) (Fin.last n) = a ∧ y (Fin.last n) = b then (1:ℝ) else 0)
        = c * πk (u, Fin.init y) := by
      intro u
      simp only [Fin.init_snoc, Fin.snoc_last]
      cases a <;> cases b <;> simp [hy]
    rw [Finset.sum_congr rfl (fun u _ => hterm u), ← Finset.mul_sum]
  · rw [if_neg hy]
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg (fun h => hy h.2)]
    simp

theorem eventProb_le_of_coupling {n : ℕ} (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (Ω : Set (Fin n → Bool)) (hne : Ω.Nonempty)
    (π : ((Fin n → Bool) × (Fin n → Bool)) → ℝ)
    (hπ1 : IsProbability π)
    (hπ2 : ∀ x, ∑ y, π (x, y) = condition (bernoulli p) Ω x)
    (hπ3 : ∀ y, ∑ x, π (x, y) = bernoulli p y)
    (hπ4 : ∀ x y, 0 < π (x, y) → BitsLE x y) :
    ∀ A : Set (Fin n → Bool), Increasing A →
      eventProb (condition (bernoulli p) Ω) A ≤ eventProb (bernoulli p) A := by
  classical
  intro A hA
  have hnnπ : ∀ x y, 0 ≤ π (x, y) := fun x y => hπ1.1 (x, y)
  have hzero : ∀ x y, x ∈ A → y ∉ A → π (x, y) = 0 := by
    intro x y hx hy
    by_contra hπxy
    have hpos : 0 < π (x, y) := lt_of_le_of_ne (hnnπ x y) (Ne.symm hπxy)
    have hle := hπ4 x y hpos
    exact hy (hA hle hx)
  have hAA : ∑ x, ∑ y, (if x ∈ A ∧ y ∈ A then π (x, y) else 0) =
      ∑ x, ∑ y, (if x ∈ A then π (x, y) else 0) := by
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · rw [if_pos ⟨hx, hy⟩, if_pos hx]
    · rw [if_neg (fun h => hy h.2), if_pos hx, hzero x y hx hy]
    · rw [if_neg (fun h => hx h.1), if_neg hx]
    · rw [if_neg (fun h => hx h.1), if_neg hx]
  have hsum : ∑ x, ∑ y, (if x ∈ A then π (x, y) else 0) ≤
      ∑ x, ∑ y, (if y ∈ A then π (x, y) else 0) := by
    rw [← hAA]
    apply Finset.sum_le_sum; intro x _
    apply Finset.sum_le_sum; intro y _
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · rw [if_pos ⟨hx, hy⟩, if_pos hy]
    · rw [if_neg (fun h => hy h.2), if_neg hy]
    · rw [if_neg (fun h => hx h.1), if_pos hy]
      exact hnnπ x y
    · rw [if_neg (fun h => hx h.1), if_neg hy]
  have hleft : eventProb (condition (bernoulli p) Ω) A =
      ∑ x, ∑ y, (if x ∈ A then π (x, y) else 0) := by
    unfold eventProb
    apply Finset.sum_congr rfl; intro x _
    rw [← hπ2 x]
    by_cases hx : x ∈ A
    · rw [if_pos hx]
      apply Finset.sum_congr rfl; intro y _
      rw [if_pos hx]
    · simp only [if_neg hx, Finset.sum_const_zero]
  have hright : eventProb (bernoulli p) A =
      ∑ x, ∑ y, (if y ∈ A then π (x, y) else 0) := by
    unfold eventProb
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    rw [← hπ3 y]
    by_cases hy : y ∈ A
    · rw [if_pos hy]
      apply Finset.sum_congr rfl; intro x _
      rw [if_pos hy]
    · simp only [if_neg hy, Finset.sum_const_zero]
  rw [hleft, hright]
  exact hsum

theorem condAF_eq {k : ℕ} (p : ℝ) {Ω' : Set (Fin (k+1) → Bool)} {x : Fin (k+1) → Bool}
    (hx : x (Fin.last k) = false) :
    condition (bernoulli p) Ω' x
      = @ite ℝ (Fin.init x ∈ {u | Fin.snoc u false ∈ Ω'}) (Classical.propDecidable _)
        (bernoulli p (Fin.init x) * (1 - p) / eventProb (bernoulli p) Ω') 0 := by
  classical
  have hxx : Fin.snoc (Fin.init x) false = x := by
    have h := Fin.snoc_init_self (q := x)
    rw [hx] at h
    exact h
  by_cases hmem : Fin.init x ∈ {u | Fin.snoc u false ∈ Ω'}
  · have hxmem : x ∈ Ω' := by rw [← hxx]; exact hmem
    rw [if_pos hmem, cond_mem _ hxmem, ← hxx, bern_factor]
    simp
  · have hxmem : x ∉ Ω' := by rwa [← hxx]
    rw [if_neg hmem, cond_not_mem _ hxmem]

theorem condAT_eq {k : ℕ} (p : ℝ) {Ω' : Set (Fin (k+1) → Bool)} {x : Fin (k+1) → Bool}
    (hx : x (Fin.last k) = true) :
    condition (bernoulli p) Ω' x
      = @ite ℝ (Fin.init x ∈ {u | Fin.snoc u true ∈ Ω'}) (Classical.propDecidable _)
        (bernoulli p (Fin.init x) * p / eventProb (bernoulli p) Ω') 0 := by
  classical
  have hxx : Fin.snoc (Fin.init x) true = x := by
    have h := Fin.snoc_init_self (q := x)
    rw [hx] at h
    exact h
  by_cases hmem : Fin.init x ∈ {u | Fin.snoc u true ∈ Ω'}
  · have hxmem : x ∈ Ω' := by rw [← hxx]; exact hmem
    rw [if_pos hmem, cond_mem _ hxmem, ← hxx, bern_factor]
    simp
  · have hxmem : x ∉ Ω' := by rwa [← hxx]
    rw [if_neg hmem, cond_not_mem _ hxmem]

theorem bernAT {k : ℕ} (p : ℝ) {y : Fin (k+1) → Bool} (hy : y (Fin.last k) = true) :
    bernoulli p y = bernoulli p (Fin.init y) * p := by
  have hxx : Fin.snoc (Fin.init y) true = y := by
    have h := Fin.snoc_init_self (q := y)
    rw [hy] at h
    exact h
  rw [← hxx, bern_factor]
  simp

theorem bernAF {k : ℕ} (p : ℝ) {y : Fin (k+1) → Bool} (hy : y (Fin.last k) = false) :
    bernoulli p y = bernoulli p (Fin.init y) * (1 - p) := by
  have hxx : Fin.snoc (Fin.init y) false = y := by
    have h := Fin.snoc_init_self (q := y)
    rw [hy] at h
    exact h
  rw [← hxx, bern_factor]
  simp

/-- Piecewise coupling on blocks.  Coefficients:
    FF: `1-p` with πF,  FT: `γ` with πF,  TT: `s` with πT,
    where `s = ET*p/Z`, `γ = t-(1-p)`, `t = EF*(1-p)/Z`.
    Nonnegativity of γ: `t ≥ 1-p` is *false* in general, so γ is replaced below
    by the γ' = p - s form; see `coupling_main_aux` (the pieces are FF with πF
    split, FT with πF, TF with πT). -/
theorem coupling_main_aux {n : ℕ} (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (Ω' : Set (Fin n → Bool)) (hne : Ω'.Nonempty) (hdown : DownwardClosed Ω') :
    ∃ π : ((Fin n → Bool) × (Fin n → Bool)) → ℝ,
      IsProbability π ∧
      (∀ x, ∑ y, π (x, y) = condition (bernoulli p) Ω' x) ∧
      (∀ y, ∑ x, π (x, y) = bernoulli p y) ∧
      (∀ x y, 0 < π (x, y) → BitsLE x y) := by
  classical
  induction n with
  | zero =>
    refine ⟨fun z => condition (bernoulli p) Ω' z.1 * bernoulli p z.2, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro ⟨x, y⟩
        exact mul_nonneg (cond_nonneg hp hp1 hne x) (bern_nonneg hp hp1 y)
      · simp only [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        have h1 : ∑ x : Fin 0 → Bool, condition (bernoulli p) Ω' x = 1 := cond_total hp hp1 hne
        have h2 : ∑ y : Fin 0 → Bool, bernoulli p y = 1 := bern_total p
        calc ∑ y, ∑ x, condition (bernoulli p) Ω' x * bernoulli p y
            = ∑ y, (∑ x, condition (bernoulli p) Ω' x) * bernoulli p y := by
              apply Finset.sum_congr rfl; intro y _
              rw [Finset.sum_mul]
          _ = ∑ y, bernoulli p y := by rw [h1]; simp
          _ = 1 := h2
    · intro x
      simp only []
      rw [← Finset.mul_sum, bern_total p, mul_one]
    · intro y
      simp only []
      rw [← Finset.sum_mul, cond_total hp hp1 hne, one_mul]
    · intro x y _
      intro i _
      exact i.elim0
  | succ k ih =>
    set ΩF : Set (Fin k → Bool) := {u | Fin.snoc u false ∈ Ω'} with hΩFdef
    set ΩT : Set (Fin k → Bool) := {u | Fin.snoc u true ∈ Ω'} with hΩTdef
    obtain ⟨hdownF, hdownT⟩ := downward_snoc hdown
    have hzeroΩ : (fun _ => false) ∈ Ω' := by
      obtain ⟨w, hw⟩ := hne
      apply hdown (x := fun _ => false) (y := w) _ hw
      intro i hi
      simp at hi
    have hsnoc0F : Fin.snoc (fun _ : Fin k => false) false = (fun _ => false) := by
      funext i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl <;> simp [Fin.snoc_castSucc, Fin.snoc_last]
    have hFne : ΩF.Nonempty :=
      ⟨fun _ => false, by show Fin.snoc (fun _ : Fin k => false) false ∈ Ω'; rw [hsnoc0F]; exact hzeroΩ⟩
    obtain ⟨πF, hπF1, hπF2, hπF3, hπF4⟩ := ih ΩF hFne hdownF
    set EF : ℝ := eventProb (bernoulli p) ΩF with hEFdef
    set Z : ℝ := eventProb (bernoulli p) Ω' with hZdef
    have hFpos : 0 < EF := eventProb_pos_of_nonempty hp hp1 hFne
    have hZpos : 0 < Z := eventProb_pos_of_nonempty hp hp1 hne
    have hZsplit : Z = EF * (1 - p) + eventProb (bernoulli p) ΩT * p := eventProb_snoc p Ω'
    by_cases hTne : ΩT.Nonempty
    · obtain ⟨πT, hπT1, hπT2, hπT3, hπT4⟩ := ih ΩT hTne hdownT
      set ET : ℝ := eventProb (bernoulli p) ΩT with hETdef
      have hETpos : 0 < ET := eventProb_pos_of_nonempty hp hp1 hTne
      have hZne : Z ≠ 0 := ne_of_gt hZpos
      have hsub : ΩT ⊆ ΩF := by
        intro u hu
        have huT : Fin.snoc u true ∈ Ω' := hu
        have hle : BitsLE (Fin.snoc u false) (Fin.snoc u true) := bitsLE_snoc_of (fun i hi => hi) (by simp)
        exact hdown hle huT
      have hETleEF : ET ≤ EF := by
        rw [hETdef, hEFdef]
        exact eventProb_mono _ (fun y => bern_nonneg hp hp1 y) hsub
      -- Blocks (a=x_last, b=y_last):
      --  FF: aF * πF  with aF = (1-p) - γF?  We use four blocks:
      --  FF: cFF * πF, FT: cFT * πF, TF: cTF * πT, TT: cTT * πT -- TF impossible (BitsLE last)
      -- Instead use three blocks FF, FT (πF) and TT (πT) with coefficients
      --  cFF + cFT = tF := EF*(1-p)/Z   (row F)
      --  cTT = tT := ET*p/Z              (row T)
      --  cFF = 1-p                       (col F: cFF * bern(init) = bern(y) for y_last=F)
      --  cFT + cTT = p                   (col T: (cFT)*bern + cTT*bern = p*bern)
      -- Consistency: cFF = 1-p ≤ tF  iff  Z ≤ EF.  This holds? Z = EF(1-p)+ETp ≤ EF(1-p)+EFp = EF ✓ (ET≤EF).
      -- And cFT = tF-(1-p) ≥ 0, and cFT + cTT = tF+s-(1-p) = 1-(1-p) = p ✓.
      set tF : ℝ := EF * (1 - p) / Z with htFdef
      set tT : ℝ := ET * p / Z with htTdef
      set cFF : ℝ := 1 - p with hcFFdef
      set cFT : ℝ := tF - (1 - p) with hcFTdef
      have hZsplit' : Z = EF * (1 - p) + ET * p := by rw [hcFFdef] at hZsplit; exact hZsplit
      have htFT : tF + tT = 1 := by
        rw [htFdef, htTdef, ← add_div, ← hZsplit']
        field_simp
      have hcFT_nn : 0 ≤ cFT := by
        rw [hcFTdef, htFdef]
        have hZleEF : Z ≤ EF := by
          rw [hZsplit']
          have h1 : ET * p ≤ EF * p := mul_le_mul_of_nonneg_right hETleEF hp.le
          have h2 : EF * (1 - p) + EF * p = EF := by ring
          linarith
        have h2 : (1 - p) ≤ EF * (1 - p) / Z := by
          rw [le_div_iff₀ hZpos]
          have h3 : (1 - p) * Z ≤ (1 - p) * EF := by
            apply mul_le_mul_of_nonneg_left hZleEF (by linarith)
          linarith [h3]
        linarith [h2]
      have hcFT_val : cFT + tT = p := by
        rw [hcFTdef]; linarith [htFT]
      have htF_nn : 0 ≤ tF := div_nonneg (mul_nonneg hFpos.le (by linarith)) hZpos.le
      have htT_nn : 0 ≤ tT := div_nonneg (mul_nonneg hETpos.le hp.le) hZpos.le
      have hcFF_nn : 0 ≤ cFF := by rw [hcFFdef]; linarith
      refine ⟨fun z =>
        cFF * πF (Fin.init z.1, Fin.init z.2)
          * (if z.1 (Fin.last k) = false ∧ z.2 (Fin.last k) = false then (1:ℝ) else 0)
        + cFT * πF (Fin.init z.1, Fin.init z.2)
          * (if z.1 (Fin.last k) = false ∧ z.2 (Fin.last k) = true then (1:ℝ) else 0)
        + tT * πT (Fin.init z.1, Fin.init z.2)
          * (if z.1 (Fin.last k) = true ∧ z.2 (Fin.last k) = true then (1:ℝ) else 0)
        , ?_, ?_, ?_, ?_⟩
      · constructor
        · intro ⟨x, y⟩
          apply add_nonneg; apply add_nonneg
          · exact mul_nonneg (mul_nonneg hcFF_nn (hπF1.1 _)) (by split_ifs <;> norm_num)
          · exact mul_nonneg (mul_nonneg hcFT_nn (hπF1.1 _)) (by split_ifs <;> norm_num)
          · exact mul_nonneg (mul_nonneg htT_nn (hπT1.1 _)) (by split_ifs <;> norm_num)
        · rw [sum_pair_snoc]
          simp only [Fin.init_snoc, Fin.snoc_last]
          have hG : ∀ (πk : ((Fin k → Bool) × (Fin k → Bool)) → ℝ) (Ωk : Set (Fin k → Bool))
              (hkne : Ωk.Nonempty) (c : ℝ) (a b : Bool) (ρ : (Fin k → Bool) → ℝ)
              (hρ : ∀ x, ∑ y, πk (x, y) = ρ x) (hρ1 : ∑ x, ρ x = 1),
              (∑ u, ∑ v, ∑ aa, ∑ bb, c * πk (u, v) * (if aa = a ∧ bb = b then (1:ℝ) else 0)) = c := by
            intro πk Ωk hkne c a b ρ hρ hρ1
            have e1 : ∀ u v : Fin k → Bool,
                (∑ aa, ∑ bb, c * πk (u, v) * (if aa = a ∧ bb = b then (1:ℝ) else 0)) = c * πk (u, v) := by
              intro u v
              rw [Fintype.sum_bool, Fintype.sum_bool]
              cases a <;> cases b <;> simp
            rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => e1 u v))]
            calc ∑ u, ∑ v, c * πk (u, v) = ∑ u, c * (∑ v, πk (u, v)) := by
                    apply Finset.sum_congr rfl; intro u _; rw [Finset.mul_sum]
              _ = ∑ u, c * ρ u := by apply Finset.sum_congr rfl; intro u _; rw [hρ u]
              _ = c * (∑ u, ρ u) := by rw [Finset.mul_sum]
              _ = c := by rw [hρ1, mul_one]
          have hGF := hG πF ΩF hFne cFF false false _ hπF2 (cond_total hp hp1 hFne)
          have hGFT := hG πF ΩF hFne cFT false true _ hπF2 (cond_total hp hp1 hFne)
          have hGT := hG πT ΩT hTne tT true true _ hπT2 (cond_total hp hp1 hTne)
          have hsplit : (∑ u, ∑ v, ∑ a, ∑ b,
              (cFF * πF (u, v) * (if a = false ∧ b = false then (1:ℝ) else 0)
              + cFT * πF (u, v) * (if a = false ∧ b = true then (1:ℝ) else 0)
              + tT * πT (u, v) * (if a = true ∧ b = true then (1:ℝ) else 0)))
              = (∑ u, ∑ v, ∑ a, ∑ b, cFF * πF (u, v) * (if a = false ∧ b = false then (1:ℝ) else 0))
                + (∑ u, ∑ v, ∑ a, ∑ b, cFT * πF (u, v) * (if a = false ∧ b = true then (1:ℝ) else 0))
                + (∑ u, ∑ v, ∑ a, ∑ b, tT * πT (u, v) * (if a = true ∧ b = true then (1:ℝ) else 0)) := by
            simp_rw [Finset.sum_add_distrib]
          rw [hsplit, hGF, hGFT, hGT]
          have : cFF + cFT + tT = 1 := by rw [hcFFdef, hcFTdef]; linarith [htFT]
          linarith [this]
      · -- row marginal
        intro x
        have hsum : (∑ y : Fin (k+1) → Bool, (cFF * πF (Fin.init x, Fin.init y)
              * (if x (Fin.last k) = false ∧ y (Fin.last k) = false then (1:ℝ) else 0)
              + cFT * πF (Fin.init x, Fin.init y)
              * (if x (Fin.last k) = false ∧ y (Fin.last k) = true then (1:ℝ) else 0)
              + tT * πT (Fin.init x, Fin.init y)
              * (if x (Fin.last k) = true ∧ y (Fin.last k) = true then (1:ℝ) else 0) : ℝ))
            = (∑ y : Fin (k+1) → Bool, cFF * πF (Fin.init x, Fin.init y)
              * (if x (Fin.last k) = false ∧ y (Fin.last k) = false then (1:ℝ) else 0))
              + (∑ y : Fin (k+1) → Bool, cFT * πF (Fin.init x, Fin.init y)
              * (if x (Fin.last k) = false ∧ y (Fin.last k) = true then (1:ℝ) else 0))
              + (∑ y : Fin (k+1) → Bool, tT * πT (Fin.init x, Fin.init y)
              * (if x (Fin.last k) = true ∧ y (Fin.last k) = true then (1:ℝ) else 0)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        rw [hsum]
        have e1 := ext_row_of πF cFF false false x
        have e2 := ext_row_of πF cFT false true x
        have e3 := ext_row_of πT tT true true x
        rw [hπF2 (Fin.init x)] at e1 e2
        rw [hπT2 (Fin.init x)] at e3
        rw [e1, e2, e3]
        by_cases hxF : x (Fin.last k) = false
        · have hxT : ¬ x (Fin.last k) = true := by rw [hxF]; simp
          rw [if_pos hxF, if_pos hxF, if_neg hxT]
          rw [condAF_eq p hxF]
          by_cases hmem : Fin.init x ∈ ΩF
          · rw [if_pos hmem, cond_mem _ hmem]
            have hEFne : EF ≠ 0 := ne_of_gt hFpos
            have hcoeff : cFF + cFT = tF := by rw [hcFFdef, hcFTdef]; ring
            rw [← add_mul, hcoeff, htFdef]
            have hZne2 : Z ≠ 0 := ne_of_gt hZpos
            have hEF' : eventProb (bernoulli p) ΩF ≠ 0 := by rw [← hEFdef]; exact hEFne
            have hZ' : eventProb (bernoulli p) Ω' ≠ 0 := by rw [← hZdef]; exact hZne2
            field_simp
            ring
          · rw [if_neg hmem, cond_not_mem _ hmem]
            simp
        · have hxT : x (Fin.last k) = true := by
            cases h : x (Fin.last k) with
            | true => rfl
            | false => exact absurd h hxF
          rw [if_neg hxF, if_neg hxF, if_pos hxT]
          rw [condAT_eq p hxT]
          by_cases hmem : Fin.init x ∈ ΩT
          · rw [if_pos hmem, cond_mem _ hmem, htTdef]
            have hETne : ET ≠ 0 := ne_of_gt hETpos
            have hZne2 : Z ≠ 0 := ne_of_gt hZpos
            rw [← hETdef, ← hZdef]
            field_simp
            ring
          · rw [if_neg hmem, cond_not_mem _ hmem]
            simp
      · -- column marginal
        intro y
        have hsum : (∑ x : Fin (k+1) → Bool, (cFF * πF (Fin.init x, Fin.init y)
              * (if x (Fin.last k) = false ∧ y (Fin.last k) = false then (1:ℝ) else 0)
              + cFT * πF (Fin.init x, Fin.init y)
              * (if x (Fin.last k) = false ∧ y (Fin.last k) = true then (1:ℝ) else 0)
              + tT * πT (Fin.init x, Fin.init y)
              * (if x (Fin.last k) = true ∧ y (Fin.last k) = true then (1:ℝ) else 0) : ℝ))
            = (∑ x : Fin (k+1) → Bool, cFF * πF (Fin.init x, Fin.init y)
              * (if x (Fin.last k) = false ∧ y (Fin.last k) = false then (1:ℝ) else 0))
              + (∑ x : Fin (k+1) → Bool, cFT * πF (Fin.init x, Fin.init y)
              * (if x (Fin.last k) = false ∧ y (Fin.last k) = true then (1:ℝ) else 0))
              + (∑ x : Fin (k+1) → Bool, tT * πT (Fin.init x, Fin.init y)
              * (if x (Fin.last k) = true ∧ y (Fin.last k) = true then (1:ℝ) else 0)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        rw [hsum]
        have e1 := ext_col_of πF cFF false false y
        have e2 := ext_col_of πF cFT false true y
        have e3 := ext_col_of πT tT true true y
        rw [hπF3 (Fin.init y)] at e1 e2
        rw [hπT3 (Fin.init y)] at e3
        rw [e1, e2, e3]
        by_cases hyF : y (Fin.last k) = false
        · have hyT : ¬ y (Fin.last k) = true := by rw [hyF]; simp
          rw [if_pos hyF, if_neg hyT, if_neg hyT, bernAF p hyF, hcFFdef]
          ring
        · have hyT : y (Fin.last k) = true := by
            cases h : y (Fin.last k) with
            | true => rfl
            | false => exact absurd h hyF
          rw [if_neg hyF, if_pos hyT, if_pos hyT, bernAT p hyT]
          have : cFT + tT = p := hcFT_val
          -- goal: 0 + cFT*bern + tT*bern = bern * p
          have hbern : bernoulli p (Fin.init y) * p = bernoulli p (Fin.init y) * (cFT + tT) := by rw [hcFT_val]
          rw [hbern]
          ring
      · -- BitsLE from positivity
        intro x y hpos0
        have hpos : 0 < (cFF * πF (Fin.init x, Fin.init y)
            * (if x (Fin.last k) = false ∧ y (Fin.last k) = false then (1:ℝ) else 0)
          + cFT * πF (Fin.init x, Fin.init y)
            * (if x (Fin.last k) = false ∧ y (Fin.last k) = true then (1:ℝ) else 0)
          + tT * πT (Fin.init x, Fin.init y)
            * (if x (Fin.last k) = true ∧ y (Fin.last k) = true then (1:ℝ) else 0) : ℝ) := hpos0
        have hnn1 : 0 ≤ cFF * πF (Fin.init x, Fin.init y)
            * (if x (Fin.last k) = false ∧ y (Fin.last k) = false then (1:ℝ) else 0) := mul_nonneg (mul_nonneg hcFF_nn (hπF1.1 _)) (by split_ifs <;> norm_num)
        have hnn2 : 0 ≤ cFT * πF (Fin.init x, Fin.init y)
            * (if x (Fin.last k) = false ∧ y (Fin.last k) = true then (1:ℝ) else 0) := mul_nonneg (mul_nonneg hcFT_nn (hπF1.1 _)) (by split_ifs <;> norm_num)
        have hnn3 : 0 ≤ tT * πT (Fin.init x, Fin.init y)
            * (if x (Fin.last k) = true ∧ y (Fin.last k) = true then (1:ℝ) else 0) := mul_nonneg (mul_nonneg htT_nn (hπT1.1 _)) (by split_ifs <;> norm_num)
        -- determine which block is positive
        have hblock : (x (Fin.last k) = false ∧ y (Fin.last k) = false)
            ∨ (x (Fin.last k) = false ∧ y (Fin.last k) = true)
            ∨ (x (Fin.last k) = true ∧ y (Fin.last k) = true) := by
          by_contra hbad
          simp only [not_or] at hbad
          obtain ⟨h1, h2, h3⟩ := hbad
          rw [if_neg h1, if_neg h2, if_neg h3] at hpos
          simp at hpos
        intro i hi
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · have hi' : Fin.init x j = true := hi
          -- init BitsLE from the positive block
          have hinit : BitsLE (Fin.init x) (Fin.init y) := by
            rcases hblock with hFF | hFT | hTT
            · have hn2 : ¬ (x (Fin.last k) = false ∧ y (Fin.last k) = true) := by rw [hFF.2]; simp
              have hn3 : ¬ (x (Fin.last k) = true ∧ y (Fin.last k) = true) := by rw [hFF.1]; simp
              rw [if_pos hFF, if_neg hn2, if_neg hn3] at hpos
              simp only [mul_one, mul_zero, add_zero] at hpos
              by_cases hπ0 : πF (Fin.init x, Fin.init y) = 0
              · rw [hπ0] at hpos; simp at hpos
              · exact hπF4 _ _ (lt_of_le_of_ne (hπF1.1 _) (Ne.symm hπ0))
            · have hn1 : ¬ (x (Fin.last k) = false ∧ y (Fin.last k) = false) := by rw [hFT.2]; simp
              have hn3 : ¬ (x (Fin.last k) = true ∧ y (Fin.last k) = true) := by rw [hFT.1]; simp
              rw [if_neg hn1, if_pos hFT, if_neg hn3] at hpos
              simp only [mul_one, mul_zero, add_zero, zero_add] at hpos
              by_cases hπ0 : πF (Fin.init x, Fin.init y) = 0
              · rw [hπ0] at hpos; simp at hpos
              · exact hπF4 _ _ (lt_of_le_of_ne (hπF1.1 _) (Ne.symm hπ0))
            · have hn1 : ¬ (x (Fin.last k) = false ∧ y (Fin.last k) = false) := by rw [hTT.1]; simp
              have hn2 : ¬ (x (Fin.last k) = false ∧ y (Fin.last k) = true) := by rw [hTT.1]; simp
              rw [if_neg hn1, if_neg hn2, if_pos hTT] at hpos
              simp only [mul_one, mul_zero, add_zero] at hpos
              by_cases hπ0 : πT (Fin.init x, Fin.init y) = 0
              · rw [hπ0] at hpos; simp at hpos
              · exact hπT4 _ _ (lt_of_le_of_ne (hπT1.1 _) (Ne.symm hπ0))
          have := hinit j hi'
          simpa [Fin.init] using this
        · rcases hblock with hFF | hFT | hTT
          · rw [hFF.1] at hi; simp at hi
          · rw [hFT.2]
          · rw [hTT.2]
    · -- ΩT empty: FF piece (1-p)*πF plus FT piece p*πF
      refine ⟨fun z =>
        (1 - p) * πF (Fin.init z.1, Fin.init z.2)
          * (if z.1 (Fin.last k) = false ∧ z.2 (Fin.last k) = false then (1:ℝ) else 0)
        + p * πF (Fin.init z.1, Fin.init z.2)
          * (if z.1 (Fin.last k) = false ∧ z.2 (Fin.last k) = true then (1:ℝ) else 0)
        , ?_, ?_, ?_, ?_⟩
      · constructor
        · intro ⟨x, y⟩
          apply add_nonneg
          · exact mul_nonneg (mul_nonneg (by linarith) (hπF1.1 _)) (by split_ifs <;> norm_num)
          · exact mul_nonneg (mul_nonneg hp.le (hπF1.1 _)) (by split_ifs <;> norm_num)
        · rw [sum_pair_snoc]
          simp only [Fin.init_snoc, Fin.snoc_last]
          have hG : ∀ (c : ℝ) (a b : Bool),
              (∑ u, ∑ v, ∑ aa, ∑ bb, c * πF (u, v) * (if aa = a ∧ bb = b then (1:ℝ) else 0)) = c := by
            intro c a b
            have e1 : ∀ u v : Fin k → Bool,
                (∑ aa, ∑ bb, c * πF (u, v) * (if aa = a ∧ bb = b then (1:ℝ) else 0)) = c * πF (u, v) := by
              intro u v
              rw [Fintype.sum_bool, Fintype.sum_bool]
              cases a <;> cases b <;> simp
            rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => e1 u v))]
            calc ∑ u, ∑ v, c * πF (u, v) = ∑ u, c * (∑ v, πF (u, v)) := by
                    apply Finset.sum_congr rfl; intro u _; rw [Finset.mul_sum]
              _ = ∑ u, c * condition (bernoulli p) ΩF u := by
                    apply Finset.sum_congr rfl; intro u _; rw [hπF2 u]
              _ = c * (∑ u, condition (bernoulli p) ΩF u) := by rw [Finset.mul_sum]
              _ = c := by rw [cond_total hp hp1 hFne, mul_one]
          have hsplit : (∑ u, ∑ v, ∑ a, ∑ b,
              ((1 - p) * πF (u, v) * (if a = false ∧ b = false then (1:ℝ) else 0)
              + p * πF (u, v) * (if a = false ∧ b = true then (1:ℝ) else 0)))
              = (∑ u, ∑ v, ∑ a, ∑ b, (1 - p) * πF (u, v) * (if a = false ∧ b = false then (1:ℝ) else 0))
                + (∑ u, ∑ v, ∑ a, ∑ b, p * πF (u, v) * (if a = false ∧ b = true then (1:ℝ) else 0)) := by
            simp_rw [Finset.sum_add_distrib]
          rw [hsplit, hG (1 - p) false false, hG p false true]
          ring
      · intro x
        have hsum : (∑ y : Fin (k+1) → Bool, ((1 - p) * πF (Fin.init x, Fin.init y)
              * (if x (Fin.last k) = false ∧ y (Fin.last k) = false then (1:ℝ) else 0)
              + p * πF (Fin.init x, Fin.init y)
              * (if x (Fin.last k) = false ∧ y (Fin.last k) = true then (1:ℝ) else 0) : ℝ))
            = (∑ y : Fin (k+1) → Bool, (1 - p) * πF (Fin.init x, Fin.init y)
              * (if x (Fin.last k) = false ∧ y (Fin.last k) = false then (1:ℝ) else 0))
              + (∑ y : Fin (k+1) → Bool, p * πF (Fin.init x, Fin.init y)
              * (if x (Fin.last k) = false ∧ y (Fin.last k) = true then (1:ℝ) else 0)) := by rw [Finset.sum_add_distrib]
        rw [hsum]
        have e1 := ext_row_of πF (1 - p) false false x
        have e2 := ext_row_of πF p false true x
        rw [hπF2 (Fin.init x)] at e1 e2
        rw [e1, e2]
        by_cases hxF : x (Fin.last k) = false
        · rw [if_pos hxF, if_pos hxF, condAF_eq p hxF]
          by_cases hmem : Fin.init x ∈ ΩF
          · rw [if_pos hmem, cond_mem _ hmem]
            have hEFne : EF ≠ 0 := ne_of_gt hFpos
            have hEF' : eventProb (bernoulli p) ΩF ≠ 0 := by rw [← hEFdef]; exact hEFne
            have hZ' : eventProb (bernoulli p) Ω' ≠ 0 := ne_of_gt hZpos
            have hET0 : eventProb (bernoulli p) ΩT = 0 := by
              unfold eventProb
              apply Finset.sum_eq_zero
              intro u _
              rw [if_neg]
              intro hu
              exact hTne ⟨u, hu⟩
            have hh : eventProb (bernoulli p) Ω' = EF * (1 - p) := by
              have h1 : Z = EF * (1 - p) := by
                have h2 := hZsplit
                rw [hET0] at h2
                simp only [zero_mul, add_zero] at h2
                exact h2
              rw [← hZdef]
              exact h1
            rw [hh, hEFdef]
            have h1p : (1:ℝ) - p ≠ 0 := by linarith
            field_simp
            ring
          · rw [if_neg hmem, cond_not_mem _ hmem]
            simp
        · have hxT : x (Fin.last k) = true := by
            cases h : x (Fin.last k) with
            | true => rfl
            | false => exact absurd h hxF
          rw [if_neg hxF, if_neg hxF, condAT_eq p hxT]
          have hnomem : Fin.init x ∉ ΩT := fun h => hTne ⟨Fin.init x, h⟩
          rw [if_neg hnomem]
          simp
      · intro y
        have hsum : (∑ x : Fin (k+1) → Bool, ((1 - p) * πF (Fin.init x, Fin.init y)
              * (if x (Fin.last k) = false ∧ y (Fin.last k) = false then (1:ℝ) else 0)
              + p * πF (Fin.init x, Fin.init y)
              * (if x (Fin.last k) = false ∧ y (Fin.last k) = true then (1:ℝ) else 0) : ℝ))
            = (∑ x : Fin (k+1) → Bool, (1 - p) * πF (Fin.init x, Fin.init y)
              * (if x (Fin.last k) = false ∧ y (Fin.last k) = false then (1:ℝ) else 0))
              + (∑ x : Fin (k+1) → Bool, p * πF (Fin.init x, Fin.init y)
              * (if x (Fin.last k) = false ∧ y (Fin.last k) = true then (1:ℝ) else 0)) := by rw [Finset.sum_add_distrib]
        rw [hsum]
        have e1 := ext_col_of πF (1 - p) false false y
        have e2 := ext_col_of πF p false true y
        rw [hπF3 (Fin.init y)] at e1 e2
        rw [e1, e2]
        by_cases hyF : y (Fin.last k) = false
        · have hyT : ¬ y (Fin.last k) = true := by rw [hyF]; simp
          rw [if_pos hyF, if_neg hyT, bernAF p hyF]
          ring
        · have hyT : y (Fin.last k) = true := by
            cases h : y (Fin.last k) with
            | true => rfl
            | false => exact absurd h hyF
          rw [if_neg hyF, if_pos hyT, bernAT p hyT]
          ring
      · intro x y hpos0
        have hpos : 0 < (1 - p) * πF (Fin.init x, Fin.init y)
            * (if x (Fin.last k) = false ∧ y (Fin.last k) = false then (1:ℝ) else 0)
          + p * πF (Fin.init x, Fin.init y)
            * (if x (Fin.last k) = false ∧ y (Fin.last k) = true then (1:ℝ) else 0) := hpos0
        have hnn1 : 0 ≤ (1 - p) * πF (Fin.init x, Fin.init y)
            * (if x (Fin.last k) = false ∧ y (Fin.last k) = false then (1:ℝ) else 0) := mul_nonneg (mul_nonneg (by linarith) (hπF1.1 _)) (by split_ifs <;> norm_num)
        have hnn2 : 0 ≤ p * πF (Fin.init x, Fin.init y)
            * (if x (Fin.last k) = false ∧ y (Fin.last k) = true then (1:ℝ) else 0) := mul_nonneg (mul_nonneg hp.le (hπF1.1 _)) (by split_ifs <;> norm_num)
        have hblock : (x (Fin.last k) = false ∧ y (Fin.last k) = false)
            ∨ (x (Fin.last k) = false ∧ y (Fin.last k) = true) := by
          by_contra hbad
          simp only [not_or] at hbad
          obtain ⟨h1, h2⟩ := hbad
          rw [if_neg h1, if_neg h2] at hpos
          simp at hpos
        intro i hi
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · have hi' : Fin.init x j = true := hi
          have hinit : BitsLE (Fin.init x) (Fin.init y) := by
            rcases hblock with hFF | hFT
            · have hn2 : ¬ (x (Fin.last k) = false ∧ y (Fin.last k) = true) := by rw [hFF.2]; simp
              rw [if_pos hFF, if_neg hn2] at hpos
              simp only [mul_one, mul_zero, add_zero] at hpos
              by_cases hπ0 : πF (Fin.init x, Fin.init y) = 0
              · rw [hπ0] at hpos; simp at hpos
              · exact hπF4 _ _ (lt_of_le_of_ne (hπF1.1 _) (Ne.symm hπ0))
            · have hn1 : ¬ (x (Fin.last k) = false ∧ y (Fin.last k) = false) := by rw [hFT.2]; simp
              rw [if_neg hn1, if_pos hFT] at hpos
              simp only [mul_one, mul_zero, add_zero, zero_add] at hpos
              by_cases hπ0 : πF (Fin.init x, Fin.init y) = 0
              · rw [hπ0] at hpos; simp at hpos
              · exact hπF4 _ _ (lt_of_le_of_ne (hπF1.1 _) (Ne.symm hπ0))
          have := hinit j hi'
          simpa [Fin.init] using this
        · rcases hblock with hFF | hFT
          · rw [hFF.1] at hi; simp at hi
          · rw [hFT.2]

theorem coupling_statement {n : ℕ} (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (Ω : Set (Fin n → Bool)) (hne : Ω.Nonempty) (hdown : DownwardClosed Ω) :
    ∃ π : ((Fin n → Bool) × (Fin n → Bool)) → ℝ,
      IsProbability π ∧
      (∀ x, ∑ y, π (x, y) = condition (bernoulli p) Ω x) ∧
      (∀ y, ∑ x, π (x, y) = bernoulli p y) ∧
      (∀ x y, 0 < π (x, y) → BitsLE x y) ∧
      (∀ A : Set (Fin n → Bool), Increasing A →
        eventProb (condition (bernoulli p) Ω) A ≤ eventProb (bernoulli p) A) := by
  obtain ⟨π, h1, h2, h3, h4⟩ := coupling_main_aux p hp hp1 Ω hne hdown
  exact ⟨π, h1, h2, h3, h4, eventProb_le_of_coupling p hp hp1 Ω hne π h1 h2 h3 h4⟩

theorem induction_step_coupling {k : ℕ} (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (Ω : Set (Fin (k+1) → Bool)) (hne : Ω.Nonempty) (hdown : DownwardClosed Ω)
    (ih : ∀ (Ω' : Set (Fin k → Bool)), Ω'.Nonempty → DownwardClosed Ω' →
      ∃ π : ((Fin k → Bool) × (Fin k → Bool)) → ℝ,
        IsProbability π ∧
        (∀ x, ∑ y, π (x, y) = condition (bernoulli p) Ω' x) ∧
        (∀ y, ∑ x, π (x, y) = bernoulli p y) ∧
        (∀ x y, 0 < π (x, y) → BitsLE x y)) :
    ∃ π : ((Fin (k+1) → Bool) × (Fin (k+1) → Bool)) → ℝ,
      IsProbability π ∧
      (∀ x, ∑ y, π (x, y) = condition (bernoulli p) Ω x) ∧
      (∀ y, ∑ x, π (x, y) = bernoulli p y) ∧
      (∀ x y, 0 < π (x, y) → BitsLE x y) ∧
      (∀ A : Set (Fin (k+1) → Bool), Increasing A →
        eventProb (condition (bernoulli p) Ω) A ≤ eventProb (bernoulli p) A) := by
  obtain ⟨π, h1, h2, h3, h4⟩ := coupling_main_aux p hp hp1 Ω hne hdown
  exact ⟨π, h1, h2, h3, h4, eventProb_le_of_coupling p hp hp1 Ω hne π h1 h2 h3 h4⟩


end QuantumTriangleFinding.Search

open scoped BigOperators

theorem solution {I : Type} [Fintype I] (p : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (Ω : Set (I → Bool))
    (hne : Ω.Nonempty) (hdown : QuantumTriangleFinding.Search.DownwardClosed Ω) :
    ∃ π : ((I → Bool) × (I → Bool)) → ℝ,
      QuantumTriangleFinding.Search.IsProbability π ∧
      (∀ x, ∑ y, π (x, y) = QuantumTriangleFinding.Search.condition (QuantumTriangleFinding.Search.bernoulli p) Ω x) ∧
      (∀ y, ∑ x, π (x, y) = QuantumTriangleFinding.Search.bernoulli p y) ∧
      (∀ x y, 0 < π (x, y) → QuantumTriangleFinding.Search.BitsLE x y) ∧
      (∀ A : Set (I → Bool), QuantumTriangleFinding.Search.Increasing A →
        QuantumTriangleFinding.Search.eventProb (QuantumTriangleFinding.Search.condition (QuantumTriangleFinding.Search.bernoulli p) Ω) A ≤ QuantumTriangleFinding.Search.eventProb (QuantumTriangleFinding.Search.bernoulli p) A) := by
  classical
  haveI : DecidableEq I := Classical.decEq I
  set e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I with he
  set n := Fintype.card I with hn
  set E : (I → Bool) ≃ (Fin n → Bool) :=
    Equiv.piCongrLeft' (fun _ => Bool) e with hEdef
  have hEapply : ∀ (w : I → Bool) (j : Fin n), E w j = w (e.symm j) := fun w j => rfl
  have hbernE : ∀ w : I → Bool,
      QuantumTriangleFinding.Search.bernoulli p (E w) = QuantumTriangleFinding.Search.bernoulli p w := by
    intro w
    unfold QuantumTriangleFinding.Search.bernoulli
    have h := Fintype.prod_equiv e (fun i => if w i then p else 1 - p)
      (fun j => if E w j then p else 1 - p) (fun i => by simp [hEapply])
    exact h.symm
  have hBitsE : ∀ {x y : I → Bool},
      QuantumTriangleFinding.Search.BitsLE (E x) (E y) → QuantumTriangleFinding.Search.BitsLE x y := by
    intro x y h i hi
    have := h (e i) (by rw [hEapply]; simpa using hi)
    rw [hEapply] at this
    simpa using this
  have hBitsEsymm : ∀ {a b : Fin n → Bool},
      QuantumTriangleFinding.Search.BitsLE a b →
      QuantumTriangleFinding.Search.BitsLE (E.symm a) (E.symm b) := by
    intro a b h i hi
    have hsymm : ∀ (v : Fin n → Bool) (k : I), (E.symm v) k = v (e k) := by
      intro v k
      have hh := congrFun (Equiv.apply_symm_apply E v) (e k)
      rw [hEapply] at hh
      simpa using hh
    have h2 : (E.symm a) i = a (e i) := hsymm a i
    have h3 : (E.symm b) i = b (e i) := hsymm b i
    rw [h3]
    exact h (e i) (by rwa [h2] at hi)
  set Ω' : Set (Fin n → Bool) := E '' Ω with hΩ'
  have hdown' : QuantumTriangleFinding.Search.DownwardClosed Ω' := by
    intro a b hab hb
    obtain ⟨y, hy, rfl⟩ := hb
    refine ⟨E.symm a, ?_, by simp⟩
    apply hdown _ hy
    exact hBitsE (by simpa using hab)
  have hne' : Ω'.Nonempty := by
    obtain ⟨w, hw⟩ := hne
    exact ⟨E w, ⟨w, hw, rfl⟩⟩
  obtain ⟨π', hπ'1, hπ'2, hπ'3, hπ'4, hπ'5⟩ :=
    QuantumTriangleFinding.Search.coupling_statement p hp hp1 Ω' hne' hdown'
  set π : ((I → Bool) × (I → Bool)) → ℝ := fun z => π' (E z.1, E z.2) with hπ
  have hevEq : QuantumTriangleFinding.Search.eventProb (QuantumTriangleFinding.Search.bernoulli p) Ω'
      = QuantumTriangleFinding.Search.eventProb (QuantumTriangleFinding.Search.bernoulli p) Ω := by
    unfold QuantumTriangleFinding.Search.eventProb
    rw [← E.sum_comp (fun v => if v ∈ Ω' then QuantumTriangleFinding.Search.bernoulli p v else 0)]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : w ∈ Ω
    · rw [if_pos hw, if_pos (show E w ∈ Ω' from ⟨w, hw, rfl⟩), hbernE w]
    · have hnot : E w ∉ Ω' := by
        rintro ⟨u, hu, hTu⟩
        apply hw
        have : u = w := E.injective hTu
        rwa [this] at hu
      rw [if_neg hw, if_neg hnot]
  have hcondE : ∀ x, QuantumTriangleFinding.Search.condition (QuantumTriangleFinding.Search.bernoulli p) Ω x
      = QuantumTriangleFinding.Search.condition (QuantumTriangleFinding.Search.bernoulli p) Ω' (E x) := by
    intro x
    unfold QuantumTriangleFinding.Search.condition
    by_cases hx : x ∈ Ω
    · rw [if_pos hx, if_pos (show E x ∈ Ω' from ⟨x, hx, rfl⟩), hbernE x, hevEq]
    · have hnot : E x ∉ Ω' := by
        rintro ⟨u, hu, hTu⟩
        apply hx
        have : u = x := E.injective hTu
        rwa [this] at hu
      rw [if_neg hx, if_neg hnot]
  refine ⟨π, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hnn, htot⟩ := hπ'1
    refine ⟨fun z => hnn (E z.1, E z.2), ?_⟩
    have hsum : (∑ v, π v) = ∑ z, π' z := by
      rw [Fintype.sum_equiv (Equiv.prodCongr E E)]
      intro z
      rfl
    exact hsum.trans htot
  · intro x
    have h1 : (∑ y, π (x, y)) = ∑ v, π' (E x, v) := by
      rw [← E.sum_comp (fun v => π' (E x, v))]
    rw [h1, hπ'2 (E x), ← hcondE x]
  · intro y
    have h1 : (∑ x, π (x, y)) = ∑ u, π' (u, E y) := by
      rw [← E.sum_comp (fun u => π' (u, E y))]
    rw [h1, hπ'3 (E y), hbernE y]
  · intro x y hpos i hi
    have hb := hπ'4 (E x) (E y) hpos (e i) (by rw [hEapply]; simpa using hi)
    rw [hEapply] at hb
    simpa using hb
  · intro A hA
    set A' : Set (Fin n → Bool) := E '' A with hA'
    have hA'Inc : QuantumTriangleFinding.Search.Increasing A' := by
      intro a b hab ha
      obtain ⟨x, hx, rfl⟩ := ha
      refine ⟨E.symm b, ?_, by simp⟩
      have hab' : QuantumTriangleFinding.Search.BitsLE x (E.symm b) := by
        simpa using hBitsEsymm hab
      exact hA hab' hx
    have hle := hπ'5 A' hA'Inc
    have hEvT : ∀ (ρ : (I → Bool) → ℝ) (B : Set (I → Bool)),
        QuantumTriangleFinding.Search.eventProb ρ B
        = QuantumTriangleFinding.Search.eventProb (fun v => ρ (E.symm v)) (E '' B) := by
      intro ρ B
      unfold QuantumTriangleFinding.Search.eventProb
      rw [← E.sum_comp (fun v => if v ∈ E '' B then ρ (E.symm v) else 0)]
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : w ∈ B
      · rw [if_pos hw, if_pos (show E w ∈ E '' B from ⟨w, hw, rfl⟩)]
        simp
      · have hnot : E w ∉ E '' B := by
          rintro ⟨u, hu, hTu⟩
          apply hw
          have : u = w := E.injective hTu
          rwa [this] at hu
        rw [if_neg hw, if_neg hnot]
    have hbernS : ∀ v : Fin n → Bool,
        QuantumTriangleFinding.Search.bernoulli p (E.symm v) = QuantumTriangleFinding.Search.bernoulli p v := by
      intro v
      rw [← hbernE (E.symm v)]
      simp
    have hcondS : ∀ v : Fin n → Bool,
        QuantumTriangleFinding.Search.condition (QuantumTriangleFinding.Search.bernoulli p) Ω (E.symm v)
        = QuantumTriangleFinding.Search.condition (QuantumTriangleFinding.Search.bernoulli p) Ω' v := by
      intro v
      rw [hcondE (E.symm v)]
      simp
    rw [hEvT _ A, hEvT _ A]
    have e1 : QuantumTriangleFinding.Search.eventProb
        (fun v => QuantumTriangleFinding.Search.condition (QuantumTriangleFinding.Search.bernoulli p) Ω (E.symm v)) (E '' A)
        = QuantumTriangleFinding.Search.eventProb
          (QuantumTriangleFinding.Search.condition (QuantumTriangleFinding.Search.bernoulli p) Ω') (E '' A) := by
      unfold QuantumTriangleFinding.Search.eventProb
      apply Finset.sum_congr rfl
      intro v _
      show (if v ∈ E '' A then QuantumTriangleFinding.Search.condition (QuantumTriangleFinding.Search.bernoulli p) Ω (E.symm v) else 0)
        = if v ∈ E '' A then QuantumTriangleFinding.Search.condition (QuantumTriangleFinding.Search.bernoulli p) Ω' v else 0
      rw [hcondS v]
    have e2 : QuantumTriangleFinding.Search.eventProb
        (fun v => QuantumTriangleFinding.Search.bernoulli p (E.symm v)) (E '' A)
        = QuantumTriangleFinding.Search.eventProb (QuantumTriangleFinding.Search.bernoulli p) (E '' A) := by
      unfold QuantumTriangleFinding.Search.eventProb
      apply Finset.sum_congr rfl
      intro v _
      show (if v ∈ E '' A then QuantumTriangleFinding.Search.bernoulli p (E.symm v) else 0)
        = if v ∈ E '' A then QuantumTriangleFinding.Search.bernoulli p v else 0
      rw [hbernS v]
    rw [e1, e2]
    exact hle
