-- Prove2me | solution 1 for AMRangeAvoid.Characterization.Aux.sslb_completeness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:16:03.46351+00:00
-- url     : https://prove2.me/submissions/3647398b-d422-4828-bffa-b4f4036cc4a3

import Definitions.hex_e9.hex_d8.Def_AMRangeAvoid_Characterization_Protocol

namespace AMRangeAvoid.Characterization.Aux.C33

open Finset

def toZ (b : Bool) : ZMod 2 := if b then 1 else 0

theorem toZ_xor (a b : Bool) : toZ (xor a b) = toZ a + toZ b := by
  cases a <;> cases b <;> decide

theorem toZ_and (a b : Bool) : toZ (a && b) = toZ a * toZ b := by
  cases a <;> cases b <;> decide

theorem toZ_inj {a b : Bool} (h : toZ a = toZ b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

def dZ {N : ℕ} (A s : Fin N → Bool) : ZMod 2 := ∑ j, toZ (A j) * toZ (s j)

theorem sum_bool_one (z : ZMod 2) :
    (∑ b : Bool, if z = toZ b then 1 else 0 : ℕ) = 1 := by
  revert z; decide

theorem count_row1 {N : ℕ} (s : Fin N → Bool) :
    (univ.filter (fun y : (Fin N → Bool) × Bool => dZ y.1 s = toZ y.2)).card = 2 ^ N := by
  rw [card_filter, Fintype.sum_prod_type]
  simp only [sum_bool_one, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, smul_eq_mul, mul_one]

def flipAt {N : ℕ} (j0 : Fin N) (A : Fin N → Bool) : Fin N → Bool :=
  fun j => xor (A j) (decide (j = j0))

theorem flipAt_flipAt {N : ℕ} (j0 : Fin N) (A : Fin N → Bool) : flipAt j0 (flipAt j0 A) = A := by
  funext j; simp [flipAt]

theorem dZ_flipAt {N : ℕ} (j0 : Fin N) (A s : Fin N → Bool) :
    dZ (flipAt j0 A) s = dZ A s + toZ (s j0) := by
  unfold dZ flipAt
  simp only [toZ_xor, add_mul, sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single j0]
  · simp [toZ]
  · intro b _ hb; simp [hb, toZ]
  · simp

theorem sum_bool_two (z w : ZMod 2) :
    (∑ b : Bool, if z = toZ b ∧ w = toZ b then 1 else 0 : ℕ) = if z = w then 1 else 0 := by
  revert z w; decide

theorem count_row2 {N : ℕ} (s s' : Fin N → Bool) (h : s ≠ s') :
    2 * (univ.filter (fun y : (Fin N → Bool) × Bool =>
      dZ y.1 s = toZ y.2 ∧ dZ y.1 s' = toZ y.2)).card = 2 ^ N := by
  rw [card_filter, Fintype.sum_prod_type]
  simp only [sum_bool_two]
  rw [← card_filter]
  obtain ⟨j0, hj0⟩ : ∃ j0, s j0 ≠ s' j0 := by
    by_contra hc; push Not at hc; exact h (funext hc)
  have key : ∀ A : Fin N → Bool, (dZ (flipAt j0 A) s = dZ (flipAt j0 A) s') ↔ ¬ (dZ A s = dZ A s') := by
    intro A
    rw [dZ_flipAt, dZ_flipAt]
    have : toZ (s j0) ≠ toZ (s' j0) := fun e => hj0 (toZ_inj e)
    revert this
    generalize dZ A s = a; generalize dZ A s' = b
    generalize toZ (s j0) = c; generalize toZ (s' j0) = e
    revert a b c e; decide
  have hc : (univ.filter (fun A : Fin N → Bool => dZ A s = dZ A s')).card =
      (univ.filter (fun A : Fin N → Bool => ¬ dZ A s = dZ A s')).card := by
    apply Finset.card_bij (fun A _ => flipAt j0 A)
    · intro A hA; simp only [mem_filter, mem_univ, true_and] at hA ⊢
      exact fun e => (key A).1 e hA
    · intro A _ B _ e
      have := congrArg (flipAt j0) e; rwa [flipAt_flipAt, flipAt_flipAt] at this
    · intro B hB
      refine ⟨flipAt j0 B, ?_, flipAt_flipAt _ _⟩
      simp only [mem_filter, mem_univ, true_and] at hB ⊢
      exact (key B).2 hB
  have htot := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin N → Bool))) (fun A => dZ A s = dZ A s')
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at htot
  omega

/-! ### Union bound: covering by shifts -/

theorem covering {R ℓ : ℕ} (G : Finset (Fin R → Bool)) (hG : 2 ^ R ≤ 2 * G.card) (hℓ : R < ℓ) :
    ∃ Δ : Fin ℓ → Fin R → Bool, ∀ ρ : Fin R → Bool, ∃ j, (fun q => xor (ρ q) (Δ j q)) ∈ G := by
  classical
  by_contra hne
  push Not at hne
  set c := (univ.filter (fun δ : Fin R → Bool => δ ∉ G)).card with hc
  have hcG : c + G.card = 2 ^ R := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin R → Bool)))
      (fun δ => δ ∉ G)
    simp only [not_not, Finset.filter_mem_eq_inter, univ_inter, card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin] at this
    omega
  have hbad : ∀ ρ : Fin R → Bool, (univ.filter (fun Δ : Fin ℓ → Fin R → Bool =>
      ∀ j, (fun q => xor (ρ q) (Δ j q)) ∉ G)).card = c ^ ℓ := by
    intro ρ
    have e : (univ.filter (fun Δ : Fin ℓ → Fin R → Bool =>
        ∀ j, (fun q => xor (ρ q) (Δ j q)) ∉ G)) =
        Fintype.piFinset (fun _ : Fin ℓ => univ.filter
          (fun δ : Fin R → Bool => (fun q => xor (ρ q) (δ q)) ∉ G)) := by
      ext Δ; simp [Fintype.mem_piFinset]
    rw [e, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    congr 1
    rw [hc]
    apply Finset.card_bij (fun δ _ => fun q => xor (ρ q) (δ q))
    · intro δ hδ; simpa using hδ
    · intro a _ b _ e
      funext q; have := congrFun e q; simpa using this
    · intro b hb
      refine ⟨fun q => xor (ρ q) (b q), ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hb ⊢
        simpa using hb
      · funext q; simp
  have hcov : (univ : Finset (Fin ℓ → Fin R → Bool)) ⊆
      univ.biUnion (fun ρ : Fin R → Bool => univ.filter (fun Δ : Fin ℓ → Fin R → Bool =>
        ∀ j, (fun q => xor (ρ q) (Δ j q)) ∉ G)) := by
    intro Δ _
    obtain ⟨ρ, hρ⟩ := hne Δ
    simp only [mem_biUnion, mem_univ, mem_filter, true_and]
    exact ⟨ρ, hρ⟩
  have h1 := (card_le_card hcov).trans card_biUnion_le
  simp only [hbad, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, smul_eq_mul] at h1
  -- h1 : (2^R)^ℓ ≤ 2^R * c^ℓ
  have h2c : 2 * c ≤ 2 ^ R := by omega
  have h3 : (2 * c) ^ ℓ ≤ (2 ^ R) ^ ℓ := Nat.pow_le_pow_left h2c ℓ
  rw [mul_pow] at h3
  have h4 : 2 ^ ℓ * (2 ^ R) ^ ℓ ≤ 2 ^ R * (2 ^ R) ^ ℓ := by
    calc 2 ^ ℓ * (2 ^ R) ^ ℓ ≤ 2 ^ ℓ * (2 ^ R * c ^ ℓ) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ R * (2 ^ ℓ * c ^ ℓ) := by ring
      _ ≤ 2 ^ R * (2 ^ R) ^ ℓ := Nat.mul_le_mul_left _ h3
  have hpos : 0 < (2 ^ R) ^ ℓ := by positivity
  have h5 : 2 ^ ℓ ≤ 2 ^ R := Nat.le_of_mul_le_mul_right h4 hpos
  have h6 : 2 ^ R < 2 ^ ℓ := Nat.pow_lt_pow_right (by norm_num) hℓ
  omega

/-! ### Second moment -/

theorem second_moment {α β : Type*} [Fintype α] [DecidableEq β] (E : α → β → Prop)
    [∀ a b, Decidable (E a b)] (X : Finset β) (k : ℕ)
    (h1 : ∀ s, (univ.filter (fun ρ => E ρ s)).card * 2 ^ k = Fintype.card α)
    (h2 : ∀ s s', s ≠ s' → (univ.filter (fun ρ => E ρ s ∧ E ρ s')).card * 2 ^ (2 * k) =
      Fintype.card α)
    (hX : 2 ^ k ≤ X.card) :
    Fintype.card α ≤ 2 * (univ.filter (fun ρ => ∃ s ∈ X, E ρ s)).card := by
  classical
  set T := Fintype.card α
  set M := X.card
  set G := univ.filter (fun ρ => ∃ s ∈ X, E ρ s)
  let Z : α → ℕ := fun ρ => (X.filter (E ρ)).card
  have hsum : (∑ ρ, Z ρ) * 2 ^ k = M * T := by
    have : (∑ ρ, Z ρ) = ∑ s ∈ X, (univ.filter (fun ρ => E ρ s)).card := by
      simp only [Z, card_filter]
      rw [Finset.sum_comm]
    rw [this, sum_mul]
    simp only [h1, sum_const, smul_eq_mul, M]
  have hsq : (∑ ρ, Z ρ ^ 2) * 2 ^ (2 * k) ≤ M * T * 2 ^ k + M * M * T := by
    have e1 : ∀ ρ, Z ρ ^ 2 = ∑ s ∈ X, ∑ s' ∈ X, (if E ρ s ∧ E ρ s' then 1 else 0) := by
      intro ρ
      simp only [Z, card_filter, sq, sum_mul_sum]
      apply sum_congr rfl; intro s _; apply sum_congr rfl; intro s' _
      by_cases a : E ρ s <;> by_cases b : E ρ s' <;> simp [a, b]
    have e2 : (∑ ρ, Z ρ ^ 2) = ∑ s ∈ X, ∑ s' ∈ X,
        (univ.filter (fun ρ => E ρ s ∧ E ρ s')).card := by
      simp only [e1, card_filter]
      rw [Finset.sum_comm]
      apply sum_congr rfl; intro s _
      rw [Finset.sum_comm]
    rw [e2, sum_mul]
    have hterm : ∀ s ∈ X, ∀ s' ∈ X, (univ.filter (fun ρ => E ρ s ∧ E ρ s')).card * 2 ^ (2 * k)
        ≤ (if s = s' then T * 2 ^ k else 0) + T := by
      intro s _ s' _
      by_cases hs : s = s'
      · subst hs
        simp only [and_self, if_true]
        have := h1 s
        calc (univ.filter (fun ρ => E ρ s)).card * 2 ^ (2 * k)
            = ((univ.filter (fun ρ => E ρ s)).card * 2 ^ k) * 2 ^ k := by ring
          _ = T * 2 ^ k := by rw [this]
          _ ≤ T * 2 ^ k + T := Nat.le_add_right _ _
      · rw [h2 s s' hs]; simp [hs]
    calc ∑ s ∈ X, (∑ s' ∈ X, (univ.filter (fun ρ => E ρ s ∧ E ρ s')).card) * 2 ^ (2 * k)
        ≤ ∑ s ∈ X, ∑ s' ∈ X, ((if s = s' then T * 2 ^ k else 0) + T) := by
          apply sum_le_sum; intro s hs; rw [sum_mul]
          apply sum_le_sum; intro s' hs'; exact hterm s hs s' hs'
      _ = ∑ s ∈ X, (T * 2 ^ k + M * T) := by
          apply sum_congr rfl; intro s hs
          rw [sum_add_distrib, sum_ite_eq X s (fun _ => T * 2 ^ k)]
          simp [hs, M]
      _ = M * T * 2 ^ k + M * M * T := by
          rw [sum_const, smul_eq_mul]; ring
  have hZG : ∑ ρ ∈ G, Z ρ = ∑ ρ, Z ρ := by
    apply sum_subset (subset_univ _)
    intro ρ _ hρ
    simp only [G, mem_filter, mem_univ, true_and, not_exists, not_and] at hρ
    simp only [Z, card_eq_zero, filter_eq_empty_iff]
    exact fun s hs => hρ s hs
  have hCS := sq_sum_le_card_mul_sum_sq (s := G) (f := Z)
  rw [hZG] at hCS
  have hle : ∑ ρ ∈ G, Z ρ ^ 2 ≤ ∑ ρ, Z ρ ^ 2 := sum_le_sum_of_subset (subset_univ _)
  have hM : 0 < M := lt_of_lt_of_le (by positivity) hX
  by_cases h0 : T = 0
  · rw [h0]; exact Nat.zero_le _
  have hT : 0 < T := Nat.pos_of_ne_zero h0
  have key : (M * T) ^ 2 ≤ G.card * (M * T * 2 ^ k + M * M * T) := by
    calc (M * T) ^ 2 = ((∑ ρ, Z ρ) * 2 ^ k) ^ 2 := by rw [hsum]
      _ = (∑ ρ, Z ρ) ^ 2 * 2 ^ (2 * k) := by ring
      _ ≤ (G.card * ∑ ρ ∈ G, Z ρ ^ 2) * 2 ^ (2 * k) := Nat.mul_le_mul_right _ hCS
      _ ≤ (G.card * ∑ ρ, Z ρ ^ 2) * 2 ^ (2 * k) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle)
      _ = G.card * ((∑ ρ, Z ρ ^ 2) * 2 ^ (2 * k)) := by ring
      _ ≤ G.card * (M * T * 2 ^ k + M * M * T) := Nat.mul_le_mul_left _ hsq
  have key2 : G.card * (M * T * 2 ^ k + M * M * T) ≤ G.card * (2 * (M * M * T)) := by
    apply Nat.mul_le_mul_left
    have : M * T * 2 ^ k ≤ M * T * M := Nat.mul_le_mul_left _ hX
    nlinarith
  have key3 : T * (M * M * T) ≤ (2 * G.card) * (M * M * T) := by
    have := key.trans key2
    nlinarith
  exact Nat.le_of_mul_le_mul_right key3 (by positivity)

end AMRangeAvoid.Characterization.Aux.C33


namespace AMRangeAvoid.Characterization.Aux.C33

open Finset

theorem wb_getD {n : ℕ} (f : Word n) (i : ℕ) (h : i < n) :
    (wordBits f).getD i false = f ⟨i, h⟩ := by
  simp [wordBits, List.getD_eq_getElem?_getD, List.getElem?_ofFn, h]

theorem wb_length {n : ℕ} (f : Word n) : (wordBits f).length = n := by
  simp [wordBits]

theorem toZ_foldl (f : ℕ → Bool) (b : Bool) (n : ℕ) :
    toZ ((List.range n).foldl (fun v j => xor v (f j)) b) = toZ b + ∑ j ∈ range n, toZ (f j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, toZ_xor, ih,
      sum_range_succ, add_assoc]

def E (a : ProtocolParameters) (ρ : Word a.R) (s : Word a.N) : Prop :=
  ∀ row < a.k, dotRow a (wordBits ρ) (wordBits s) row = (wordBits ρ).getD (a.k * a.N + row) false

instance (a : ProtocolParameters) (ρ : Word a.R) (s : Word a.N) : Decidable (E a ρ s) := by
  unfold E; infer_instance

section psi
variable (a : ProtocolParameters) (hR : a.R = a.k * (a.N + 1)) (hN : 0 < a.N)

include hR in
theorem idx2_bound (p : Fin a.R) (h : ¬ p.1 < a.k * a.N) : p.1 - a.k * a.N < a.k := by
  have := p.2; have h2 : a.R = a.k * a.N + a.k := by rw [hR, mul_add, mul_one]
  omega

def psi (τ : Fin a.k → (Fin a.N → Bool) × Bool) : Word a.R := fun p =>
  if h : p.1 < a.k * a.N then
    (τ ⟨p.1 / a.N, (Nat.div_lt_iff_lt_mul hN).2 h⟩).1 ⟨p.1 % a.N, Nat.mod_lt _ hN⟩
  else (τ ⟨p.1 - a.k * a.N, idx2_bound a hR p h⟩).2

include hR in
theorem idx1_lt (row : Fin a.k) (j : Fin a.N) : row.1 * a.N + j.1 < a.R := by
  rw [hR]
  have h1 : row.1 * a.N + j.1 < (row.1 + 1) * a.N := by rw [add_mul, one_mul]; omega
  have h2 : (row.1 + 1) * a.N ≤ a.k * a.N := Nat.mul_le_mul_right _ row.2
  nlinarith

include hR in
theorem idx2_lt (row : Fin a.k) : a.k * a.N + row.1 < a.R := by
  rw [hR, mul_add, mul_one]; omega

theorem psi_apply1 (τ : Fin a.k → (Fin a.N → Bool) × Bool) (row : Fin a.k) (j : Fin a.N) :
    psi a hR hN τ ⟨row.1 * a.N + j.1, idx1_lt a hR row j⟩ = (τ row).1 j := by
  have hlt : row.1 * a.N + j.1 < a.k * a.N := by
    have h1 : row.1 * a.N + j.1 < (row.1 + 1) * a.N := by rw [add_mul, one_mul]; omega
    have h2 : (row.1 + 1) * a.N ≤ a.k * a.N := Nat.mul_le_mul_right _ row.2
    omega
  simp only [psi, dif_pos hlt]
  have e1 : (row.1 * a.N + j.1) / a.N = row.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt j.2, zero_add]
  have e2 : (row.1 * a.N + j.1) % a.N = j.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
  have f1 : (⟨(row.1 * a.N + j.1) / a.N, (Nat.div_lt_iff_lt_mul hN).2 hlt⟩ : Fin a.k) = row :=
    Fin.ext e1
  have f2 : (⟨(row.1 * a.N + j.1) % a.N, Nat.mod_lt _ hN⟩ : Fin a.N) = j := Fin.ext e2
  rw [f1, f2]

theorem psi_apply2 (τ : Fin a.k → (Fin a.N → Bool) × Bool) (row : Fin a.k) :
    psi a hR hN τ ⟨a.k * a.N + row.1, idx2_lt a hR row⟩ = (τ row).2 := by
  have hlt : ¬ (a.k * a.N + row.1 < a.k * a.N) := by omega
  simp only [psi, dif_neg hlt]
  congr 2
  exact Fin.ext (by simp)

theorem psi_injective : Function.Injective (psi a hR hN) := by
  intro τ τ' e
  funext row
  apply Prod.ext
  · funext j
    have := congrFun e ⟨row.1 * a.N + j.1, idx1_lt a hR row j⟩
    rwa [psi_apply1, psi_apply1] at this
  · have := congrFun e ⟨a.k * a.N + row.1, idx2_lt a hR row⟩
    rwa [psi_apply2, psi_apply2] at this

theorem psi_bijective : Function.Bijective (psi a hR hN) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨psi_injective a hR hN, ?_⟩
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, hR]
  rw [← pow_succ, ← pow_mul, mul_comm]

include hR hN in
noncomputable def psiEquiv : (Fin a.k → (Fin a.N → Bool) × Bool) ≃ Word a.R :=
  Equiv.ofBijective _ (psi_bijective a hR hN)

theorem dotRow_psi (τ : Fin a.k → (Fin a.N → Bool) × Bool) (s : Word a.N) (row : Fin a.k) :
    toZ (dotRow a (wordBits (psi a hR hN τ)) (wordBits s) row.1) = dZ (τ row).1 s := by
  unfold dotRow
  rw [toZ_foldl, dZ, ← Fin.sum_univ_eq_sum_range]
  simp only [toZ, if_neg Bool.false_ne_true, zero_add]
  apply sum_congr rfl
  intro j _
  rw [wb_getD _ _ (idx1_lt a hR row j), wb_getD _ _ j.2, psi_apply1]
  cases (τ row).1 j <;> cases s j <;> simp

theorem E_psi (τ : Fin a.k → (Fin a.N → Bool) × Bool) (s : Word a.N) :
    E a (psi a hR hN τ) s ↔ ∀ row : Fin a.k, dZ (τ row).1 s = toZ (τ row).2 := by
  unfold E
  constructor
  · intro h row
    have := h row.1 row.2
    rw [← dotRow_psi a hR hN τ s row, this, wb_getD _ _ (idx2_lt a hR row), psi_apply2]
  · intro h row hrow
    apply toZ_inj
    rw [dotRow_psi a hR hN τ s ⟨row, hrow⟩, h ⟨row, hrow⟩,
      wb_getD _ _ (idx2_lt a hR ⟨row, hrow⟩), psi_apply2]

theorem card_filter_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (P : β → Prop)
    [DecidablePred P] : (univ.filter P).card = (univ.filter (fun x => P (e x))).card := by
  apply Finset.card_bij (fun b _ => e.symm b)
  · intro b hb; simpa using hb
  · intro b _ b' _ h; simpa using h
  · intro x hx; exact ⟨e x, by simpa using hx, by simp⟩

include hR hN in
theorem card_E1 (s : Word a.N) :
    (univ.filter (fun ρ : Word a.R => E a ρ s)).card * 2 ^ a.k = Fintype.card (Word a.R) := by
  rw [card_filter_equiv (psiEquiv a hR hN)]
  have e : (univ.filter (fun τ => E a (psiEquiv a hR hN τ) s)) =
      Fintype.piFinset (fun _ : Fin a.k => univ.filter
        (fun y : (Fin a.N → Bool) × Bool => dZ y.1 s = toZ y.2)) := by
    ext τ
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact E_psi a hR hN τ s
  rw [e, Fintype.card_piFinset]
  simp only [count_row1, prod_const, card_univ, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_bool, hR]
  rw [← pow_mul, ← pow_add]; congr 1; ring

include hR hN in
theorem card_E2 (s s' : Word a.N) (hs : s ≠ s') :
    (univ.filter (fun ρ : Word a.R => E a ρ s ∧ E a ρ s')).card * 2 ^ (2 * a.k) =
      Fintype.card (Word a.R) := by
  rw [card_filter_equiv (psiEquiv a hR hN)]
  have e : (univ.filter (fun τ => E a (psiEquiv a hR hN τ) s ∧ E a (psiEquiv a hR hN τ) s')) =
      Fintype.piFinset (fun _ : Fin a.k => univ.filter
        (fun y : (Fin a.N → Bool) × Bool => dZ y.1 s = toZ y.2 ∧ dZ y.1 s' = toZ y.2)) := by
    ext τ
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    change E a (psi a hR hN τ) s ∧ E a (psi a hR hN τ) s' ↔ _
    rw [E_psi, E_psi]
    exact ⟨fun h row => ⟨h.1 row, h.2 row⟩, fun h => ⟨fun row => (h row).1, fun row => (h row).2⟩⟩
  rw [e, Fintype.card_piFinset]
  simp only [prod_const, card_univ, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, hR]
  have h2 := count_row2 s s' hs
  set c := (univ.filter (fun y : (Fin a.N → Bool) × Bool =>
    dZ y.1 s = toZ y.2 ∧ dZ y.1 s' = toZ y.2)).card
  calc c ^ a.k * 2 ^ (2 * a.k) = (2 * c) ^ a.k * 2 ^ a.k := by rw [mul_pow, mul_comm 2 a.k, pow_mul]; ring
    _ = 2 ^ (a.k * (a.N + 1)) := by rw [h2, ← pow_mul, ← pow_add]; congr 1; ring

end psi

/-- The answerable set has density at least 1/2 once the solution set is large. -/
theorem G_large (a : ProtocolParameters) (hR : a.R = a.k * (a.N + 1)) (hN : 0 < a.N)
    (X : Finset (Word a.N)) (hX : 2 ^ a.k ≤ X.card) :
    2 ^ a.R ≤ 2 * (univ.filter (fun ρ : Word a.R => ∃ s ∈ X, E a ρ s)).card := by
  have := second_moment (E a) X a.k (card_E1 a hR hN) (card_E2 a hR hN) hX
  simpa [Fintype.card_fun] using this

end AMRangeAvoid.Characterization.Aux.C33


namespace AMRangeAvoid.Characterization.Aux.C33

open Finset

theorem bitsNat_testBits (h J : ℕ) (hJ : J < 2 ^ h) :
    bitsNat ((List.range h).map (fun q => J.testBit q)) = J := by
  induction h generalizing J with
  | zero => simp at hJ; subst hJ; rfl
  | succ h ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [bitsNat]
    have e : ((fun q => J.testBit q) ∘ Nat.succ) = fun q => (J / 2).testBit q := by
      funext q; simp [Nat.testBit_succ]
    rw [e, ih (J / 2) (by rw [pow_succ] at hJ; omega)]
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one J with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

theorem map_range_getD (l : Bits) (n : ℕ) (h : l.length = n) :
    (List.range n).map (fun q => l.getD q false) = l := by
  subst h
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem slice_wordBits {n : ℕ} (s : Word n) (start count : ℕ) :
    slice (wordBits s) start count = (List.range count).map (fun q => (wordBits s).getD (start + q) false) := rfl

theorem block_ok (I : SSLBInstance) (a : ProtocolParameters) (r w : Bits) (i : ℕ)
    (Δ : Fin a.ell → Word a.R) (j : Fin a.ell) (s : Word a.N) (wt : ℕ → Word I.witness)
    (hj : j.1 < 2 ^ a.h)
    (hE : E a (fun q => xor (r.getD (i * a.R + q.1) false) (Δ j q)) s)
    (hobj : ∀ u < a.d, (I.membership.eval (slice (wordBits s) (u * I.n) I.n ++ wordBits (wt u))).getD 0 false = true)
    (hw1 : ∀ q : Fin a.R, w.getD (j.1 * a.R + q.1) false = Δ j q)
    (hw2 : ∀ q < a.h, w.getD (a.ell * a.R + i * a.blockResponse I.witness + q) false = j.1.testBit q)
    (hw3 : ∀ q (hq : q < a.N),
      w.getD (a.ell * a.R + i * a.blockResponse I.witness + a.h + q) false = s ⟨q, hq⟩)
    (hw4 : ∀ u < a.d, ∀ b (hb : b < I.witness),
      w.getD (a.ell * a.R + i * a.blockResponse I.witness + a.h + a.N + u * I.witness + b) false =
        wt u ⟨b, hb⟩) :
    checkResponseBlock I a r w i = true := by
  set start := a.ell * a.R + i * a.blockResponse I.witness with hstart
  have hjv : bitsNat (slice w start a.h) = j.1 := by
    have : slice w start a.h = (List.range a.h).map (fun q => j.1.testBit q) := by
      unfold slice; apply List.map_congr_left; intro q hq
      exact hw2 q (List.mem_range.1 hq)
    rw [this, bitsNat_testBits _ _ hj]
  have hs : slice w (start + a.h) a.N = wordBits s := by
    have : slice w (start + a.h) a.N = (List.range a.N).map (fun q => (wordBits s).getD q false) := by
      unfold slice; apply List.map_congr_left; intro q hq
      have hq' := List.mem_range.1 hq
      rw [hw3 q hq', wb_getD _ _ hq']
    rw [this, map_range_getD _ _ (wb_length s)]
  have hrho : (List.range a.R).map (fun q =>
      Bool.xor (r.getD (i * a.R + q) false) (w.getD (j.1 * a.R + q) false)) =
      wordBits (fun q : Fin a.R => xor (r.getD (i * a.R + q.1) false) (Δ j q)) := by
    rw [← map_range_getD (wordBits (fun q : Fin a.R => xor (r.getD (i * a.R + q.1) false) (Δ j q)))
      a.R (wb_length _)]
    apply List.map_congr_left; intro q hq
    have hq' := List.mem_range.1 hq
    rw [wb_getD _ _ hq', hw1 ⟨q, hq'⟩]
  have hwit : ∀ u < a.d, slice w (start + a.h + a.N + u * I.witness) I.witness = wordBits (wt u) := by
    intro u hu
    have : slice w (start + a.h + a.N + u * I.witness) I.witness =
        (List.range I.witness).map (fun q => (wordBits (wt u)).getD q false) := by
      unfold slice; apply List.map_congr_left; intro q hq
      have hq' := List.mem_range.1 hq
      rw [wb_getD _ _ hq', ← hw4 u hu q hq']
    rw [this, map_range_getD _ _ (wb_length _)]
  unfold checkResponseBlock
  simp only [← hstart]
  rw [hjv, hs, hrho]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨j.2, ?_⟩, ?_⟩
  · intro row hrow; exact hE row hrow
  · intro u hu
    rw [hwit u hu]
    exact hobj u hu

end AMRangeAvoid.Characterization.Aux.C33


namespace AMRangeAvoid.Characterization.Aux.C33

def respBit (a : ProtocolParameters) (wit : ℕ) (D : ℕ → ℕ → Bool) (J : ℕ → ℕ)
    (Sb : ℕ → ℕ → Bool) (Wb : ℕ → ℕ → ℕ → Bool) (p : ℕ) : Bool :=
  if p < a.ell * a.R then D (p / a.R) (p % a.R)
  else
    if (p - a.ell * a.R) % a.blockResponse wit < a.h then
      (J ((p - a.ell * a.R) / a.blockResponse wit)).testBit ((p - a.ell * a.R) % a.blockResponse wit)
    else if (p - a.ell * a.R) % a.blockResponse wit < a.h + a.N then
      Sb ((p - a.ell * a.R) / a.blockResponse wit) ((p - a.ell * a.R) % a.blockResponse wit - a.h)
    else Wb ((p - a.ell * a.R) / a.blockResponse wit)
      (((p - a.ell * a.R) % a.blockResponse wit - a.h - a.N) / wit)
      (((p - a.ell * a.R) % a.blockResponse wit - a.h - a.N) % wit)

section
variable (a : ProtocolParameters) (wit : ℕ) (D : ℕ → ℕ → Bool) (J : ℕ → ℕ)
    (Sb : ℕ → ℕ → Bool) (Wb : ℕ → ℕ → ℕ → Bool)

theorem respBit_shift (j q : ℕ) (hj : j < a.ell) (hq : q < a.R) :
    respBit a wit D J Sb Wb (j * a.R + q) = D j q := by
  have hlt : j * a.R + q < a.ell * a.R := by
    have : (j + 1) * a.R ≤ a.ell * a.R := Nat.mul_le_mul_right _ hj
    rw [add_mul, one_mul] at this; omega
  have hR : 0 < a.R := by omega
  unfold respBit
  rw [if_pos hlt]
  congr 1
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt hq, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]

theorem respBit_block (i o : ℕ) (ho : o < a.blockResponse wit) :
    respBit a wit D J Sb Wb (a.ell * a.R + i * a.blockResponse wit + o) =
      (if o < a.h then (J i).testBit o
       else if o < a.h + a.N then Sb i (o - a.h)
       else Wb i ((o - a.h - a.N) / wit) ((o - a.h - a.N) % wit)) := by
  have hB : 0 < a.blockResponse wit := by omega
  unfold respBit
  rw [if_neg (by omega)]
  have e0 : a.ell * a.R + i * a.blockResponse wit + o - a.ell * a.R = o + i * a.blockResponse wit := by
    omega
  rw [e0, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt ho, zero_add, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt ho]

theorem respBit_index (i q : ℕ) (hq : q < a.h) :
    respBit a wit D J Sb Wb (a.ell * a.R + i * a.blockResponse wit + q) = (J i).testBit q := by
  rw [respBit_block a wit D J Sb Wb i q (by unfold ProtocolParameters.blockResponse; omega), if_pos hq]

theorem respBit_obj (i q : ℕ) (hq : q < a.N) :
    respBit a wit D J Sb Wb (a.ell * a.R + i * a.blockResponse wit + a.h + q) = Sb i q := by
  rw [add_assoc, respBit_block a wit D J Sb Wb i (a.h + q) (by unfold ProtocolParameters.blockResponse; omega),
    if_neg (by omega), if_pos (by omega)]
  congr 1; omega

theorem respBit_wit (i u b : ℕ) (hu : u < a.d) (hb : b < wit) :
    respBit a wit D J Sb Wb (a.ell * a.R + i * a.blockResponse wit + a.h + a.N + u * wit + b) =
      Wb i u b := by
  have hlt : u * wit + b < a.d * wit := by
    have : (u + 1) * wit ≤ a.d * wit := Nat.mul_le_mul_right _ hu
    rw [add_mul, one_mul] at this; omega
  have e : a.ell * a.R + i * a.blockResponse wit + a.h + a.N + u * wit + b =
      a.ell * a.R + i * a.blockResponse wit + (a.h + a.N + (u * wit + b)) := by ring
  rw [e, respBit_block a wit D J Sb Wb i _ (by unfold ProtocolParameters.blockResponse; omega),
    if_neg (by omega), if_neg (by omega)]
  have e2 : a.h + a.N + (u * wit + b) - a.h - a.N = b + u * wit := by omega
  have hw : 0 < wit := by omega
  rw [e2, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hb, zero_add, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hb]

end

end AMRangeAvoid.Characterization.Aux.C33


namespace AMRangeAvoid.Characterization.Aux.C33

theorem readUnary_len : ∀ (b : Bits) (k : ℕ) (rest : Bits), readUnary b = some (k, rest) →
    b.length = k + 1 + rest.length
  | [], k, rest, h => by simp [readUnary] at h
  | false :: bs, k, rest, h => by
    simp [readUnary] at h; obtain ⟨rfl, rfl⟩ := h; simp; omega
  | true :: bs, k, rest, h => by
    simp only [readUnary] at h
    cases hb : readUnary bs with
    | none => simp [hb] at h
    | some p =>
      obtain ⟨m, r'⟩ := p
      simp [hb] at h
      obtain ⟨rfl, rfl⟩ := h
      have := readUnary_len bs m r' hb
      simp; omega

theorem readFrame_len (b p rest : Bits) (h : readFrame b = some (p, rest)) :
    b.length = 2 * p.length + 1 + rest.length := by
  unfold readFrame at h
  cases hb : readUnary b with
  | none => simp [hb] at h
  | some q =>
    obtain ⟨m, r'⟩ := q
    have := readUnary_len b m r' hb
    simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h with hm
    · simp at h; obtain ⟨rfl, rfl⟩ := h
      simp [List.length_take, List.length_drop]; omega

theorem readNat_len (b rest : Bits) (v : ℕ) (h : readNat b = some (v, rest)) :
    rest.length ≤ b.length := by
  unfold readNat at h
  cases hb : readFrame b with
  | none => simp [hb] at h
  | some q =>
    obtain ⟨p, r'⟩ := q
    have := readFrame_len b p r' hb
    simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h
    · simp at h; obtain ⟨rfl, rfl⟩ := h; omega

theorem readCircuit_len (b rest : Bits) (C : Circuit) (h : readCircuit b = some (C, rest)) :
    2 * C.inputs + 1 ≤ b.length := by
  unfold readCircuit at h
  cases hb : readFrame b with
  | none => simp [hb] at h
  | some q =>
    obtain ⟨p, r'⟩ := q
    have := readFrame_len b p r' hb
    simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨ng, r1⟩, -, ⟨gs, r2⟩, -, ⟨no, r3⟩, -, ⟨os, r4⟩, -, h⟩ := h
    split_ifs at h
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    simp; omega

theorem decode_len (x : Bits) (I : SSLBInstance) (h : decodeSSLB x = some I) :
    2 * I.membership.inputs + 1 ≤ x.length ∧ I.valid = true := by
  unfold decodeSSLB at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨n, r1⟩, h1, ⟨w, r2⟩, h2, ⟨τ, r3⟩, h3, ⟨P, r4⟩, h4, ⟨C, r5⟩, h5, h⟩ := h
  split_ifs at h with hc
  simp at h
  subst h
  refine ⟨?_, hc.2⟩
  have := readNat_len _ _ _ h1
  have := readNat_len _ _ _ h2
  have := readNat_len _ _ _ h3
  have := readCircuit_len _ _ _ h4
  simp only at *
  omega

end AMRangeAvoid.Characterization.Aux.C33


namespace AMRangeAvoid.Characterization.Aux.C33

open Finset

theorem num_bounds (n wit L lg h k N R : ℕ) (hL : 2 * (n + wit) + 1 ≤ L) (hN : N = 12 * n * n)
    (hlg : lg ≤ N) (hk : k = 2 * (12 * n) - 1 + lg) (hR' : R = k * (N + 1)) (hh : h ≤ R + 1) :
    ((R + 1) * R + 2) * R ≤ 4000000 * (L + 1) ^ 12 ∧
    (R + 1) * R + ((R + 1) * R + 2) * (h + N + 12 * n * wit) ≤ 4000000 * (L + 1) ^ 12 := by
  set M := L + 1 with hM
  have hM1 : 1 ≤ M := by omega
  have h2n : 2 * n ≤ M := by omega
  have h2w : 2 * wit ≤ M := by omega
  have hMM : 1 ≤ M * M := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hNb : N ≤ 3 * (M * M) := by
    have := Nat.mul_le_mul h2n h2n; subst hN; nlinarith
  have hk : k ≤ 15 * (M * M) := by
    have : 12 * M ≤ 12 * (M * M) := by nlinarith
    omega
  have hR : R ≤ 60 * (M * M * (M * M)) := by
    have h1 : N + 1 ≤ 4 * (M * M) := by omega
    have := Nat.mul_le_mul hk h1
    subst hR'; nlinarith
  set M4 := M * M * (M * M)
  have hM4 : 1 ≤ M4 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hell : R + 1 ≤ 61 * M4 := by omega
  have hER : (R + 1) * R ≤ 3660 * (M4 * M4) := by
    have := Nat.mul_le_mul hell hR; nlinarith
  have hM8 : 1 ≤ M4 * M4 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have ht : (R + 1) * R + 2 ≤ 3662 * (M4 * M4) := by omega
  have hpow : M ^ 12 = M4 * M4 * M4 := by simp only [M4]; ring
  have hdw : 12 * n * wit ≤ 3 * (M * M) := by
    have := Nat.mul_le_mul h2n h2w; nlinarith
  constructor
  · have := Nat.mul_le_mul ht hR
    rw [hpow]; nlinarith
  · have hB : h + N + 12 * n * wit ≤ 67 * M4 := by
      have : M * M ≤ M4 := by simp only [M4]; nlinarith
      omega
    have h1 := Nat.mul_le_mul ht hB
    have h2 : M4 * M4 ≤ M4 * M4 * M4 := Nat.le_mul_of_pos_right _ (by omega)
    rw [hpow]; nlinarith

def objOK (I : SSLBInstance) (a : ProtocolParameters) (s : Word a.N) : Prop :=
  ∀ u < a.d, ∃ wt : Word I.witness,
    (I.membership.eval (slice (wordBits s) (u * I.n) I.n ++ wordBits wt)).getD 0 false = true

instance (I : SSLBInstance) (a : ProtocolParameters) (s : Word a.N) : Decidable (objOK I a s) := by
  unfold objOK; infer_instance

theorem X_large (I : SSLBInstance) (a : ProtocolParameters) (hNd : a.N = a.d * I.n) (hn : 0 < I.n) :
    I.elements.card ^ a.d ≤ (univ.filter (objOK I a)).card := by
  classical
  have hdiv : ∀ p : Fin a.N, p.1 / I.n < a.d := by
    intro p
    have h2 : p.1 < a.d * I.n := by rw [← hNd]; exact p.2
    exact (Nat.div_lt_iff_lt_mul hn).2 h2
  let F : (Fin a.d → Word I.n) → Word a.N := fun obj p =>
    obj ⟨p.1 / I.n, hdiv p⟩ ⟨p.1 % I.n, Nat.mod_lt _ hn⟩
  have hidx : ∀ (u : Fin a.d) (q : Fin I.n), u.1 * I.n + q.1 < a.N := by
    intro u q; rw [hNd]
    have : (u.1 + 1) * I.n ≤ a.d * I.n := Nat.mul_le_mul_right _ u.2
    rw [add_mul, one_mul] at this; omega
  have hF : ∀ obj (u : Fin a.d) (q : Fin I.n), F obj ⟨u.1 * I.n + q.1, hidx u q⟩ = obj u q := by
    intro obj u q
    simp only [F]
    have e1 : (u.1 * I.n + q.1) / I.n = u.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt q.2, zero_add]
    have e2 : (u.1 * I.n + q.1) % I.n = q.1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.2]
    have f1 : (⟨(u.1 * I.n + q.1) / I.n, hdiv ⟨_, hidx u q⟩⟩ : Fin a.d) = u := Fin.ext e1
    have f2 : (⟨(u.1 * I.n + q.1) % I.n, Nat.mod_lt _ hn⟩ : Fin I.n) = q := Fin.ext e2
    rw [f1, f2]
  have hslice : ∀ obj (u : Fin a.d), slice (wordBits (F obj)) (u.1 * I.n) I.n = wordBits (obj u) := by
    intro obj u
    rw [← map_range_getD (wordBits (obj u)) I.n (wb_length _)]
    unfold slice; apply List.map_congr_left; intro q hq
    have hq' := List.mem_range.1 hq
    rw [wb_getD _ _ hq', wb_getD _ _ (hidx u ⟨q, hq'⟩), hF obj u ⟨q, hq'⟩]
  calc I.elements.card ^ a.d = (Fintype.piFinset (fun _ : Fin a.d => I.elements)).card := by
        rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    _ ≤ (univ.filter (objOK I a)).card := by
        apply card_le_card_of_injOn F
        · intro obj hobj
          simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and]
          rw [Fintype.coe_piFinset, Set.mem_pi] at hobj
          intro u hu
          have hm := hobj ⟨u, hu⟩ (Set.mem_univ _)
          simp only [SSLBInstance.elements, coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hm
          obtain ⟨wt, hwt⟩ := hm
          exact ⟨wt, by rw [hslice obj ⟨u, hu⟩]; exact hwt⟩
        · intro o1 _ o2 _ e
          funext u q
          rw [← hF o1 u q, ← hF o2 u q, e]

theorem block_pos_lt (a : ProtocolParameters) (wit i o : ℕ) (hi : i < a.t)
    (ho : o < a.blockResponse wit) :
    a.ell * a.R + i * a.blockResponse wit + o < a.rawResponse wit := by
  unfold ProtocolParameters.rawResponse
  have : (i + 1) * a.blockResponse wit ≤ a.t * a.blockResponse wit := Nat.mul_le_mul_right _ hi
  rw [add_mul, one_mul] at this; omega

theorem run_eq : sslbVerifier.run = protocolAccept := rfl

theorem completeness : ∀ x ∈ SSLB.yes,
    ∀ r : Word (sslbVerifier.random.value x.length),
      ∃ w : Word (sslbVerifier.response.value x.length),
        sslbVerifier.run x (wordBits r) (wordBits w) = true := by
  classical
  rintro x ⟨I, hdec, hτ0, hS⟩ r
  change Word (protocolBound x.length) at r
  obtain ⟨hlen, hval⟩ := decode_len x I hdec
  simp only [SSLBInstance.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
  obtain ⟨⟨⟨_, hPin, _, _, _⟩, _⟩, _⟩ := hval
  have hS2 : I.elements.card ≤ 2 ^ I.n := by
    have := card_le_univ I.elements
    simpa [Fintype.card_fun] using this
  have h4 : 4 * I.threshold ≤ 2 ^ I.n := le_trans hS hS2
  have hn2 : 2 ≤ I.n := by
    by_contra hc
    have h1 : 2 ^ I.n ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  set a := parameters I with ha
  have hRdef : a.R = a.k * (a.N + 1) := rfl
  have hNd : a.N = a.d * I.n := rfl
  have hd : a.d = 12 * I.n := rfl
  have hell : a.ell = a.R + 1 := rfl
  have ht : a.t = a.ell * a.R + 2 := rfl
  have hh : a.h = Nat.clog 2 a.ell := rfl
  have hk : a.k = 2 * a.d - 1 + Nat.log 2 (I.threshold ^ a.d) := rfl
  have hNpos : 0 < a.N := by rw [hNd, hd]; positivity
  -- message lengths
  have hlg : Nat.log 2 (I.threshold ^ a.d) ≤ 12 * I.n * I.n := by
    have h1 : I.threshold ^ a.d ≤ 2 ^ (I.n * a.d) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (by omega) _
    have := Nat.log_mono_right (b := 2) h1
    rw [Nat.log_pow (by norm_num)] at this
    rw [hd] at this ⊢; linarith [this]
  have hhle : a.h ≤ a.R + 1 := by
    rw [hh, hell]; exact Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have hnb := num_bounds I.n I.witness x.length (Nat.log 2 (I.threshold ^ a.d)) a.h a.k a.N a.R
    (by omega) (by rw [hNd, hd]) hlg (by rw [hk, hd]) hRdef hhle
  have hRR : a.rawRandom ≤ protocolBound x.length := by
    unfold ProtocolParameters.rawRandom protocolBound; rw [ht, hell]; exact hnb.1
  have hRW : a.rawResponse I.witness ≤ protocolBound x.length := by
    unfold ProtocolParameters.rawResponse ProtocolParameters.blockResponse protocolBound
    rw [ht, hell]
    exact hnb.2
  -- the answerable set
  have hX : 2 ^ a.k ≤ (univ.filter (objOK I a)).card := by
    have h1 := X_large I a hNd (by omega)
    have h2 : (4 * I.threshold) ^ a.d ≤ I.elements.card ^ a.d := Nat.pow_le_pow_left hS _
    have h3 : 2 ^ a.k ≤ (4 * I.threshold) ^ a.d := by
      rw [hk, pow_add, mul_pow]
      have hp := Nat.pow_log_le_self 2 (x := I.threshold ^ a.d) (by positivity)
      have : 2 ^ (2 * a.d - 1) ≤ 4 ^ a.d := by
        rw [show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      exact Nat.mul_le_mul this hp
    omega
  have hG := G_large a hRdef hNpos _ hX
  obtain ⟨Δ, hΔ⟩ := covering _ hG (show a.R < a.ell by omega)
  choose jf hjf using hΔ
  have hs : ∀ ρ : Word a.R, ∃ s, objOK I a s ∧ E a (fun q => xor (ρ q) (Δ (jf ρ) q)) s := by
    intro ρ
    have := hjf ρ
    simp only [mem_filter, mem_univ, true_and] at this
    obtain ⟨s, hs1, hs2⟩ := this
    exact ⟨s, hs1, hs2⟩
  choose sf hsf1 hsf2 using hs
  choose wf hwf using hsf1
  let ρi : ℕ → Word a.R := fun i q => (wordBits r).getD (i * a.R + q.1) false
  let D : ℕ → ℕ → Bool := fun j q => if h : j < a.ell ∧ q < a.R then Δ ⟨j, h.1⟩ ⟨q, h.2⟩ else false
  let J : ℕ → ℕ := fun i => (jf (ρi i)).1
  let Sb : ℕ → ℕ → Bool := fun i q => (wordBits (sf (ρi i))).getD q false
  let Wb : ℕ → ℕ → ℕ → Bool := fun i u b =>
    if h : u < a.d then (wordBits (wf (ρi i) u h)).getD b false else false
  let w : Word (protocolBound x.length) := fun p => respBit a I.witness D J Sb Wb p.1
  refine ⟨w, ?_⟩
  have hwget : ∀ p (hp : p < protocolBound x.length),
      (wordBits w).getD p false = respBit a I.witness D J Sb Wb p := by
    intro p hp; rw [wb_getD _ _ hp]
  rw [run_eq]
  unfold protocolAccept
  rw [if_pos ⟨wb_length r, wb_length w⟩, hdec]
  simp only
  rw [if_pos h4]
  rw [← ha, if_pos ⟨hRR.trans_eq (wb_length r).symm, hRW.trans_eq (wb_length w).symm⟩]
  rw [List.all_eq_true]
  intro i hi
  have hi' := List.mem_range.1 hi
  have hBpos : a.h + a.N ≤ a.blockResponse I.witness := by
    unfold ProtocolParameters.blockResponse; omega
  refine block_ok I a (wordBits r) (wordBits w) i Δ (jf (ρi i)) (sf (ρi i))
    (fun u => if h : u < a.d then wf (ρi i) u h else fun _ => false)
    (lt_of_lt_of_le (jf (ρi i)).2 (by rw [hh]; exact Nat.le_pow_clog (by norm_num) _))
    (hsf2 (ρi i)) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    simp only [dif_pos hu]
    exact hwf (ρi i) u hu
  · intro q
    have hpos : (jf (ρi i)).1 * a.R + q.1 < a.ell * a.R := by
      have : ((jf (ρi i)).1 + 1) * a.R ≤ a.ell * a.R := Nat.mul_le_mul_right _ (jf (ρi i)).2
      rw [add_mul, one_mul] at this; omega
    rw [hwget _ (by unfold ProtocolParameters.rawResponse at hRW; omega),
      respBit_shift a I.witness D J Sb Wb _ _ (jf (ρi i)).2 q.2]
    simp only [D, dif_pos (And.intro (jf (ρi i)).2 q.2)]
  · intro q hq
    rw [hwget _ (lt_of_lt_of_le (block_pos_lt a I.witness i q hi' (by omega)) hRW),
      respBit_index a I.witness D J Sb Wb i q hq]
  · intro q hq
    have := block_pos_lt a I.witness i (a.h + q) hi' (by omega)
    rw [hwget _ (by rw [← add_assoc] at this; omega), respBit_obj a I.witness D J Sb Wb i q hq]
    simp only [Sb]; rw [wb_getD _ _ hq]
  · intro u hu b hb
    have hlt : u * I.witness + b < a.d * I.witness := by
      have : (u + 1) * I.witness ≤ a.d * I.witness := Nat.mul_le_mul_right _ hu
      rw [add_mul, one_mul] at this; omega
    have := block_pos_lt a I.witness i (a.h + a.N + (u * I.witness + b)) hi'
      (by unfold ProtocolParameters.blockResponse; omega)
    rw [hwget _ (by
        have e : a.ell * a.R + i * a.blockResponse I.witness + a.h + a.N + u * I.witness + b =
          a.ell * a.R + i * a.blockResponse I.witness + (a.h + a.N + (u * I.witness + b)) := by ring
        rw [e]; omega),
      respBit_wit a I.witness D J Sb Wb i u b hu hb]
    simp only [Wb, dif_pos hu, dif_pos hu]
    rw [wb_getD _ _ hb]

end AMRangeAvoid.Characterization.Aux.C33

open AMRangeAvoid.Characterization AMRangeAvoid.Characterization.Aux

theorem solution : ∀ x ∈ SSLB.yes,
    ∀ r : Word (sslbVerifier.random.value x.length),
      ∃ w : Word (sslbVerifier.response.value x.length),
        sslbVerifier.run x (wordBits r) (wordBits w) = true :=
  AMRangeAvoid.Characterization.Aux.C33.completeness
