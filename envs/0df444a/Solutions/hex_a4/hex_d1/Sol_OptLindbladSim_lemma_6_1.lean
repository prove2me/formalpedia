-- Prove2me | solution 1 for OptLindbladSim.lemma_6_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:33:20.546153+00:00
-- url     : https://prove2.me/submissions/559c8164-53e1-4e40-9d76-4cf773a70847

import Definitions.hex_c0.hex_6c.Def_OptLindbladSim_Reuse

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped Matrix ComplexConjugate ComplexOrder Kronecker

open OptLindbladSim
open LindbladQueryOptimal.Simulation

namespace W61L

/-- 0/1 matrix of a function `f : T → Y`: column `t` is the basis vector `f t`. -/
def fmat {Y T : Type} [DecidableEq Y] (f : T → Y) : Matrix Y T ℂ :=
  fun y t => if y = f t then 1 else 0

lemma mul_fmat_apply {Y Z T : Type} [Fintype Y] [DecidableEq Y] (A : Matrix Z Y ℂ) (f : T → Y)
    (z : Z) (t : T) : (A * fmat f) z t = A z (f t) := by
  simp [fmat, Matrix.mul_apply]

lemma fmat_ct_fmat {Y T U : Type} [Fintype Y] [DecidableEq Y] (f : T → Y) (g : U → Y) :
    (fmat f)ᴴ * fmat g = fun t u => if f t = g u then 1 else 0 := by
  ext t u
  rw [mul_fmat_apply]
  simp [fmat, Matrix.conjTranspose_apply, eq_comm]

lemma fmat_isometry {Y T : Type} [Fintype Y] [DecidableEq Y] [DecidableEq T] (f : T → Y)
    (hf : Function.Injective f) : (fmat f)ᴴ * fmat f = 1 := by
  rw [fmat_ct_fmat]
  ext t u
  simp [Matrix.one_apply, hf.eq_iff]

lemma fmat_comp {Y T : Type} [Fintype Y] [DecidableEq Y] (σ : Y → Y) (f : T → Y) :
    fmat σ * fmat f = fmat (σ ∘ f) := by
  ext y t
  rw [mul_fmat_apply]
  rfl

lemma fmat_id {Y : Type} [DecidableEq Y] : fmat (id : Y → Y) = 1 := by
  ext y y'
  simp [fmat, Matrix.one_apply]

lemma fmat_invol_ct {Y : Type} [DecidableEq Y] (σ : Y → Y) (hσ : Function.Involutive σ) :
    (fmat σ)ᴴ = fmat σ := by
  ext y z
  simp only [fmat, Matrix.conjTranspose_apply]
  by_cases h : z = σ y
  · subst h
    simp [hσ y]
  · have h2 : ¬ y = σ z := by
      intro h3
      apply h
      rw [h3, hσ z]
    simp [h, h2]

lemma fmat_invol_unitary {Y : Type} [Fintype Y] [DecidableEq Y] (σ : Y → Y)
    (hσ : Function.Involutive σ) : LindbladQueryOptimal.Simulation.unitary (fmat σ) := by
  have h1 : fmat σ * fmat σ = 1 := by
    rw [fmat_comp]
    have : σ ∘ σ = id := by
      funext y
      exact hσ y
    rw [this, fmat_id]
  unfold LindbladQueryOptimal.Simulation.unitary
  rw [fmat_invol_ct σ hσ]
  exact ⟨h1, h1⟩

/-- Intertwining a matrix with the restriction to the range of an injective map. -/
lemma intertwine {Y T : Type} [Fintype Y] [Fintype T] [DecidableEq Y] [DecidableEq T]
    (A : Matrix Y Y ℂ) (B : Matrix T T ℂ) (f : T → Y) (hf : Function.Injective f)
    (h0 : ∀ y t, A y (f t) ≠ 0 → ∃ t', y = f t')
    (h1 : ∀ t' t, A (f t') (f t) = B t' t) :
    A * fmat f = fmat f * B := by
  ext y t
  rw [mul_fmat_apply]
  by_cases hy : ∃ t', y = f t'
  · obtain ⟨t', rfl⟩ := hy
    rw [h1, Matrix.mul_apply]
    rw [Finset.sum_eq_single t']
    · simp [fmat]
    · intro b _ hb
      simp [fmat, hf.eq_iff, Ne.symm hb]
    · intro h
      exact absurd (Finset.mem_univ t') h
  · have hA : A y (f t) = 0 := by
      by_contra hne
      exact hy (h0 y t hne)
    rw [hA, Matrix.mul_apply]
    symm
    apply Finset.sum_eq_zero
    intro t' _
    have : ¬ y = f t' := fun h => hy ⟨t', h⟩
    simp [fmat, this]

lemma unitary_mul' {Y : Type} [Fintype Y] [DecidableEq Y] (A B : Matrix Y Y ℂ)
    (hA : LindbladQueryOptimal.Simulation.unitary A)
    (hB : LindbladQueryOptimal.Simulation.unitary B) :
    LindbladQueryOptimal.Simulation.unitary (A * B) := by
  obtain ⟨hA1, hA2⟩ := hA
  obtain ⟨hB1, hB2⟩ := hB
  constructor
  · rw [Matrix.conjTranspose_mul]
    calc Bᴴ * Aᴴ * (A * B) = Bᴴ * (Aᴴ * A) * B := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hA1, Matrix.mul_one, hB1]
  · rw [Matrix.conjTranspose_mul]
    calc A * B * (Bᴴ * Aᴴ) = A * (B * Bᴴ) * Aᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hB2, Matrix.mul_one, hA2]

lemma unitary_ct' {Y : Type} [Fintype Y] [DecidableEq Y] (A : Matrix Y Y ℂ)
    (hA : LindbladQueryOptimal.Simulation.unitary A) :
    LindbladQueryOptimal.Simulation.unitary Aᴴ := by
  obtain ⟨hA1, hA2⟩ := hA
  constructor
  · rw [Matrix.conjTranspose_conjTranspose]; exact hA2
  · rw [Matrix.conjTranspose_conjTranspose]; exact hA1

lemma unitary_one' {Y : Type} [Fintype Y] [DecidableEq Y] :
    LindbladQueryOptimal.Simulation.unitary (1 : Matrix Y Y ℂ) := by
  constructor <;> simp

lemma unitary_list_prod' {Y : Type} [Fintype Y] [DecidableEq Y] (l : List (Matrix Y Y ℂ))
    (h : ∀ U ∈ l, LindbladQueryOptimal.Simulation.unitary U) :
    LindbladQueryOptimal.Simulation.unitary l.prod := by
  induction l with
  | nil => simpa using unitary_one'
  | cons a l ih =>
    rw [List.prod_cons]
    apply unitary_mul'
    · exact h a (by simp)
    · exact ih (fun U hU => h U (by simp [hU]))

end W61L

namespace W61L

section Lift

variable {Y N : Type} [Fintype Y] [DecidableEq Y] [Fintype N] [DecidableEq N]
  {T : N → Type} [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]

/-- Block-diagonal operator `Σ_n E_n X_n E_n†`. -/
def bd (E : ∀ n, Matrix Y (T n) ℂ) (X : ∀ n, Matrix (T n) (T n) ℂ) : Matrix Y Y ℂ :=
  ∑ n, E n * X n * (E n)ᴴ

variable (E : ∀ n, Matrix Y (T n) ℂ) (hEE : ∀ n, (E n)ᴴ * E n = 1)
  (hEO : ∀ n m, n ≠ m → (E n)ᴴ * E m = 0)
include hEE hEO

lemma bd_mul_E (X : ∀ n, Matrix (T n) (T n) ℂ) (m : N) : bd E X * E m = E m * X m := by
  unfold bd
  rw [Matrix.sum_mul, Finset.sum_eq_single m]
  · rw [Matrix.mul_assoc, hEE, Matrix.mul_one]
  · intro b _ hb
    rw [Matrix.mul_assoc, hEO b m hb, Matrix.mul_zero]
  · intro h; exact absurd (Finset.mem_univ m) h

lemma E_ct_mul_bd (X : ∀ n, Matrix (T n) (T n) ℂ) (m : N) : (E m)ᴴ * bd E X = X m * (E m)ᴴ := by
  unfold bd
  rw [Matrix.mul_sum, Finset.sum_eq_single m]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hEE, Matrix.one_mul]
  · intro b _ hb
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hEO m b (Ne.symm hb), Matrix.zero_mul,
      Matrix.zero_mul]
  · intro h; exact absurd (Finset.mem_univ m) h

lemma bd_mul_bd (X Z : ∀ n, Matrix (T n) (T n) ℂ) :
    bd E X * bd E Z = bd E (fun n => X n * Z n) := by
  conv_lhs => rw [bd, Matrix.sum_mul]
  unfold bd
  apply Finset.sum_congr rfl
  intro n _
  have h := E_ct_mul_bd E hEE hEO Z n
  unfold bd at h
  rw [Matrix.mul_assoc, h]
  simp only [Matrix.mul_assoc]

omit hEE hEO in
lemma bd_ct (X : ∀ n, Matrix (T n) (T n) ℂ) : (bd E X)ᴴ = bd E (fun n => (X n)ᴴ) := by
  unfold bd
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The lift `Σ_n E_n U_n E_n† + (1 − Σ_n E_n E_n†)`. -/
def lift (U : ∀ n, Matrix (T n) (T n) ℂ) : Matrix Y Y ℂ :=
  bd E U + (1 - bd E (fun _ => 1))

omit hEE hEO in
lemma lift_def (U : ∀ n, Matrix (T n) (T n) ℂ) :
    lift E U = bd E U + (1 - bd E (fun _ => 1)) := rfl

lemma lift_mul_E (U : ∀ n, Matrix (T n) (T n) ℂ) (m : N) : lift E U * E m = E m * U m := by
  rw [lift_def, Matrix.add_mul, Matrix.sub_mul, bd_mul_E E hEE hEO, bd_mul_E E hEE hEO]
  simp

lemma lift_unitary (U : ∀ n, Matrix (T n) (T n) ℂ)
    (hU : ∀ n, LindbladQueryOptimal.Simulation.unitary (U n)) :
    LindbladQueryOptimal.Simulation.unitary (lift E U) := by
  have h1 : (fun n => (U n)ᴴ * U n) = (fun _ => (1 : Matrix (T _) (T _) ℂ)) := by
    funext n; exact (hU n).1
  have h2 : (fun n => U n * (U n)ᴴ) = (fun _ => (1 : Matrix (T _) (T _) ℂ)) := by
    funext n; exact (hU n).2
  have hct : (lift E U)ᴴ = bd E (fun n => (U n)ᴴ) + (1 - bd E (fun _ => 1)) := by
    rw [lift_def, Matrix.conjTranspose_add, Matrix.conjTranspose_sub, bd_ct E, bd_ct E]
    simp
  have hb1 : ∀ (X : ∀ n, Matrix (T n) (T n) ℂ), bd E X * bd E (fun _ => 1) = bd E X := by
    intro X; rw [bd_mul_bd E hEE hEO]; simp
  have hb2 : ∀ (X : ∀ n, Matrix (T n) (T n) ℂ), bd E (fun _ => 1) * bd E X = bd E X := by
    intro X; rw [bd_mul_bd E hEE hEO]; simp
  constructor
  · rw [hct, lift_def]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, hb1, hb2]
    rw [bd_mul_bd E hEE hEO, h1]
    abel
  · rw [hct, lift_def]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, hb1, hb2]
    rw [bd_mul_bd E hEE hEO, h2]
    abel

lemma lift_ct_mul_E (U : ∀ n, Matrix (T n) (T n) ℂ)
    (hU : ∀ n, LindbladQueryOptimal.Simulation.unitary (U n)) (m : N) :
    (lift E U)ᴴ * E m = E m * (U m)ᴴ := by
  have hl := lift_unitary E hEE hEO U hU
  calc (lift E U)ᴴ * E m = (lift E U)ᴴ * (E m * (U m * (U m)ᴴ)) := by
        rw [(hU m).2, Matrix.mul_one]
    _ = (lift E U)ᴴ * (lift E U * E m) * (U m)ᴴ := by
        rw [lift_mul_E E hEE hEO]; simp only [Matrix.mul_assoc]
    _ = E m * (U m)ᴴ := by
        rw [← Matrix.mul_assoc, hl.1, Matrix.one_mul]

end Lift

lemma Fhat_unitary {P K : Type} [Fintype P] [Fintype K] [DecidableEq P] [DecidableEq K] {N : ℕ}
    (F : Op (Fin N)) (hF : LindbladQueryOptimal.Simulation.unitary F) :
    LindbladQueryOptimal.Simulation.unitary (Fhat (P := P) (K := K) F) := by
  have hk1 : (F ⊗ₖ (1 : Op P))ᴴ * (F ⊗ₖ (1 : Op P)) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hF.1, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.one_kronecker_one]
  have hk2 : (F ⊗ₖ (1 : Op P)) * (F ⊗ₖ (1 : Op P))ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hF.2, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.one_kronecker_one]
  unfold Fhat
  constructor
  · rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hk1]
    simp [Matrix.fromBlocks_one]
  · rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hk2]
    simp [Matrix.fromBlocks_one]

lemma rev_prod_ofFn_succ {M : Type} [Monoid M] {k : ℕ} (f : Fin (k + 1) → M) :
    (List.ofFn f).reverse.prod = f (Fin.last k) * (List.ofFn fun i : Fin k => f i.castSucc).reverse.prod := by
  rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append]
  simp

/-- Telescoping of the circuit product. -/
lemma telescope {Y : Type} [Fintype Y] [DecidableEq Y] (X : Matrix Y Y ℂ) (Ψ : ℕ → Matrix Y Y ℂ)
    (F0 F1 : Matrix Y Y ℂ) (B : ℕ → Matrix Y Y ℂ) (n : ℕ)
    (hB0 : B 0 = Ψ 0 * F0) (hBi : ∀ i, 1 ≤ i → i < n → B i = Ψ i * (Ψ (i - 1))ᴴ)
    (hBn : B n = F1 * (Ψ (n - 1))ᴴ) (hn : 1 ≤ n) :
    (List.ofFn fun i : Fin n => B (i.val + 1) * X).reverse.prod * B 0 =
      F1 * (List.ofFn fun ℓ : Fin n => (Ψ ℓ.val)ᴴ * X * Ψ ℓ.val).reverse.prod * F0 := by
  have key : ∀ k, k < n → (List.ofFn fun i : Fin k => B (i.val + 1) * X).reverse.prod * B 0 =
      Ψ k * (List.ofFn fun ℓ : Fin k => (Ψ ℓ.val)ᴴ * X * Ψ ℓ.val).reverse.prod * F0 := by
    intro k
    induction k with
    | zero => intro _; simp [hB0]
    | succ k ih =>
      intro hk
      rw [rev_prod_ofFn_succ, rev_prod_ofFn_succ, Matrix.mul_assoc]
      simp only [Fin.val_last, Fin.val_castSucc]
      rw [ih (by omega), hBi (k + 1) (by omega) hk]
      simp only [Nat.add_sub_cancel, Matrix.mul_assoc]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [rev_prod_ofFn_succ, rev_prod_ofFn_succ, Matrix.mul_assoc]
  simp only [Fin.val_last, Fin.val_castSucc]
  rw [key k (by omega), hBn]
  simp only [Nat.add_sub_cancel, Matrix.mul_assoc]

/-- Pushing an intertwined product through. -/
lemma prod_intertwine {Y T : Type} [Fintype Y] [Fintype T] [DecidableEq Y] [DecidableEq T]
    (G : ℕ → Matrix Y Y ℂ) (B : ℕ → Matrix T T ℂ) (E : Matrix Y T ℂ)
    (h : ∀ ℓ, G ℓ * E = E * B ℓ) (k : ℕ) :
    (List.ofFn fun ℓ : Fin k => G ℓ.val).reverse.prod * E =
      E * (List.ofFn fun ℓ : Fin k => B ℓ.val).reverse.prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rev_prod_ofFn_succ, rev_prod_ofFn_succ]
    simp only [Fin.val_last, Fin.val_castSucc]
    rw [Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h, Matrix.mul_assoc]

lemma prod_trunc {T : Type} [Fintype T] [DecidableEq T] (B : ℕ → Matrix T T ℂ) (n : ℕ)
    (h : ∀ ℓ, n ≤ ℓ → B ℓ = 1) (k : ℕ) (hk : n ≤ k) :
    (List.ofFn fun ℓ : Fin k => B ℓ.val).reverse.prod =
      (List.ofFn fun ℓ : Fin n => B ℓ.val).reverse.prod := by
  induction k with
  | zero =>
    have : n = 0 := by omega
    subst this; rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hk with h1 | h1
    · rw [h1]
    · rw [rev_prod_ofFn_succ]
      simp only [Fin.val_last, Fin.val_castSucc]
      rw [h k (by omega), Matrix.one_mul, ih (by omega)]

end W61L

namespace W61L

section Concrete

variable {P K : Type} [Fintype P] [Fintype K] [DecidableEq P] [DecidableEq K] {R : ℕ}

/-- Canonical embedding of the reuse space of length `n+1` (selector `n`). -/
def emb (n : Fin R) : (Fin (n.val + 1) × P) ⊕ K → Bool × (P ⊕ K) × (Fin R × Option (Fin R))
  | .inl (a, p) => (false, .inl p, (n, some ⟨a.val, Nat.lt_of_lt_of_le a.isLt n.isLt⟩))
  | .inr k => (false, .inr k, (n, none))

lemma emb_injective (n : Fin R) : Function.Injective (emb (P := P) (K := K) n) := by
  intro t t' h
  rcases t with ⟨a, p⟩ | k <;> rcases t' with ⟨a', p'⟩ | k' <;> simp [emb, Fin.ext_iff] at h ⊢
  · exact ⟨h.2, h.1⟩
  · exact h

/-- The basis permutation moving copy `ℓ` and the private space under the control. -/
def sig (ℓ : ℕ) : Bool × (P ⊕ K) × (Fin R × Option (Fin R)) →
    Bool × (P ⊕ K) × (Fin R × Option (Fin R))
  | (b, x, (n, o)) =>
    if hℓ : ℓ ≤ n.val then
      match b, x, o with
      | false, .inl p, some a =>
          if a.val = ℓ then (true, .inl p, (n, none)) else (false, .inl p, (n, some a))
      | true, .inl p, none => (false, .inl p, (n, some ⟨ℓ, lt_of_le_of_lt hℓ n.isLt⟩))
      | false, .inr k, none => (true, .inr k, (n, none))
      | true, .inr k, none => (false, .inr k, (n, none))
      | b', x', o' => (b', x', (n, o'))
    else (b, x, (n, o))

lemma sig_invol (ℓ : ℕ) : Function.Involutive (sig (P := P) (K := K) (R := R) ℓ) := by
  rintro ⟨b, x, n, o⟩
  by_cases hℓ : ℓ ≤ n.val
  · rcases b with _ | _ <;> rcases x with p | k <;> rcases o with _ | a
    all_goals simp [sig, hℓ]
    · by_cases ha : a.val = ℓ
      · simp [ha, sig, hℓ, Fin.ext_iff]
      · simp [ha, sig, hℓ]
  · simp [sig, hℓ]


/-- The per-selector action of the `ℓ`-th call. -/
def Bl (S : Op (P ⊕ K)) (ℓ : ℕ) (n : Fin R) : Op ((Fin (n.val + 1) × P) ⊕ K) :=
  if h : ℓ < n.val + 1 then Scall S ⟨ℓ, h⟩ else 1

lemma ctrlS_ne_zero {X C : Type} [DecidableEq X] [DecidableEq C] (S : Op X) (y z : Bool × X × C)
    (h : ctrlS C S y z ≠ 0) :
    (z.1 = true ∧ y.1 = true ∧ y.2.2 = z.2.2) ∨ (z.1 = false ∧ y = z) := by
  obtain ⟨b, x, c⟩ := y
  obtain ⟨b', x', c'⟩ := z
  simp only [ctrlS] at h
  split_ifs at h with h1 h2 h3 h4
  · left
    simp only at h1 h2 h3 ⊢
    exact ⟨h1 ▸ h2, h2, h3⟩
  · exact absurd rfl h
  · right
    simp only at h1 h2 h4 ⊢
    exact ⟨by cases b' <;> simp_all, Prod.ext h1 h4⟩
  · exact absurd rfl h
  · exact absurd rfl h

lemma ctrlS_false {X C : Type} [DecidableEq X] [DecidableEq C] (S : Op X) (y z : Bool × X × C)
    (hz : z.1 = false) : ctrlS C S y z = if y = z then 1 else 0 := by
  obtain ⟨b, x, c⟩ := y
  obtain ⟨b', x', c'⟩ := z
  simp only at hz
  subst hz
  cases b <;> simp [ctrlS]

lemma call_intertwine (S : Op (P ⊕ K)) (ℓ : ℕ) (n : Fin R) :
    ctrlS (Fin R × Option (Fin R)) S * fmat (sig ℓ ∘ emb n) =
      fmat (sig ℓ ∘ emb n) * Bl S ℓ n := by
  apply intertwine
  · exact (sig_invol ℓ).injective.comp (emb_injective n)
  · intro y t h
    rcases ctrlS_ne_zero S y _ h with ⟨h1, h2, h3⟩ | ⟨_, rfl⟩
    · have hA : ℓ ≤ n.val ∧ ((sig ℓ ∘ emb n) t).2.2 = (n, none) := by
        rcases t with ⟨a, p⟩ | k
        · by_cases hℓ : ℓ ≤ n.val
          · by_cases ha : a.val = ℓ
            · simp [Function.comp, emb, sig, hℓ, ha]
            · simp [Function.comp, emb, sig, hℓ, ha] at h1
          · simp [Function.comp, emb, sig, hℓ] at h1
        · by_cases hℓ : ℓ ≤ n.val
          · simp [Function.comp, emb, sig, hℓ]
          · simp [Function.comp, emb, sig, hℓ] at h1
      obtain ⟨b, x, c⟩ := y
      simp only at h2 h3
      subst h2
      rw [hA.2] at h3
      subst h3
      rcases x with p | k
      · exact ⟨.inl (⟨ℓ, by omega⟩, p), by simp [Function.comp, emb, sig, hA.1]⟩
      · exact ⟨.inr k, by simp [Function.comp, emb, sig, hA.1]⟩
    · exact ⟨t, rfl⟩
  · intro t' t
    by_cases hℓ : ℓ ≤ n.val
    · have hB : Bl S ℓ n = Scall S ⟨ℓ, by omega⟩ := by
        simp [Bl, show ℓ < n.val + 1 by omega]
      rw [hB]
      rcases t' with ⟨a', p'⟩ | k' <;> rcases t with ⟨a, p⟩ | k
      · by_cases ha' : a'.val = ℓ <;> by_cases ha : a.val = ℓ
        · simp [Function.comp, emb, sig, hℓ, ha, ha', ctrlS, Scall, Fin.ext_iff]
        · simp [Function.comp, emb, sig, hℓ, ha, ha', ctrlS, Scall, Fin.ext_iff]
        · simp [Function.comp, emb, sig, hℓ, ha, ha', ctrlS, Scall, Fin.ext_iff]
        · simp [Function.comp, emb, sig, hℓ, ha, ha', ctrlS, Scall, Fin.ext_iff]
          simp only [and_comm]
      · by_cases ha' : a'.val = ℓ
        · simp [Function.comp, emb, sig, hℓ, ha', ctrlS, Scall, Fin.ext_iff]
        · simp [Function.comp, emb, sig, hℓ, ha', ctrlS, Scall, Fin.ext_iff]
      · by_cases ha : a.val = ℓ
        · simp [Function.comp, emb, sig, hℓ, ha, ctrlS, Scall, Fin.ext_iff]
        · simp [Function.comp, emb, sig, hℓ, ha, ctrlS, Scall, Fin.ext_iff]
      · simp [Function.comp, emb, sig, hℓ, ctrlS, Scall]
    · have hB : Bl S ℓ n = 1 := by
        simp [Bl, show ¬ ℓ < n.val + 1 by omega]
      rw [hB]
      have hs : ∀ t, (sig ℓ ∘ emb n) t = emb (P := P) (K := K) n t := by
        intro t
        rcases t with ⟨a, p⟩ | k <;> simp [Function.comp, emb, sig, hℓ]
      rw [hs, hs]
      have he : (emb (P := P) (K := K) n t).1 = false := by
        rcases t with ⟨a, p⟩ | k <;> rfl
      rw [ctrlS_false S _ _ he]
      simp [(emb_injective (P := P) (K := K) n).eq_iff, Matrix.one_apply]

end Concrete

end W61L

namespace W61L

lemma sum_Icc_eq_fin {M : Type} [AddCommMonoid M] (R : ℕ) (g : ℕ → M) :
    ∑ N ∈ Finset.Icc 1 R, g N = ∑ n : Fin R, g (n.val + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun n => g (n + 1)), Finset.range_eq_Ico, Finset.sum_Ico_add']
  have : Finset.Icc 1 R = Finset.Ico (0 + 1) (R + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [this]

section Sums

variable {Y N : Type} [Fintype Y] [DecidableEq Y] [Fintype N] [DecidableEq N]
  {T : N → Type} [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]

lemma sum_ct_mul_sum {A B : Type} (E : ∀ n, Matrix Y (T n) ℂ)
    (hEE : ∀ n, (E n)ᴴ * E n = 1) (hEO : ∀ n m, n ≠ m → (E n)ᴴ * E m = 0)
    (u v : N → ℂ) (Ain : ∀ n, Matrix (T n) A ℂ) (Aout : ∀ n, Matrix (T n) B ℂ)
    (M : Matrix Y Y ℂ) (Mn : ∀ n, Matrix (T n) (T n) ℂ) (hM : ∀ n, M * E n = E n * Mn n) :
    (∑ n, u n • (E n * Aout n))ᴴ * M * (∑ n, v n • (E n * Ain n)) =
      ∑ n, (star (u n) * v n) • ((Aout n)ᴴ * Mn n * Ain n) := by
  have hA : M * (∑ n, v n • (E n * Ain n)) = ∑ n, v n • (E n * (Mn n * Ain n)) := by
    rw [Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, hM, Matrix.mul_assoc]
  have hB : (∑ n, u n • (E n * Aout n))ᴴ = ∑ n, star (u n) • ((Aout n)ᴴ * (E n)ᴴ) := by
    rw [Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul]
  rw [Matrix.mul_assoc, hA, hB, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro m _
  rw [Matrix.mul_sum, Finset.sum_eq_single m]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (E m)ᴴ, hEE, Matrix.one_mul]
  · intro b _ hb
    rw [Matrix.smul_mul, Matrix.mul_smul]
    have : (Aout m)ᴴ * (E m)ᴴ * (E b * (Mn b * Ain b)) = 0 := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (E m)ᴴ, hEO m b (Ne.symm hb), Matrix.zero_mul, Matrix.mul_zero]
    rw [this, smul_zero, smul_zero]
  · intro h; exact absurd (Finset.mem_univ m) h

end Sums

lemma ctrlS_eq {X C : Type} [Fintype X] [Fintype C] [DecidableEq X] [DecidableEq C]
    (S : Op X) :
    ctrlS C S = (Matrix.fromBlocks (1 : Matrix (X × C) (X × C) ℂ) 0 0 (S ⊗ₖ (1 : Matrix C C ℂ))).submatrix
      (Equiv.boolProdEquivSum (X × C)) (Equiv.boolProdEquivSum (X × C)) := by
  ext ⟨b, x, c⟩ ⟨b', x', c'⟩
  cases b <;> cases b' <;> simp [ctrlS, Equiv.boolProdEquivSum, Matrix.one_apply,
    Matrix.kroneckerMap_apply]

lemma ctrlS_unitary {X C : Type} [Fintype X] [Fintype C] [DecidableEq X] [DecidableEq C]
    (S : Op X) (hS : LindbladQueryOptimal.Simulation.unitary S) :
    LindbladQueryOptimal.Simulation.unitary (ctrlS C S) := by
  have hk1 : (S ⊗ₖ (1 : Matrix C C ℂ))ᴴ * (S ⊗ₖ (1 : Matrix C C ℂ)) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hS.1, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.one_kronecker_one]
  have hk2 : (S ⊗ₖ (1 : Matrix C C ℂ)) * (S ⊗ₖ (1 : Matrix C C ℂ))ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hS.2, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.one_kronecker_one]
  rw [ctrlS_eq]
  constructor
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply, hk1]
    simp [Matrix.fromBlocks_one]
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply, hk2]
    simp [Matrix.fromBlocks_one]

end W61L

namespace W61L

section Final

variable {P K ι : Type} [Fintype P] [Fintype K] [Fintype ι] [DecidableEq P] [DecidableEq K]
  [DecidableEq ι] {R : ℕ}

lemma jin_ct_jin (e0 : Matrix P ι ℂ) (he0 : IsIsometry e0) (M : ℕ) :
    (jin (K := K) (N := M + 1) e0)ᴴ * jin (K := K) (N := M + 1) e0 = 1 := by
  rw [← he0]
  ext y y'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type, jin, Fin.sum_univ_succ]
  simp

lemma jout_ct_jout (M : ℕ) :
    (jout (P := P) (K := K) (N := M + 1))ᴴ * jout (P := P) (K := K) (N := M + 1) = 1 := by
  ext y y'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type, jout, Fin.sum_univ_succ]
  by_cases h : y = y'
  · subst h; simp
  · simp [h, Ne.symm h, Matrix.one_apply]

/-- The canonical isometry for selector `n`. -/
def Em (n : Fin R) : Matrix (Bool × (P ⊕ K) × (Fin R × Option (Fin R)))
    ((Fin (n.val + 1) × P) ⊕ K) ℂ :=
  fmat (emb n)

lemma Em_EE (n : Fin R) : (Em (P := P) (K := K) n)ᴴ * Em (P := P) (K := K) n = 1 :=
  fmat_isometry _ (emb_injective n)

lemma Em_EO (n m : Fin R) (h : n ≠ m) : (Em (P := P) (K := K) n)ᴴ * Em (P := P) (K := K) m = 0 := by
  unfold Em
  rw [fmat_ct_fmat]
  ext t u
  have hne : emb (P := P) (K := K) n t ≠ emb (P := P) (K := K) m u := by
    intro h'
    have h2 := congrArg (fun y => y.2.2.1) h'
    rcases t with ⟨a, p⟩ | k <;> rcases u with ⟨a', p'⟩ | k' <;> simp [emb] at h2 <;> exact h h2
  simp [hne]

/-- The basis permutation of the `ℓ`-th call, as a matrix. -/
def Psi (ℓ : ℕ) : Matrix (Bool × (P ⊕ K) × (Fin R × Option (Fin R)))
    (Bool × (P ⊕ K) × (Fin R × Option (Fin R))) ℂ :=
  fmat (sig ℓ)

lemma Psi_unitary (ℓ : ℕ) :
    LindbladQueryOptimal.Simulation.unitary (Psi (P := P) (K := K) (R := R) ℓ) :=
  fmat_invol_unitary _ (sig_invol ℓ)

/-- The `ℓ`-th call in the canonical frame. -/
def Gc (S : Op (P ⊕ K)) (ℓ : ℕ) : Matrix (Bool × (P ⊕ K) × (Fin R × Option (Fin R)))
    (Bool × (P ⊕ K) × (Fin R × Option (Fin R))) ℂ :=
  (Psi ℓ)ᴴ * ctrlS (Fin R × Option (Fin R)) S * Psi ℓ

lemma Gc_E (S : Op (P ⊕ K)) (ℓ : ℕ) (n : Fin R) :
    Gc (R := R) S ℓ * Em (P := P) (K := K) n = Em (P := P) (K := K) n * Bl S ℓ n := by
  have h1 : Psi (P := P) (K := K) (R := R) ℓ * Em (P := P) (K := K) n =
      fmat (sig (P := P) (K := K) (R := R) ℓ ∘ emb (P := P) (K := K) n) := by
    unfold Psi Em; exact fmat_comp _ _
  have h2 : ctrlS (Fin R × Option (Fin R)) S *
      fmat (sig (P := P) (K := K) (R := R) ℓ ∘ emb (P := P) (K := K) n) =
      fmat (sig (P := P) (K := K) (R := R) ℓ ∘ emb (P := P) (K := K) n) * Bl S ℓ n :=
    call_intertwine (P := P) (K := K) S ℓ n
  unfold Gc
  calc (Psi (P := P) (K := K) (R := R) ℓ)ᴴ * ctrlS (Fin R × Option (Fin R)) S *
        Psi (P := P) (K := K) (R := R) ℓ * Em (P := P) (K := K) n
      = (Psi (P := P) (K := K) (R := R) ℓ)ᴴ * (ctrlS (Fin R × Option (Fin R)) S *
          (Psi (P := P) (K := K) (R := R) ℓ * Em (P := P) (K := K) n)) := by
        simp only [Matrix.mul_assoc]
    _ = (Psi (P := P) (K := K) (R := R) ℓ)ᴴ *
          (fmat (sig (P := P) (K := K) (R := R) ℓ ∘ emb (P := P) (K := K) n) * Bl S ℓ n) := by
        simp only [h1, h2]
    _ = ((Psi (P := P) (K := K) (R := R) ℓ)ᴴ * Psi (P := P) (K := K) (R := R) ℓ) *
          Em (P := P) (K := K) n * Bl S ℓ n := by
        rw [← h1]; simp only [Matrix.mul_assoc]
    _ = Em (P := P) (K := K) n * Bl S ℓ n := by
        rw [(Psi_unitary ℓ).1, Matrix.one_mul]

lemma Gc_unitary (S : Op (P ⊕ K)) (hS : LindbladQueryOptimal.Simulation.unitary S) (ℓ : ℕ) :
    LindbladQueryOptimal.Simulation.unitary (Gc (R := R) S ℓ) := by
  unfold Gc
  exact unitary_mul' _ _ (unitary_mul' _ _ (unitary_ct' _ (Psi_unitary ℓ)) (ctrlS_unitary S hS))
    (Psi_unitary ℓ)

/-- The coherent preparation `Σ_n |n⟩⟨n| ⊗ ((F_{n+1} ⊗ I) ⊕ I)` (extended by the identity). -/
def Ft (F : ∀ N : ℕ, Op (Fin N)) : Matrix (Bool × (P ⊕ K) × (Fin R × Option (Fin R)))
    (Bool × (P ⊕ K) × (Fin R × Option (Fin R))) ℂ :=
  lift (fun n : Fin R => Em (P := P) (K := K) n) (fun n => Fhat (P := P) (K := K) (F (n.val + 1)))

variable (F : ∀ N : ℕ, Op (Fin N)) (hF : ∀ N : ℕ, 1 ≤ N → IsUniformPrep (F N))

include hF in
lemma Fhat_unitary_n (n : Fin R) :
    LindbladQueryOptimal.Simulation.unitary (Fhat (P := P) (K := K) (F (n.val + 1))) :=
  Fhat_unitary _ (hF (n.val + 1) (by omega)).1

include hF in
lemma Ft_unitary : LindbladQueryOptimal.Simulation.unitary (Ft (P := P) (K := K) (R := R) F) :=
  lift_unitary _ Em_EE Em_EO _ (Fhat_unitary_n F hF)

lemma Ft_E (n : Fin R) : Ft (P := P) (K := K) (R := R) F * Em (P := P) (K := K) n =
    Em (P := P) (K := K) n * Fhat (P := P) (K := K) (F (n.val + 1)) :=
  lift_mul_E _ Em_EE Em_EO _ n

include hF in
lemma Ft_ct_E (n : Fin R) :
    (Ft (P := P) (K := K) (R := R) F)ᴴ * Em (P := P) (K := K) n =
      Em (P := P) (K := K) n * (Fhat (P := P) (K := K) (F (n.val + 1)))ᴴ :=
  lift_ct_mul_E _ Em_EE Em_EO _ (Fhat_unitary_n F hF) n

/-- The factors `A_0, …, A_R` of the circuit. -/
def Bc (i : ℕ) : Matrix (Bool × (P ⊕ K) × (Fin R × Option (Fin R)))
    (Bool × (P ⊕ K) × (Fin R × Option (Fin R))) ℂ :=
  if i = 0 then Psi 0 * Ft F else if i < R then Psi i * (Psi (i - 1))ᴴ
  else (Ft F)ᴴ * (Psi (i - 1))ᴴ

include hF in
lemma Bc_unitary (i : ℕ) :
    LindbladQueryOptimal.Simulation.unitary (Bc (P := P) (K := K) (R := R) F i) := by
  unfold Bc
  split_ifs
  · exact unitary_mul' _ _ (Psi_unitary 0) (Ft_unitary F hF)
  · exact unitary_mul' _ _ (Psi_unitary i) (unitary_ct' _ (Psi_unitary _))
  · exact unitary_mul' _ _ (unitary_ct' _ (Ft_unitary F hF)) (unitary_ct' _ (Psi_unitary _))

/-- The LCU circuit. -/
def circ : SCircuit (P ⊕ K) (Fin R × Option (Fin R)) :=
  ⟨R, fun i => Bc (P := P) (K := K) (R := R) F i.val⟩

lemma circ_eval (S : Op (P ⊕ K)) (hR : 1 ≤ R) :
    (circ (P := P) (K := K) (R := R) F).eval S =
      (Ft (P := P) (K := K) (R := R) F)ᴴ *
        (List.ofFn fun ℓ : Fin R => Gc (P := P) (K := K) (R := R) S ℓ.val).reverse.prod *
        Ft (P := P) (K := K) (R := R) F := by
  unfold SCircuit.eval circ
  simp only [Fin.val_succ, Fin.val_zero]
  exact telescope _ _ _ _ _ R (by simp [Bc]) (fun i hi1 hi2 => by simp [Bc, hi2, show i ≠ 0 by omega])
    (by simp [Bc, show R ≠ 0 by omega]) hR

lemma Bl_trunc (S : Op (P ⊕ K)) (n : Fin R) (ℓ : ℕ) (h : n.val + 1 ≤ ℓ) : Bl S ℓ n = 1 := by
  simp [Bl, show ¬ ℓ < n.val + 1 by omega]

lemma Bl_prod (S : Op (P ⊕ K)) (n : Fin R) :
    (List.ofFn fun ℓ : Fin (n.val + 1) => Bl S ℓ.val n).reverse.prod =
      ((List.finRange (n.val + 1)).map (Scall S)).reverse.prod := by
  rw [List.ofFn_eq_map]
  congr 2
  apply List.map_congr_left
  intro ℓ _
  simp [Bl, ℓ.isLt]

include hF in
lemma eval_E (S : Op (P ⊕ K)) (hR : 1 ≤ R) (n : Fin R) :
    (circ (P := P) (K := K) (R := R) F).eval S * Em (P := P) (K := K) n =
      Em (P := P) (K := K) n * reuseU S (F (n.val + 1)) := by
  rw [circ_eval F S hR]
  have hprod := prod_intertwine (fun ℓ => Gc (P := P) (K := K) (R := R) S ℓ) (fun ℓ => Bl S ℓ n)
    (Em (P := P) (K := K) n) (fun ℓ => Gc_E S ℓ n) R
  have htr := prod_trunc (fun ℓ => Bl S ℓ n) (n.val + 1) (fun ℓ hℓ => Bl_trunc S n ℓ hℓ) R
    (by omega)
  have hFE : Ft (P := P) (K := K) (R := R) F * Em (P := P) (K := K) n =
      Em (P := P) (K := K) n * Fhat (P := P) (K := K) (F (n.val + 1)) := Ft_E (P := P) (K := K) F n
  have hFcE : (Ft (P := P) (K := K) (R := R) F)ᴴ * Em (P := P) (K := K) n =
      Em (P := P) (K := K) n * (Fhat (P := P) (K := K) (F (n.val + 1)))ᴴ :=
    Ft_ct_E (P := P) (K := K) F hF n
  have hBp := Bl_prod S n
  unfold reuseU
  have hprod' : ∀ (Z : Matrix ((Fin (n.val + 1) × P) ⊕ K) ((Fin (n.val + 1) × P) ⊕ K) ℂ),
      (List.ofFn fun ℓ : Fin R => Gc (P := P) (K := K) (R := R) S ℓ.val).reverse.prod *
        (Em (P := P) (K := K) n * Z) =
      Em (P := P) (K := K) n * ((List.ofFn fun ℓ : Fin R => Bl S ℓ.val n).reverse.prod * Z) := by
    intro Z; rw [← Matrix.mul_assoc _ (Em (P := P) (K := K) n), hprod, Matrix.mul_assoc]
  have hFcE' : ∀ (Z : Matrix ((Fin (n.val + 1) × P) ⊕ K) ((Fin (n.val + 1) × P) ⊕ K) ℂ),
      (Ft (P := P) (K := K) (R := R) F)ᴴ * (Em (P := P) (K := K) n * Z) =
      Em (P := P) (K := K) n * ((Fhat (P := P) (K := K) (F (n.val + 1)))ᴴ * Z) := by
    intro Z; rw [← Matrix.mul_assoc (Ft (P := P) (K := K) (R := R) F)ᴴ, hFcE, Matrix.mul_assoc]
  simp only [Matrix.mul_assoc]
  simp only [hFE, hprod', hFcE', htr, hBp]

end Final

end W61L

namespace W61L

section Final2

variable {P K ι : Type} [Fintype P] [Fintype K] [Fintype ι] [DecidableEq P] [DecidableEq K]
  [DecidableEq ι] {R : ℕ}

/-- Input coefficient `√(|λ_N|/Λ)`. -/
noncomputable def aco (lam : ℕ → ℝ) (Λ : ℝ) (N : ℕ) : ℝ := Real.sqrt (|lam N| / Λ)

/-- Output coefficient `sgn(λ_N) √(|λ_N|/Λ)`. -/
noncomputable def bco (lam : ℕ → ℝ) (Λ : ℝ) (N : ℕ) : ℝ :=
  (SignType.sign (lam N) : ℝ) * Real.sqrt (|lam N| / Λ)

/-- Input isometry: `ψ ↦ Σ_n √(|λ_{n+1}|/Λ) |n⟩ ⊗ ȷ_in ψ`. -/
noncomputable def iin (e0 : Matrix P ι ℂ) (lam : ℕ → ℝ) (Λ : ℝ) :
    Matrix (Bool × (P ⊕ K) × (Fin R × Option (Fin R))) ι ℂ :=
  ∑ n : Fin R, ((aco lam Λ (n.val + 1) : ℝ) : ℂ) •
    (Em (P := P) (K := K) n * jin (K := K) (N := n.val + 1) e0)

/-- Output isometry: `φ ↦ Σ_n sgn(λ_{n+1}) √(|λ_{n+1}|/Λ) |n⟩ ⊗ ȷ_out φ`. -/
noncomputable def iout (lam : ℕ → ℝ) (Λ : ℝ) :
    Matrix (Bool × (P ⊕ K) × (Fin R × Option (Fin R))) P ℂ :=
  ∑ n : Fin R, ((bco lam Λ (n.val + 1) : ℝ) : ℂ) •
    (Em (P := P) (K := K) n * jout (P := P) (K := K) (N := n.val + 1))

lemma coef_a2 (lam : ℕ → ℝ) (Λ : ℝ) (hΛ : 0 < Λ) (N : ℕ) :
    aco lam Λ N * aco lam Λ N = |lam N| / Λ := by
  unfold aco
  rw [← sq]
  exact Real.sq_sqrt (div_nonneg (abs_nonneg _) hΛ.le)

lemma coef_ba (lam : ℕ → ℝ) (Λ : ℝ) (hΛ : 0 < Λ) (N : ℕ) :
    bco lam Λ N * aco lam Λ N = lam N / Λ := by
  have h := coef_a2 lam Λ hΛ N
  unfold aco at h
  unfold bco aco
  rw [mul_assoc, h, ← mul_div_assoc, sign_mul_abs]

lemma coef_b2 (lam : ℕ → ℝ) (Λ : ℝ) (hΛ : 0 < Λ) (N : ℕ) :
    bco lam Λ N * bco lam Λ N = |lam N| / Λ := by
  have h := coef_a2 lam Λ hΛ N
  unfold aco at h
  unfold bco
  have : (SignType.sign (lam N) : ℝ) * Real.sqrt (|lam N| / Λ) *
      ((SignType.sign (lam N) : ℝ) * Real.sqrt (|lam N| / Λ)) =
      ((SignType.sign (lam N) : ℝ) * (SignType.sign (lam N) : ℝ)) *
        (Real.sqrt (|lam N| / Λ) * Real.sqrt (|lam N| / Λ)) := by ring
  rw [this, h]
  rcases lt_trichotomy (lam N) 0 with h1 | h1 | h1
  · simp [sign_neg h1]
  · simp [h1]
  · simp [sign_pos h1]

lemma sum_coef (lam : ℕ → ℝ) (hΛ : 0 < ∑ N ∈ Finset.Icc 1 R, |lam N|) :
    ∑ n : Fin R, |lam (n.val + 1)| / (∑ N ∈ Finset.Icc 1 R, |lam N|) = 1 := by
  rw [← Finset.sum_div, ← sum_Icc_eq_fin R (fun N => |lam N|), div_self hΛ.ne']

lemma iin_iso (e0 : Matrix P ι ℂ) (he0 : IsIsometry e0) (lam : ℕ → ℝ)
    (hΛ : 0 < ∑ N ∈ Finset.Icc 1 R, |lam N|) :
    IsIsometry (iin (K := K) (R := R) e0 lam (∑ N ∈ Finset.Icc 1 R, |lam N|)) := by
  set Λ := ∑ N ∈ Finset.Icc 1 R, |lam N| with hΛdef
  unfold IsIsometry
  have h := sum_ct_mul_sum (fun n : Fin R => Em (P := P) (K := K) n) Em_EE Em_EO
    (fun n => ((aco lam Λ (n.val + 1) : ℝ) : ℂ)) (fun n => ((aco lam Λ (n.val + 1) : ℝ) : ℂ))
    (fun n => jin (K := K) (N := n.val + 1) e0) (fun n => jin (K := K) (N := n.val + 1) e0)
    1 (fun _ => 1) (fun n => by rw [Matrix.one_mul, Matrix.mul_one])
  rw [Matrix.mul_one] at h
  unfold iin
  rw [h]
  simp only [Matrix.mul_one, jin_ct_jin e0 he0]
  rw [← Finset.sum_smul]
  have hs : ∑ n : Fin R, star ((aco lam Λ (n.val + 1) : ℝ) : ℂ) * ((aco lam Λ (n.val + 1) : ℝ) : ℂ)
      = 1 := by
    have : ∀ n : Fin R, star ((aco lam Λ (n.val + 1) : ℝ) : ℂ) * ((aco lam Λ (n.val + 1) : ℝ) : ℂ)
        = ((|lam (n.val + 1)| / Λ : ℝ) : ℂ) := by
      intro n
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, coef_a2 lam Λ hΛ]
    simp only [this]
    rw [← Complex.ofReal_sum, sum_coef lam hΛ, Complex.ofReal_one]
  rw [hs, one_smul]

lemma iout_iso (lam : ℕ → ℝ) (hΛ : 0 < ∑ N ∈ Finset.Icc 1 R, |lam N|) :
    IsIsometry (iout (P := P) (K := K) (R := R) lam (∑ N ∈ Finset.Icc 1 R, |lam N|)) := by
  set Λ := ∑ N ∈ Finset.Icc 1 R, |lam N| with hΛdef
  unfold IsIsometry
  have h := sum_ct_mul_sum (fun n : Fin R => Em (P := P) (K := K) n) Em_EE Em_EO
    (fun n => ((bco lam Λ (n.val + 1) : ℝ) : ℂ)) (fun n => ((bco lam Λ (n.val + 1) : ℝ) : ℂ))
    (fun n => jout (P := P) (K := K) (N := n.val + 1))
    (fun n => jout (P := P) (K := K) (N := n.val + 1))
    1 (fun _ => 1) (fun n => by rw [Matrix.one_mul, Matrix.mul_one])
  rw [Matrix.mul_one] at h
  unfold iout
  rw [h]
  simp only [Matrix.mul_one, jout_ct_jout]
  rw [← Finset.sum_smul]
  have hs : ∑ n : Fin R, star ((bco lam Λ (n.val + 1) : ℝ) : ℂ) * ((bco lam Λ (n.val + 1) : ℝ) : ℂ)
      = 1 := by
    have : ∀ n : Fin R, star ((bco lam Λ (n.val + 1) : ℝ) : ℂ) * ((bco lam Λ (n.val + 1) : ℝ) : ℂ)
        = ((|lam (n.val + 1)| / Λ : ℝ) : ℂ) := by
      intro n
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, coef_b2 lam Λ hΛ]
    simp only [this]
    rw [← Complex.ofReal_sum, sum_coef lam hΛ, Complex.ofReal_one]
  rw [hs, one_smul]

end Final2

end W61L

namespace W61L

section Final3

variable {P K ι : Type} [Fintype P] [Fintype K] [Fintype ι] [DecidableEq P] [DecidableEq K]
  [DecidableEq ι] {R : ℕ}

lemma main_identity (e0 : Matrix P ι ℂ) (F : ∀ N : ℕ, Op (Fin N))
    (hF : ∀ N : ℕ, 1 ≤ N → IsUniformPrep (F N)) (hR : 1 ≤ R) (lam : ℕ → ℝ)
    (hΛ : 0 < ∑ N ∈ Finset.Icc 1 R, |lam N|) (S : Op (P ⊕ K)) :
    (iout (P := P) (K := K) (R := R) lam (∑ N ∈ Finset.Icc 1 R, |lam N|))ᴴ *
        (circ (P := P) (K := K) (R := R) F).eval S *
        iin (K := K) (R := R) e0 lam (∑ N ∈ Finset.Icc 1 R, |lam N|) =
      (((∑ N ∈ Finset.Icc 1 R, |lam N| : ℝ) : ℂ)⁻¹) •
        (∑ N ∈ Finset.Icc 1 R, ((lam N : ℝ) : ℂ) • reuseP S e0 (F N)) := by
  set Λ := ∑ N ∈ Finset.Icc 1 R, |lam N| with hΛdef
  have h := sum_ct_mul_sum (fun n : Fin R => Em (P := P) (K := K) n) Em_EE Em_EO
    (fun n => ((bco lam Λ (n.val + 1) : ℝ) : ℂ)) (fun n => ((aco lam Λ (n.val + 1) : ℝ) : ℂ))
    (fun n => jin (K := K) (N := n.val + 1) e0)
    (fun n => jout (P := P) (K := K) (N := n.val + 1))
    ((circ (P := P) (K := K) (R := R) F).eval S) (fun n => reuseU S (F (n.val + 1)))
    (fun n => eval_E F hF S hR n)
  unfold iout iin
  rw [h, sum_Icc_eq_fin R (fun N => ((lam N : ℝ) : ℂ) • reuseP S e0 (F N)), Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [smul_smul]
  have hc : star ((bco lam Λ (n.val + 1) : ℝ) : ℂ) * ((aco lam Λ (n.val + 1) : ℝ) : ℂ) =
      ((Λ : ℝ) : ℂ)⁻¹ * ((lam (n.val + 1) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, coef_ba lam Λ hΛ]
    push_cast; ring
  rw [hc]
  congr 1
  unfold reuseP
  simp only [Matrix.mul_assoc]

lemma eval_unitary (F : ∀ N : ℕ, Op (Fin N)) (hF : ∀ N : ℕ, 1 ≤ N → IsUniformPrep (F N))
    (hR : 1 ≤ R) (S : Op (P ⊕ K)) (hS : LindbladQueryOptimal.Simulation.unitary S) :
    LindbladQueryOptimal.Simulation.unitary ((circ (P := P) (K := K) (R := R) F).eval S) := by
  rw [circ_eval F S hR]
  refine unitary_mul' _ _ (unitary_mul' _ _ (unitary_ct' _ (Ft_unitary F hF)) ?_) (Ft_unitary F hF)
  apply unitary_list_prod'
  intro U hU
  rw [List.mem_reverse, List.mem_ofFn] at hU
  obtain ⟨i, rfl⟩ := hU
  exact Gc_unitary S hS _

end Final3

end W61L

theorem solution {P K ι : Type} [Fintype P] [Fintype K] [Fintype ι] [DecidableEq P]
    [DecidableEq K] [DecidableEq ι] (e0 : Matrix P ι ℂ) (he0 : IsIsometry e0)
    (F : ∀ N : ℕ, Op (Fin N)) (hF : ∀ N : ℕ, 1 ≤ N → IsUniformPrep (F N)) (R : ℕ) (hR : 1 ≤ R)
    (lam : ℕ → ℝ) (hΛ : 0 < ∑ N ∈ Finset.Icc 1 R, |lam N|) :
    ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (c : SCircuit (P ⊕ K) C)
      (ιin : Matrix (Bool × (P ⊕ K) × C) ι ℂ) (ιout : Matrix (Bool × (P ⊕ K) × C) P ℂ),
      c.calls ≤ R ∧ c.IsUnitaryCircuit ∧
      ∀ S : Op (P ⊕ K), unitary S →
        IsProjUnitaryEnc (c.eval S) ιin ιout (∑ N ∈ Finset.Icc 1 R, |lam N|)
          (∑ N ∈ Finset.Icc 1 R, ((lam N : ℝ) : ℂ) • reuseP S e0 (F N)) := by
  refine ⟨Fin R × Option (Fin R), inferInstance, inferInstance,
    W61L.circ (P := P) (K := K) (R := R) F,
    W61L.iin (K := K) (R := R) e0 lam (∑ N ∈ Finset.Icc 1 R, |lam N|),
    W61L.iout (P := P) (K := K) (R := R) lam (∑ N ∈ Finset.Icc 1 R, |lam N|), le_refl R,
    fun i => W61L.Bc_unitary F hF i.val, fun S hS => ⟨W61L.eval_unitary F hF hR S hS,
      W61L.iin_iso e0 he0 lam hΛ, W61L.iout_iso lam hΛ, W61L.main_identity e0 F hF hR lam hΛ S⟩⟩
