-- Prove2me | solution 1 for UncloneableBit.lemma_15
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:24:13.97316+00:00
-- url     : https://prove2.me/submissions/ee920df3-6a93-4f0f-ab92-91bd0b1df77c

import Mathlib
import Definitions.hex_bf.hex_90.Def_UncloneableBit_Quantum

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MeasureTheory QAdvFew.PoQOracle.Supplement

open UncloneableBit
namespace L15

variable {k n : ℕ} {B' C : Type} [Fintype B'] [DecidableEq B'] [Fintype C] [DecidableEq C]

def restr {n : ℕ} {α : Type} (i : Fin n) (bs : Fin n → α) : {j : Fin n // j ≠ i} → α :=
  fun j => bs j.1

/-- `(A ⊗ (1 ⊗ C')) v` evaluated. -/
lemma kron_mulVec (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ) (C' : Matrix C C ℂ)
    (v : (Fin 2 × Fin k) × ((Fin n → Fin 2 × Fin k) × B') × C → ℂ)
    (a : Fin 2 × Fin k) (s : (Fin n → Fin 2 × Fin k) × B') (c : C) :
    ((A ⊗ₖ ((1 : Matrix ((Fin n → Fin 2 × Fin k) × B') ((Fin n → Fin 2 × Fin k) × B') ℂ) ⊗ₖ C'))
      *ᵥ v) (a, s, c) = ∑ a', A a a' * ∑ c', C' c c' * v (a', s, c') := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply]
  rw [Fintype.sum_prod_type (f := fun x : (Fin 2 × Fin k) × ((Fin n → Fin 2 × Fin k) × B') × C =>
    A (a, s, c).1 x.1 * ((1 : Matrix ((Fin n → Fin 2 × Fin k) × B') ((Fin n → Fin 2 × Fin k) × B') ℂ)
      (a, s, c).2.1 x.2.1 * C' (a, s, c).2.2 x.2.2) * v x)]
  apply Finset.sum_congr rfl
  intro a' _
  rw [Fintype.sum_prod_type (f := fun y : ((Fin n → Fin 2 × Fin k) × B') × C =>
    A (a, s, c).1 (a', y).1 * ((1 : Matrix ((Fin n → Fin 2 × Fin k) × B') ((Fin n → Fin 2 × Fin k) × B') ℂ)
      (a, s, c).2.1 (a', y).2.1 * C' (a, s, c).2.2 (a', y).2.2) * v (a', y))]
  rw [Finset.sum_eq_single s]
  · simp only [Matrix.one_apply_eq, one_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c' _
    ring
  · intro s' _ hs'
    apply Finset.sum_eq_zero
    intro c' _
    simp [Matrix.one_apply_ne (Ne.symm hs')]
  · intro h
    exact absurd (Finset.mem_univ _) h


/-- The vectors `|ϕ⁺⟩_{AB_i} ⊗ |ψ_i⟩`. -/
noncomputable def vv (ψs : (i : Fin n) → ({j : Fin n // j ≠ i} → Fin 2 × Fin k) × B' × C → ℂ)
    (i : Fin n) : (Fin 2 × Fin k) × ((Fin n → Fin 2 × Fin k) × B') × C → ℂ :=
  fun ω => phiPlus (Fin 2 × Fin k) (ω.1, ω.2.1.1 i) * ψs i (restr i ω.2.1.1, ω.2.1.2, ω.2.2)

noncomputable def cst (k : ℕ) : ℂ :=
  (((Real.sqrt (Fintype.card (Fin 2 × Fin k) : ℝ))⁻¹ : ℝ) : ℂ)

lemma phi_eq (a x : Fin 2 × Fin k) :
    phiPlus (Fin 2 × Fin k) (a, x) = if a = x then cst k else 0 := by
  simp only [phiPlus, cst]

lemma star_cst_mul (k : ℕ) (hk : 1 ≤ k) : star (cst k) * cst k = ((1 / ((2 * k : ℕ) : ℝ) : ℝ) : ℂ) := by
  have hkpos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by
    have : 0 < 2 * k := by omega
    exact_mod_cast this
  have hcard : (Fintype.card (Fin 2 × Fin k) : ℝ) = ((2 * k : ℕ) : ℝ) := by simp
  rw [cst, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  congr 1
  rw [hcard, ← mul_inv, Real.mul_self_sqrt hkpos.le, one_div]

lemma form_vv (ψs : (i : Fin n) → ({j : Fin n // j ≠ i} → Fin 2 × Fin k) × B' × C → ℂ)
    (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ) (C' : Matrix C C ℂ) (i j : Fin n) :
    star (vv ψs i) ⬝ᵥ ((A ⊗ₖ ((1 : Matrix ((Fin n → Fin 2 × Fin k) × B')
      ((Fin n → Fin 2 × Fin k) × B') ℂ) ⊗ₖ C')) *ᵥ vv ψs j) =
    star (cst k) * cst k * ∑ bs : Fin n → Fin 2 × Fin k, A (bs i) (bs j) *
      ∑ b' : B', ∑ c : C, star (ψs i (restr i bs, b', c)) *
        ∑ c' : C, C' c c' * ψs j (restr j bs, b', c') := by
  have h1 : ∀ (a : Fin 2 × Fin k) (s : (Fin n → Fin 2 × Fin k) × B') (c : C),
      ((A ⊗ₖ ((1 : Matrix ((Fin n → Fin 2 × Fin k) × B') ((Fin n → Fin 2 × Fin k) × B') ℂ) ⊗ₖ C'))
        *ᵥ vv ψs j) (a, s, c) =
      A a (s.1 j) * cst k * ∑ c' : C, C' c c' * ψs j (restr j s.1, s.2, c') := by
    intro a s c
    rw [kron_mulVec]
    rw [Finset.sum_eq_single (s.1 j)]
    · simp only [vv, phi_eq, if_true, ite_true, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c' _
      ring
    · intro a' _ ha'
      simp [vv, phi_eq, ha']
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [dotProduct]
  rw [Fintype.sum_prod_type (f := fun x : (Fin 2 × Fin k) × ((Fin n → Fin 2 × Fin k) × B') × C =>
    star (vv ψs i) x * ((A ⊗ₖ ((1 : Matrix ((Fin n → Fin 2 × Fin k) × B')
      ((Fin n → Fin 2 × Fin k) × B') ℂ) ⊗ₖ C')) *ᵥ vv ψs j) x)]
  simp only [h1]
  rw [Finset.sum_comm]
  rw [Fintype.sum_prod_type (f := fun x : ((Fin n → Fin 2 × Fin k) × B') × C =>
    ∑ a : Fin 2 × Fin k, star (vv ψs i) (a, x) *
      (A a (x.1.1 j) * cst k * ∑ c' : C, C' x.2 c' * ψs j (restr j x.1.1, x.1.2, c')))]
  rw [Fintype.sum_prod_type (f := fun s : (Fin n → Fin 2 × Fin k) × B' =>
    ∑ c : C, ∑ a : Fin 2 × Fin k, star (vv ψs i) (a, s, c) *
      (A a (s.1 j) * cst k * ∑ c' : C, C' c c' * ψs j (restr j s.1, s.2, c')))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro bs _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b' _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_eq_single (bs i)]
  · simp only [vv, Pi.star_apply, phi_eq, if_true, ite_true, star_mul']
    ring
  · intro a _ ha
    simp [vv, phi_eq, ha]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma sum_split_at {β : Type} [AddCommMonoid β] (i : Fin n)
    (G : (Fin 2 × Fin k) → ({l : Fin n // l ≠ i} → Fin 2 × Fin k) → β) :
    ∑ bs : Fin n → Fin 2 × Fin k, G (bs i) (restr i bs) = ∑ a, ∑ x, G a x := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.funSplitAt i (Fin 2 × Fin k)) _ _ (fun bs => rfl)

lemma sum_restr_le (i j : Fin n) (hij : i ≠ j) (P : (Fin 2 × Fin k) → Prop) [DecidablePred P]
    (F : ({l : Fin n // l ≠ i} → Fin 2 × Fin k) → ℝ) (hF : ∀ x, 0 ≤ F x) :
    ∑ bs : Fin n → Fin 2 × Fin k, (if bs i = bs j ∧ P (bs i) then F (restr i bs) else 0) ≤
      ∑ x, F x := by
  classical
  rw [← Finset.sum_filter]
  set S := Finset.univ.filter (fun bs : Fin n → Fin 2 × Fin k => bs i = bs j ∧ P (bs i)) with hS
  have hinj : Set.InjOn (restr i) (S : Set (Fin n → Fin 2 × Fin k)) := by
    intro bs1 h1 bs2 h2 heq
    rw [hS, Finset.coe_filter] at h1 h2
    funext l
    by_cases hl : l = i
    · subst hl
      have e := congrFun heq ⟨j, Ne.symm hij⟩
      simp only [restr] at e
      rw [h1.2.1, h2.2.1, e]
    · exact congrFun heq ⟨l, hl⟩
  rw [← Finset.sum_image hinj]
  exact Finset.sum_le_univ_sum_of_nonneg hF

lemma unit_sum (i : Fin n) (ψ : ({l : Fin n // l ≠ i} → Fin 2 × Fin k) × B' × C → ℂ)
    (h : IsUnitVec ψ) :
    ∑ x, ∑ b', ∑ c, ‖ψ (x, b', c)‖ ^ 2 = 1 := by
  unfold IsUnitVec at h
  rw [← h, Fintype.sum_prod_type (f := fun y : ({l : Fin n // l ≠ i} → Fin 2 × Fin k) × B' × C =>
    ‖ψ y‖ ^ 2)]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type (f := fun y : B' × C => ‖ψ (x, y)‖ ^ 2)]

/-- The basic overlap bound for `i ≠ j`. -/
lemma overlap_bound (ψs : (i : Fin n) → ({j : Fin n // j ≠ i} → Fin 2 × Fin k) × B' × C → ℂ)
    (hψs : ∀ i, IsUnitVec (ψs i)) (C' : Matrix C C ℂ)
    (hC' : ∀ w : C → ℂ, ∑ c, ‖(C' *ᵥ w) c‖ ^ 2 ≤ ∑ c, ‖w c‖ ^ 2)
    (i j : Fin n) (hij : i ≠ j) (P : (Fin 2 × Fin k) → Prop) [DecidablePred P] :
    ‖∑ bs : Fin n → Fin 2 × Fin k, (if bs i = bs j ∧ P (bs i) then (1 : ℂ) else 0) *
      ∑ b' : B', ∑ c : C, star (ψs i (restr i bs, b', c)) *
        ∑ c' : C, C' c c' * ψs j (restr j bs, b', c')‖ ≤ 1 := by
  classical
  set ind : (Fin n → Fin 2 × Fin k) → ℝ := fun bs => if bs i = bs j ∧ P (bs i) then 1 else 0
    with hind
  have hind01 : ∀ bs, ind bs * ind bs = ind bs := by
    intro bs
    simp only [hind]
    split_ifs <;> norm_num
  have hind0 : ∀ bs, 0 ≤ ind bs := by
    intro bs
    simp only [hind]
    split_ifs <;> norm_num
  set w : (Fin n → Fin 2 × Fin k) → B' → C → ℂ := fun bs b' c =>
    (C' *ᵥ (fun c' => ψs j (restr j bs, b', c'))) c with hw
  set f1 : (Fin n → Fin 2 × Fin k) × B' × C → ℝ := fun p =>
    ind p.1 * ‖ψs i (restr i p.1, p.2.1, p.2.2)‖ with hf1
  set f2 : (Fin n → Fin 2 × Fin k) × B' × C → ℝ := fun p => ind p.1 * ‖w p.1 p.2.1 p.2.2‖ with hf2
  have hflat : ∀ g : (Fin n → Fin 2 × Fin k) × B' × C → ℝ,
      ∑ p, g p = ∑ bs, ∑ b', ∑ c, g (bs, b', c) := by
    intro g
    rw [Fintype.sum_prod_type (f := g)]
    apply Finset.sum_congr rfl
    intro bs _
    rw [Fintype.sum_prod_type (f := fun y : B' × C => g (bs, y))]
  -- step 1: triangle inequality
  have step1 : ‖∑ bs : Fin n → Fin 2 × Fin k, (if bs i = bs j ∧ P (bs i) then (1 : ℂ) else 0) *
      ∑ b' : B', ∑ c : C, star (ψs i (restr i bs, b', c)) *
        ∑ c' : C, C' c c' * ψs j (restr j bs, b', c')‖ ≤ ∑ p, f1 p * f2 p := by
    rw [hflat]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun bs _ => ?_)
    rw [norm_mul]
    have hn : ‖(if bs i = bs j ∧ P (bs i) then (1 : ℂ) else 0)‖ = ind bs := by
      simp only [hind]
      split_ifs <;> simp
    rw [hn]
    have hW : ‖∑ b' : B', ∑ c : C, star (ψs i (restr i bs, b', c)) *
        ∑ c' : C, C' c c' * ψs j (restr j bs, b', c')‖ ≤
        ∑ b', ∑ c, ‖ψs i (restr i bs, b', c)‖ * ‖w bs b' c‖ := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun b' _ => ?_)
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun c _ => ?_)
      rw [norm_mul, norm_star]
      apply le_of_eq
      congr 2
    calc ind bs * ‖∑ b' : B', ∑ c : C, star (ψs i (restr i bs, b', c)) *
          ∑ c' : C, C' c c' * ψs j (restr j bs, b', c')‖
        ≤ ind bs * ∑ b', ∑ c, ‖ψs i (restr i bs, b', c)‖ * ‖w bs b' c‖ :=
          mul_le_mul_of_nonneg_left hW (hind0 bs)
      _ = ∑ b', ∑ c, f1 (bs, b', c) * f2 (bs, b', c) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b' _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro c _
          simp only [hf1, hf2]
          calc ind bs * (‖ψs i (restr i bs, b', c)‖ * ‖w bs b' c‖)
              = (ind bs * ind bs) * (‖ψs i (restr i bs, b', c)‖ * ‖w bs b' c‖) := by
                rw [hind01]
            _ = _ := by ring
  -- step 2: the two square sums
  have hs1 : ∑ p, f1 p ^ 2 ≤ 1 := by
    rw [hflat]
    have := sum_restr_le i j hij P (fun x => ∑ b', ∑ c, ‖ψs i (x, b', c)‖ ^ 2)
      (fun x => by positivity)
    rw [unit_sum i (ψs i) (hψs i)] at this
    refine le_trans (le_of_eq ?_) this
    apply Finset.sum_congr rfl
    intro bs _
    simp only [hf1, hind]
    split_ifs with h
    · simp
    · simp
  have hs2 : ∑ p, f2 p ^ 2 ≤ 1 := by
    rw [hflat]
    have := sum_restr_le j i (Ne.symm hij) P (fun x => ∑ b', ∑ c, ‖ψs j (x, b', c)‖ ^ 2)
      (fun x => by positivity)
    rw [unit_sum j (ψs j) (hψs j)] at this
    refine le_trans ?_ this
    apply Finset.sum_le_sum
    intro bs _
    simp only [hf2, hind]
    by_cases h : bs i = bs j ∧ P (bs i)
    · have h' : bs j = bs i ∧ P (bs j) := ⟨h.1.symm, h.1 ▸ h.2⟩
      simp only [if_pos h, if_pos h', one_mul]
      apply Finset.sum_le_sum
      intro b' _
      exact hC' (fun c' => ψs j (restr j bs, b', c'))
    · have h' : ¬ (bs j = bs i ∧ P (bs j)) := fun h' => h ⟨h'.1.symm, h'.1 ▸ h'.2⟩
      simp only [if_neg h, if_neg h']
      simp
  -- step 3: Cauchy–Schwarz
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f1 f2
  have hnn : 0 ≤ ∑ p, f1 p * f2 p :=
    Finset.sum_nonneg (fun p _ => mul_nonneg (mul_nonneg (hind0 _) (norm_nonneg _))
      (mul_nonneg (hind0 _) (norm_nonneg _)))
  have hprod : (∑ p, f1 p ^ 2) * (∑ p, f2 p ^ 2) ≤ 1 := by
    have h0 : 0 ≤ ∑ p, f2 p ^ 2 := by positivity
    calc (∑ p, f1 p ^ 2) * (∑ p, f2 p ^ 2) ≤ 1 * (∑ p, f2 p ^ 2) :=
          mul_le_mul_of_nonneg_right hs1 h0
      _ ≤ 1 := by linarith
  have : ∑ p, f1 p * f2 p ≤ 1 := by nlinarith [hcs, hprod, hnn]
  exact le_trans step1 this

lemma one_kron_one' :
    ((1 : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ) ⊗ₖ ((1 : Matrix ((Fin n → Fin 2 × Fin k) × B')
      ((Fin n → Fin 2 × Fin k) × B') ℂ) ⊗ₖ (1 : Matrix C C ℂ))) = 1 := by
  rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one]

lemma sum_one_mul (ψ : C → ℂ) (c : C) : ∑ c' : C, (1 : Matrix C C ℂ) c c' * ψ c' = ψ c := by
  simp [Matrix.one_apply]

lemma G_diag (hk : 1 ≤ k)
    (ψs : (i : Fin n) → ({j : Fin n // j ≠ i} → Fin 2 × Fin k) × B' × C → ℂ)
    (hψs : ∀ i, IsUnitVec (ψs i)) (i : Fin n) : star (vv ψs i) ⬝ᵥ vv ψs i = 1 := by
  have e := form_vv ψs (1 : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ) (1 : Matrix C C ℂ) i i
  rw [one_kron_one', Matrix.one_mulVec] at e
  rw [e]
  simp only [sum_one_mul, Matrix.one_apply_eq, one_mul]
  have hF : ∀ bs : Fin n → Fin 2 × Fin k, (∑ b' : B', ∑ c : C, star (ψs i (restr i bs, b', c)) *
      ψs i (restr i bs, b', c)) = ((∑ b' : B', ∑ c : C, ‖ψs i (restr i bs, b', c)‖ ^ 2 : ℝ) : ℂ) := by
    intro bs
    push_cast
    apply Finset.sum_congr rfl
    intro b' _
    apply Finset.sum_congr rfl
    intro c _
    rw [Complex.star_def, Complex.conj_mul']
  simp only [hF]
  rw [sum_split_at i (fun _ x => ((∑ b' : B', ∑ c : C, ‖ψs i (x, b', c)‖ ^ 2 : ℝ) : ℂ))]
  rw [Finset.sum_const, Finset.card_univ]
  rw [← Complex.ofReal_sum, unit_sum i (ψs i) (hψs i), star_cst_mul k hk]
  simp only [Complex.ofReal_one, nsmul_eq_mul, mul_one, Fintype.card_prod, Fintype.card_fin]
  have hkpos : (0 : ℂ) ≠ ((2 * k : ℕ) : ℂ) := by
    have : 0 < 2 * k := by omega
    exact_mod_cast this.ne
  push_cast
  field_simp

lemma abit_diag (b : Fin 2) (a : Fin 2 × Fin k) : Abit k b a a = if a.1 = b then 1 else 0 := by
  unfold Abit
  by_cases h : a.1 = b <;> simp [h]

lemma abit_eq (b : Fin 2) (a a' : Fin 2 × Fin k) :
    Abit k b a a' = if a = a' ∧ a.1 = b then 1 else 0 := by
  unfold Abit
  by_cases h1 : a = a'
  · subst h1
    by_cases h : a.1 = b <;> simp [h]
  · rw [if_neg, if_neg]
    · exact fun h => h1 h.1
    · rintro ⟨h2, h3, h4⟩
      exact h1 (Prod.ext (h2.trans h3.symm) h4)

lemma sum_abit_diag (b : Fin 2) : ∑ a : Fin 2 × Fin k, Abit k b a a = (k : ℂ) := by
  simp only [abit_diag]
  rw [Fintype.sum_prod_type (f := fun a : Fin 2 × Fin k => if a.1 = b then (1 : ℂ) else 0)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_eq_single b]
  · simp
  · intro a _ ha
    simp [ha]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma P_diag (hk : 1 ≤ k)
    (ψs : (i : Fin n) → ({j : Fin n // j ≠ i} → Fin 2 × Fin k) × B' × C → ℂ)
    (hψs : ∀ i, IsUnitVec (ψs i)) (Cp : Fin 2 → Matrix C C ℂ) (hC : Cp 0 + Cp 1 = 1)
    (i : Fin n) :
    ∑ b : Fin 2, star (vv ψs i) ⬝ᵥ ((Abit k b ⊗ₖ ((1 : Matrix ((Fin n → Fin 2 × Fin k) × B')
      ((Fin n → Fin 2 × Fin k) × B') ℂ) ⊗ₖ Cp b)) *ᵥ vv ψs i) = 1 / 2 := by
  simp only [form_vv]
  set Wb : Fin 2 → ({l : Fin n // l ≠ i} → Fin 2 × Fin k) → ℂ := fun b x =>
    ∑ b' : B', ∑ c : C, star (ψs i (x, b', c)) * ∑ c' : C, Cp b c c' * ψs i (x, b', c') with hWb
  have hsplit : ∀ b : Fin 2, ∑ bs : Fin n → Fin 2 × Fin k, Abit k b (bs i) (bs i) *
      ∑ b' : B', ∑ c : C, star (ψs i (restr i bs, b', c)) *
        ∑ c' : C, Cp b c c' * ψs i (restr i bs, b', c') = (k : ℂ) * ∑ x, Wb b x := by
    intro b
    rw [sum_split_at i (fun a x => Abit k b a a * Wb b x)]
    rw [← sum_abit_diag b, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
  simp only [hsplit]
  rw [Fin.sum_univ_two]
  have hsum : ∑ x, Wb 0 x + ∑ x, Wb 1 x = 1 := by
    rw [← Finset.sum_add_distrib]
    have : ∀ x, Wb 0 x + Wb 1 x = ((∑ b' : B', ∑ c : C, ‖ψs i (x, b', c)‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      simp only [hWb]
      rw [← Finset.sum_add_distrib]
      push_cast
      apply Finset.sum_congr rfl
      intro b' _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro c _
      rw [← mul_add, ← Finset.sum_add_distrib]
      have : ∑ c' : C, (Cp 0 c c' * ψs i (x, b', c') + Cp 1 c c' * ψs i (x, b', c')) =
          ψs i (x, b', c) := by
        rw [← sum_one_mul (fun c' => ψs i (x, b', c')) c]
        apply Finset.sum_congr rfl
        intro c' _
        rw [← add_mul, ← Matrix.add_apply, hC]
      rw [this, Complex.star_def, Complex.conj_mul']
    simp only [this]
    rw [← Complex.ofReal_sum, unit_sum i (ψs i) (hψs i), Complex.ofReal_one]
  have e : star (cst k) * cst k * ((k : ℂ) * ∑ x, Wb 0 x) +
      star (cst k) * cst k * ((k : ℂ) * ∑ x, Wb 1 x) =
      star (cst k) * cst k * (k : ℂ) * (∑ x, Wb 0 x + ∑ x, Wb 1 x) := by ring
  rw [e, hsum, star_cst_mul k hk]
  have hkpos : (0 : ℂ) ≠ (k : ℂ) := by
    have : 0 < k := by omega
    exact_mod_cast this.ne
  push_cast
  field_simp
lemma mulVec_normsq_le' {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ)
    (hX : opNorm X ≤ 1) (v : ι → ℂ) : ∑ i, ‖(X *ᵥ v) i‖ ^ 2 ≤ ∑ i, ‖v i‖ ^ 2 := by
  have h := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X).le_opNorm (WithLp.toLp 2 v)
  rw [Matrix.toEuclideanCLM_toLp] at h
  have h1 : ‖(WithLp.toLp 2 (X *ᵥ v) : EuclideanSpace ℂ ι)‖ ≤
      ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ := by
    calc _ ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X‖ *
          ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ := h
      _ ≤ 1 * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ := by
          gcongr
          exact hX
      _ = _ := one_mul _
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h1
  simp only [PiLp.toLp_apply] at h1
  exact (Real.sqrt_le_sqrt_iff (by positivity)).1 h1



open scoped Matrix.Norms.L2Operator MatrixOrder in
lemma povm_contr (X : Matrix C C ℂ) (h0 : X.PosSemidef) (h1 : (1 - X).PosSemidef) (w : C → ℂ) :
    ∑ c, ‖(X *ᵥ w) c‖ ^ 2 ≤ ∑ c, ‖w c‖ ^ 2 := by
  have hn : opNorm X ≤ 1 := by
    unfold opNorm
    rw [Matrix.l2_opNorm_toEuclideanCLM]
    have h2 : ‖X‖ ≤ ‖(1 : Matrix C C ℂ)‖ :=
      CStarAlgebra.norm_le_norm_of_nonneg_of_le (Matrix.nonneg_iff_posSemidef.2 h0)
        (Matrix.le_iff.2 h1)
    refine le_trans h2 ?_
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
    exact ContinuousLinearMap.norm_id_le
  exact mulVec_normsq_le' X hn w

lemma G_off (hk : 1 ≤ k)
    (ψs : (i : Fin n) → ({j : Fin n // j ≠ i} → Fin 2 × Fin k) × B' × C → ℂ)
    (hψs : ∀ i, IsUnitVec (ψs i)) (i j : Fin n) (hij : i ≠ j) :
    ‖star (vv ψs i) ⬝ᵥ vv ψs j‖ ≤ 1 / ((2 * k : ℕ) : ℝ) := by
  have e := form_vv ψs (1 : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ) (1 : Matrix C C ℂ) i j
  rw [one_kron_one', Matrix.one_mulVec] at e
  rw [e, norm_mul, star_cst_mul k hk, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hb := overlap_bound ψs hψs (1 : Matrix C C ℂ) (fun w => by simp) i j hij (fun _ => True)
  have e2 : ∀ bs : Fin n → Fin 2 × Fin k, (1 : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ) (bs i) (bs j) =
      if bs i = bs j ∧ True then 1 else 0 := by
    intro bs
    simp [Matrix.one_apply]
  simp only [e2]
  calc 1 / ((2 * k : ℕ) : ℝ) * _ ≤ 1 / ((2 * k : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := mul_one _

lemma P_off (hk : 1 ≤ k)
    (ψs : (i : Fin n) → ({j : Fin n // j ≠ i} → Fin 2 × Fin k) × B' × C → ℂ)
    (hψs : ∀ i, IsUnitVec (ψs i)) (Cp : Fin 2 → Matrix C C ℂ)
    (hCc : ∀ b w, ∑ c, ‖(Cp b *ᵥ w) c‖ ^ 2 ≤ ∑ c, ‖w c‖ ^ 2) (i j : Fin n) (hij : i ≠ j) :
    ‖∑ b : Fin 2, star (vv ψs i) ⬝ᵥ ((Abit k b ⊗ₖ ((1 : Matrix ((Fin n → Fin 2 × Fin k) × B')
      ((Fin n → Fin 2 × Fin k) × B') ℂ) ⊗ₖ Cp b)) *ᵥ vv ψs j)‖ ≤ 2 / ((2 * k : ℕ) : ℝ) := by
  have hterm : ∀ b : Fin 2, ‖star (vv ψs i) ⬝ᵥ ((Abit k b ⊗ₖ ((1 : Matrix ((Fin n → Fin 2 × Fin k) × B')
      ((Fin n → Fin 2 × Fin k) × B') ℂ) ⊗ₖ Cp b)) *ᵥ vv ψs j)‖ ≤ 1 / ((2 * k : ℕ) : ℝ) := by
    intro b
    rw [form_vv, norm_mul, star_cst_mul k hk, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hb := overlap_bound ψs hψs (Cp b) (hCc b) i j hij (fun a => a.1 = b)
    simp only [abit_eq]
    calc 1 / ((2 * k : ℕ) : ℝ) * _ ≤ 1 / ((2 * k : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := mul_one _
  refine le_trans (norm_sum_le _ _) ?_
  calc ∑ b : Fin 2, ‖star (vv ψs i) ⬝ᵥ ((Abit k b ⊗ₖ ((1 : Matrix ((Fin n → Fin 2 × Fin k) × B')
        ((Fin n → Fin 2 × Fin k) × B') ℂ) ⊗ₖ Cp b)) *ᵥ vv ψs j)‖
      ≤ ∑ _b : Fin 2, 1 / ((2 * k : ℕ) : ℝ) := Finset.sum_le_sum (fun b _ => hterm b)
    _ = 2 / ((2 * k : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

lemma bilin {Ω : Type} [Fintype Ω] (O : Matrix Ω Ω ℂ) (c : Fin n → ℂ) (v : Fin n → Ω → ℂ) :
    star (∑ i, c i • v i) ⬝ᵥ (O *ᵥ ∑ j, c j • v j) =
      ∑ i, ∑ j, star (c i) * c j * (star (v i) ⬝ᵥ (O *ᵥ v j)) := by
  rw [star_sum, Matrix.mulVec_sum, sum_dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [dotProduct_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

lemma abit_psd (b : Fin 2) : (Abit k b).PosSemidef := by
  have e : Abit k b = Matrix.diagonal (fun a : Fin 2 × Fin k => if a.1 = b then (1 : ℂ) else 0) := by
    ext a a'
    rw [abit_eq, Matrix.diagonal_apply]
    by_cases h : a = a'
    · subst h
      simp
    · simp [h]
  rw [e, Matrix.posSemidef_diagonal_iff]
  intro a
  split_ifs <;> simp

lemma sum_abit : ∑ b : Fin 2, Abit k b = 1 := by
  ext a a'
  rw [Matrix.sum_apply, Fin.sum_univ_two, abit_eq, abit_eq, Matrix.one_apply]
  by_cases h : a = a'
  · subst h
    rcases Fin.exists_fin_two.1 ⟨a.1, rfl⟩ with h0 | h1
    · simp [h0]
    · simp [h1]
  · simp [h]

lemma one_sub_povm {ι : Type} [Fintype ι] [DecidableEq ι] (X : Fin 2 → Matrix ι ι ℂ)
    (hX : IsPOVM X) (b : Fin 2) : (1 - X b).PosSemidef := by
  have hs : X 0 + X 1 = 1 := by rw [← hX.2, Fin.sum_univ_two]
  rcases Fin.exists_fin_two.1 ⟨b, rfl⟩ with h0 | h1
  · subst h0
    have : 1 - X 0 = X 1 := by rw [← hs]; abel
    rw [this]
    exact hX.1 1
  · subst h1
    have : 1 - X 1 = X 0 := by rw [← hs]; abel
    rw [this]
    exact hX.1 0

end L15

lemma kron_sub' {l m n' p' : Type} (A : Matrix l m ℂ) (B₁ B₂ : Matrix n' p' ℂ) :
    A ⊗ₖ (B₁ - B₂) = A ⊗ₖ B₁ - A ⊗ₖ B₂ := by
  ext i j
  simp [Matrix.kroneckerMap_apply, mul_sub]

lemma sub_kron' {l m n' p' : Type} (A₁ A₂ : Matrix l m ℂ) (B : Matrix n' p' ℂ) :
    (A₁ - A₂) ⊗ₖ B = A₁ ⊗ₖ B - A₂ ⊗ₖ B := by
  ext i j
  simp [Matrix.kroneckerMap_apply, sub_mul]

/-- Lemma 15, arXiv:2603.08916v2, p. 14: let `H_A, H_{B_1}, …, H_{B_n}` be `d`-dimensional
(`d = 2k`, each the register `{0,1} × [k]`), `H_{B'}`, `H_C` arbitrary finite-dimensional, and for
`i = 1, …, n` let `|ψ_i⟩ ∈ H_{B̂_iB'C}` be unit vectors, `B̂_i` the registers `B_j`, `j ≠ i`.
Let `|ψ⟩ = ∑_i c_i |ϕ⁺⟩_{AB_i} ⊗ |ψ_i⟩_{B̂_iB'C}` be a unit vector, and `{B_0, B_1}`, `{C_0, C_1}`
POVMs on `H_{B_1⋯B_nB'}` and `H_C`. Then `∑_b ⟨ψ|A_b ⊗ B_b ⊗ C_b|ψ⟩ ≤ 1/2 + 2n²/d`. -/
theorem solution (k : ℕ) (hk : 1 ≤ k) (n : ℕ) {B' C : Type} [Fintype B'] [DecidableEq B']
    [Fintype C] [DecidableEq C] (coef : Fin n → ℂ)
    (ψs : (i : Fin n) → ({j : Fin n // j ≠ i} → Fin 2 × Fin k) × B' × C → ℂ)
    (hψs : ∀ i, IsUnitVec (ψs i))
    (ψ : (Fin 2 × Fin k) × ((Fin n → Fin 2 × Fin k) × B') × C → ℂ)
    (hψdef : ∀ a bs b' c, ψ (a, (bs, b'), c) =
      ∑ i, coef i * phiPlus (Fin 2 × Fin k) (a, bs i) * ψs i (fun j => bs j.1, b', c))
    (hψ : IsUnitVec ψ)
    (Bp : Fin 2 → Matrix ((Fin n → Fin 2 × Fin k) × B') ((Fin n → Fin 2 × Fin k) × B') ℂ)
    (Cp : Fin 2 → Matrix C C ℂ) (hB : IsPOVM Bp) (hC : IsPOVM Cp) :
    ∑ b : Fin 2, (star ψ ⬝ᵥ ((Abit k b ⊗ₖ (Bp b ⊗ₖ Cp b)) *ᵥ ψ)).re ≤
      1 / 2 + 2 * (n : ℝ) ^ 2 / ((2 * k : ℕ) : ℝ)  := by
  classical
  have hdpos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by
    have : 0 < 2 * k := by omega
    exact_mod_cast this
  set d : ℝ := ((2 * k : ℕ) : ℝ) with hd
  have hψeq : ψ = ∑ i, coef i • L15.vv ψs i := by
    funext ω
    obtain ⟨a, ⟨bs, b'⟩, c⟩ := ω
    rw [hψdef, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply, smul_eq_mul, L15.vv]
    rw [mul_assoc]
    rfl
  set O' : Fin 2 → Matrix ((Fin 2 × Fin k) × ((Fin n → Fin 2 × Fin k) × B') × C)
      ((Fin 2 × Fin k) × ((Fin n → Fin 2 × Fin k) × B') × C) ℂ := fun b =>
    Abit k b ⊗ₖ ((1 : Matrix ((Fin n → Fin 2 × Fin k) × B') ((Fin n → Fin 2 × Fin k) × B') ℂ) ⊗ₖ
      Cp b) with hO'
  set O'' : Fin 2 → Matrix ((Fin 2 × Fin k) × ((Fin n → Fin 2 × Fin k) × B') × C)
      ((Fin 2 × Fin k) × ((Fin n → Fin 2 × Fin k) × B') × C) ℂ := fun b =>
    Abit k b ⊗ₖ ((1 : Matrix ((Fin n → Fin 2 × Fin k) × B') ((Fin n → Fin 2 × Fin k) × B') ℂ) ⊗ₖ
      (1 : Matrix C C ℂ)) with hO''
  have hpsd_re : ∀ X : Matrix ((Fin 2 × Fin k) × ((Fin n → Fin 2 × Fin k) × B') × C)
      ((Fin 2 × Fin k) × ((Fin n → Fin 2 × Fin k) × B') × C) ℂ, X.PosSemidef →
      0 ≤ (star ψ ⬝ᵥ (X *ᵥ ψ)).re := fun X hX => hX.re_dotProduct_nonneg ψ
  have hle1 : ∀ b, (star ψ ⬝ᵥ ((Abit k b ⊗ₖ (Bp b ⊗ₖ Cp b)) *ᵥ ψ)).re ≤
      (star ψ ⬝ᵥ (O' b *ᵥ ψ)).re := by
    intro b
    have hD : (O' b - Abit k b ⊗ₖ (Bp b ⊗ₖ Cp b)).PosSemidef := by
      simp only [hO']
      rw [← kron_sub', ← sub_kron']
      exact (L15.abit_psd b).kronecker ((L15.one_sub_povm Bp hB b).kronecker (hC.1 b))
    have := hpsd_re _ hD
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at this
    linarith
  have hle2 : ∀ b, (star ψ ⬝ᵥ ((Abit k b ⊗ₖ (Bp b ⊗ₖ Cp b)) *ᵥ ψ)).re ≤
      (star ψ ⬝ᵥ (O'' b *ᵥ ψ)).re := by
    intro b
    have hD : (O'' b - Abit k b ⊗ₖ (Bp b ⊗ₖ Cp b)).PosSemidef := by
      simp only [hO'']
      rw [← kron_sub']
      have e : (1 : Matrix ((Fin n → Fin 2 × Fin k) × B') ((Fin n → Fin 2 × Fin k) × B') ℂ) ⊗ₖ
          (1 : Matrix C C ℂ) - Bp b ⊗ₖ Cp b =
          (1 - Bp b) ⊗ₖ (1 : Matrix C C ℂ) + Bp b ⊗ₖ (1 - Cp b) := by
        rw [sub_kron', kron_sub']
        abel
      rw [e]
      exact (L15.abit_psd b).kronecker
        (((L15.one_sub_povm Bp hB b).kronecker Matrix.PosSemidef.one).add
          ((hB.1 b).kronecker (L15.one_sub_povm Cp hC b)))
    have := hpsd_re _ hD
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at this
    linarith
  have hnorm1 : (star ψ ⬝ᵥ ψ).re = 1 := by
    unfold IsUnitVec at hψ
    rw [← hψ]
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro ω _
    rw [Complex.star_def, Complex.conj_mul']
    norm_cast
  -- LHS ≤ 1
  have hLHS1 : ∑ b : Fin 2, (star ψ ⬝ᵥ ((Abit k b ⊗ₖ (Bp b ⊗ₖ Cp b)) *ᵥ ψ)).re ≤ 1 := by
    have hsum : ∑ b, O'' b = 1 := by
      simp only [hO'']
      rw [Fin.sum_univ_two, ← Matrix.add_kronecker, ← Fin.sum_univ_two (f := fun b => Abit k b),
        L15.sum_abit, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
    calc ∑ b : Fin 2, (star ψ ⬝ᵥ ((Abit k b ⊗ₖ (Bp b ⊗ₖ Cp b)) *ᵥ ψ)).re
        ≤ ∑ b : Fin 2, (star ψ ⬝ᵥ (O'' b *ᵥ ψ)).re := Finset.sum_le_sum (fun b _ => hle2 b)
      _ = (star ψ ⬝ᵥ ((∑ b, O'' b) *ᵥ ψ)).re := by
          rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      _ = 1 := by rw [hsum, Matrix.one_mulVec, hnorm1]
  -- expansions
  set p : Fin n → Fin n → ℂ := fun i j => ∑ b : Fin 2, star (L15.vv ψs i) ⬝ᵥ (O' b *ᵥ L15.vv ψs j)
    with hp
  set g : Fin n → Fin n → ℂ := fun i j => star (L15.vv ψs i) ⬝ᵥ L15.vv ψs j with hg
  have hT : ∑ b : Fin 2, star ψ ⬝ᵥ (O' b *ᵥ ψ) = ∑ i, ∑ j, star (coef i) * coef j * p i j := by
    rw [hψeq]
    simp only [L15.bilin]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [hp, Finset.mul_sum]
  have hG : star ψ ⬝ᵥ ψ = ∑ i, ∑ j, star (coef i) * coef j * g i j := by
    have := L15.bilin (1 : Matrix ((Fin 2 × Fin k) × ((Fin n → Fin 2 × Fin k) × B') × C)
      ((Fin 2 × Fin k) × ((Fin n → Fin 2 × Fin k) × B') × C) ℂ) coef (L15.vv ψs)
    simp only [Matrix.one_mulVec] at this
    rw [hψeq, this]
  have hpdiag : ∀ i, p i i = 1 / 2 := by
    intro i
    simp only [hp, hO']
    exact L15.P_diag hk ψs hψs Cp (by rw [← hC.2, Fin.sum_univ_two]) i
  have hgdiag : ∀ i, g i i = 1 := fun i => L15.G_diag hk ψs hψs i
  have hCc : ∀ b w, ∑ c, ‖(Cp b *ᵥ w) c‖ ^ 2 ≤ ∑ c, ‖w c‖ ^ 2 :=
    fun b w => L15.povm_contr (Cp b) (hC.1 b) (L15.one_sub_povm Cp hC b) w
  have hpoff : ∀ i j, i ≠ j → ‖p i j‖ ≤ 2 / d := by
    intro i j hij
    simp only [hp, hO']
    exact L15.P_off hk ψs hψs Cp hCc i j hij
  have hgoff : ∀ i j, i ≠ j → ‖g i j‖ ≤ 1 / d := fun i j hij => L15.G_off hk ψs hψs i j hij
  -- split diagonal
  have hsplit : ∀ F : Fin n → Fin n → ℂ, ∑ i, ∑ j, F i j =
      ∑ i, F i i + ∑ i, ∑ j ∈ Finset.univ.erase i, F i j := by
    intro F
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  set S : ℝ := ∑ i, ‖coef i‖ ^ 2 with hS
  set Y : ℝ := ∑ i, ∑ j ∈ Finset.univ.erase i, ‖coef i‖ * ‖coef j‖ with hY
  have hcc : ∀ i, star (coef i) * coef i = ((‖coef i‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    rw [Complex.star_def, Complex.conj_mul']
    norm_cast
  have hY0 : 0 ≤ Y := by positivity
  have hS0 : 0 ≤ S := by positivity
  -- off-diagonal estimates
  have hoffp : ‖∑ i, ∑ j ∈ Finset.univ.erase i, star (coef i) * coef j * p i j‖ ≤ 2 / d * Y := by
    rw [hY, Finset.mul_sum]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.mul_sum]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j hj => ?_)
    have hij : j ≠ i := Finset.ne_of_mem_erase hj
    rw [norm_mul, norm_mul, norm_star]
    have := hpoff i j (Ne.symm hij)
    calc ‖coef i‖ * ‖coef j‖ * ‖p i j‖ ≤ ‖coef i‖ * ‖coef j‖ * (2 / d) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 2 / d * (‖coef i‖ * ‖coef j‖) := by ring
  have hoffg : ‖∑ i, ∑ j ∈ Finset.univ.erase i, star (coef i) * coef j * g i j‖ ≤ 1 / d * Y := by
    rw [hY, Finset.mul_sum]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.mul_sum]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j hj => ?_)
    have hij : j ≠ i := Finset.ne_of_mem_erase hj
    rw [norm_mul, norm_mul, norm_star]
    have := hgoff i j (Ne.symm hij)
    calc ‖coef i‖ * ‖coef j‖ * ‖g i j‖ ≤ ‖coef i‖ * ‖coef j‖ * (1 / d) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 / d * (‖coef i‖ * ‖coef j‖) := by ring
  -- the real identities
  have hTre : ∑ b : Fin 2, (star ψ ⬝ᵥ (O' b *ᵥ ψ)).re = S / 2 +
      (∑ i, ∑ j ∈ Finset.univ.erase i, star (coef i) * coef j * p i j).re := by
    rw [← Complex.re_sum, hT, hsplit, Complex.add_re]
    congr 1
    rw [Complex.re_sum, hS, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [hpdiag, hcc, show ((‖coef i‖ ^ 2 : ℝ) : ℂ) * (1 / 2) = ((‖coef i‖ ^ 2 / 2 : ℝ) : ℂ) by
      push_cast; ring, Complex.ofReal_re]
  have hGre : 1 = S + (∑ i, ∑ j ∈ Finset.univ.erase i, star (coef i) * coef j * g i j).re := by
    rw [← hnorm1, hG, hsplit, Complex.add_re]
    congr 1
    rw [Complex.re_sum, hS]
    apply Finset.sum_congr rfl
    intro i _
    rw [hgdiag, hcc, mul_one, Complex.ofReal_re]
  have hXp := le_trans (Complex.re_le_norm _) hoffp
  have hXg : -(∑ i, ∑ j ∈ Finset.univ.erase i, star (coef i) * coef j * g i j).re ≤ 1 / d * Y := by
    have h1 := Complex.abs_re_le_norm (∑ i, ∑ j ∈ Finset.univ.erase i,
      star (coef i) * coef j * g i j)
    have h2 := neg_abs_le (∑ i, ∑ j ∈ Finset.univ.erase i, star (coef i) * coef j * g i j).re
    linarith [hoffg]
  -- `Y ≤ (n - 1) S`
  have hYS : Y ≤ ((n : ℝ) - 1) * S := by
    have hsum_erase : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖coef j‖ = (∑ j, ‖coef j‖) - ‖coef i‖ := by
      intro i
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    have hY' : Y = (∑ j, ‖coef j‖) ^ 2 - S := by
      rw [hY, hS]
      simp only [← Finset.mul_sum, hsum_erase]
      rw [sq, Finset.sum_mul]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun _ => (1 : ℝ))
      (fun i => ‖coef i‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    rw [hY']
    nlinarith [hcs]
  -- conclusion
  have hLT : ∑ b : Fin 2, (star ψ ⬝ᵥ ((Abit k b ⊗ₖ (Bp b ⊗ₖ Cp b)) *ᵥ ψ)).re ≤
      ∑ b : Fin 2, (star ψ ⬝ᵥ (O' b *ᵥ ψ)).re := Finset.sum_le_sum (fun b _ => hle1 b)
  by_cases hcase : d ≤ 4 * (n : ℝ) ^ 2
  · have : (1 : ℝ) ≤ 1 / 2 + 2 * (n : ℝ) ^ 2 / d := by
      rw [div_add_div _ _ (by norm_num) hdpos.ne', le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  · push Not at hcase
    -- here `S ≤ 4/3`
    have hS1 : S ≤ 1 + Y / d := by
      have : S = 1 - (∑ i, ∑ j ∈ Finset.univ.erase i, star (coef i) * coef j * g i j).re := by
        linarith
      rw [this]
      have : -(∑ i, ∑ j ∈ Finset.univ.erase i, star (coef i) * coef j * g i j).re ≤ Y / d := by
        calc _ ≤ 1 / d * Y := hXg
          _ = Y / d := by ring
      linarith
    have hn1 : ((n : ℝ) - 1) ≤ d / 4 := by
      have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        rcases Nat.eq_zero_or_pos n with h | h
        · simp [h]
        · have : (1 : ℝ) ≤ n := by exact_mod_cast h
          nlinarith
      linarith
    have hSb : S ≤ 4 / 3 := by
      have h1 : Y / d ≤ ((n : ℝ) - 1) * S / d := div_le_div_of_nonneg_right hYS hdpos.le
      have h2 : ((n : ℝ) - 1) * S / d ≤ S / 4 := by
        rw [div_le_iff₀ hdpos]
        nlinarith
      linarith
    have hYb : 5 * Y ≤ 4 * (n : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · have : ((n : ℝ) - 1) * S ≤ 0 := by
          rw [h]
          push_cast
          linarith
        nlinarith
      · have hn1' : (0 : ℝ) ≤ (n : ℝ) - 1 := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast h
          linarith
        have h1 : ((n : ℝ) - 1) * S ≤ ((n : ℝ) - 1) * (4 / 3) :=
          mul_le_mul_of_nonneg_left hSb hn1'
        have h2 : 5 * (((n : ℝ) - 1) * (4 / 3)) ≤ 4 * (n : ℝ) ^ 2 := by
          nlinarith [sq_nonneg ((n : ℝ) - 5 / 6)]
        linarith
    have hTb : ∑ b : Fin 2, (star ψ ⬝ᵥ (O' b *ᵥ ψ)).re ≤ 1 / 2 + 5 / (2 * d) * Y := by
      rw [hTre]
      have h1 : S / 2 ≤ 1 / 2 + Y / (2 * d) := by
        have := hS1
        have : Y / (2 * d) = (Y / d) / 2 := by ring
        linarith
      have h2 : (∑ i, ∑ j ∈ Finset.univ.erase i, star (coef i) * coef j * p i j).re ≤ 2 / d * Y :=
        hXp
      have h3 : 2 / d * Y + Y / (2 * d) = 5 / (2 * d) * Y := by
        field_simp
        ring
      linarith
    have hfin : 5 / (2 * d) * Y ≤ 2 * (n : ℝ) ^ 2 / d := by
      have e1 : 5 / (2 * d) * Y = (5 * Y) / (2 * d) := by ring
      have e2 : 2 * (n : ℝ) ^ 2 / d = (4 * (n : ℝ) ^ 2) / (2 * d) := by
        field_simp
        ring
      rw [e1, e2]
      exact div_le_div_of_nonneg_right hYb (by positivity)
    linarith
