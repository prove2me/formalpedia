-- Prove2me | solution 1 for LeeYangGap.SpectralGap.field_basic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:32:57.446388+00:00
-- url     : https://prove2.me/submissions/4c9e3580-f7da-44b1-9caf-78eef7ea5855

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open LeeYangGap.SpectralGap

namespace BondAux

theorem prod_split3 {n : ℕ} {l r : Fin n} (hlr : l ≠ r) (A B : ℂ) (C : Fin n → ℂ) :
    ∏ j, (if j = l then A else if j = r then B else C j) =
      A * B * ∏ j, (if j = l ∨ j = r then 1 else C j) := by
  have h : ∀ j, (if j = l then A else if j = r then B else C j) =
      (if j = l then A else 1) * ((if j = r then B else 1) * (if j = l ∨ j = r then 1 else C j)) := by
    intro j
    by_cases h1 : j = l
    · subst h1; simp [hlr]
    · by_cases h2 : j = r
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [Finset.prod_congr rfl (fun j _ => h j), Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp [mul_assoc]

theorem sum_split {n : ℕ} {l r : Fin n} (hlr : l ≠ r) (G : Fin 2 → Fin 2 → ℂ)
    (g : Fin n → Fin 2 → ℂ) :
    ∑ z : Config n, G (z l) (z r) * ∏ j, (if j = l ∨ j = r then 1 else g j (z j)) =
      (∑ a, ∑ b, G a b) * ∏ j, (if j = l ∨ j = r then 1 else ∑ c, g j c) := by
  have key : ∀ a b : Fin 2, ∑ z : Config n, ∏ j, (if j = l then (if z j = a then (1:ℂ) else 0)
      else if j = r then (if z j = b then 1 else 0) else g j (z j)) =
      ∏ j, (if j = l ∨ j = r then 1 else ∑ c, g j c) := by
    intro a b
    have := (Fintype.prod_sum (fun (j : Fin n) (c : Fin 2) => if j = l then (if c = a then (1:ℂ) else 0)
      else if j = r then (if c = b then 1 else 0) else g j c)).symm
    rw [this]
    have h2 : ∀ j : Fin n, (∑ c : Fin 2, (if j = l then (if c = a then (1:ℂ) else 0)
      else if j = r then (if c = b then 1 else 0) else g j c)) =
        (if j = l then 1 else if j = r then 1 else ∑ c, g j c) := by
      intro j; split_ifs <;> simp
    rw [Finset.prod_congr rfl (fun j _ => h2 j), prod_split3 hlr]
    simp
  have step1 : ∀ z : Config n, G (z l) (z r) * ∏ j, (if j = l ∨ j = r then 1 else g j (z j)) =
      ∑ a, ∑ b, G a b * ∏ j, (if j = l then (if z j = a then (1:ℂ) else 0)
        else if j = r then (if z j = b then 1 else 0) else g j (z j)) := by
    intro z
    rw [Finset.sum_eq_single (z l), Finset.sum_eq_single (z r)]
    · congr 1
      apply Finset.prod_congr rfl; intro j _
      by_cases h1 : j = l
      · subst h1; simp
      · by_cases h2 : j = r
        · subst h2; simp [h1]
        · simp [h1, h2]
    · intro b _ hb
      rw [Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hlr.symm, Ne.symm hb]), mul_zero]
    · simp
    · intro a _ ha
      apply Finset.sum_eq_zero
      intro b _
      rw [Finset.prod_eq_zero (Finset.mem_univ l) (by simp [Ne.symm ha]), mul_zero]
    · simp
  simp_rw [step1]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := Config n), ← Finset.mul_sum, key, ← Finset.sum_mul]

theorem atSite_mul {n : ℕ} {i j : Fin n} (hij : i ≠ j) (A B : Operator (Fin 2)) (x y : Config n) :
    (atSite i A * atSite j B) x y = A (x i) (y i) * B (x j) (y j) *
      ∏ k, (if k = i ∨ k = j then 1 else if x k = y k then 1 else 0) := by
  rw [Matrix.mul_apply]
  have hrw : ∀ z : Config n, atSite i A x z * atSite j B z y =
      (A (x i) (z i) * (if z i = y i then 1 else 0) * ((if x j = z j then 1 else 0) * B (z j) (y j))) *
        ∏ k, (if k = i ∨ k = j then 1 else (if x k = z k then (1:ℂ) else 0) * (if z k = y k then 1 else 0)) := by
    intro z
    simp only [atSite]
    have e1 : ∏ k, (if k = i then (1:ℂ) else if x k = z k then 1 else 0) =
        ∏ k, (if k = i then 1 else if k = j then (if x j = z j then 1 else 0) else
          (if x k = z k then 1 else 0)) := by
      apply Finset.prod_congr rfl; intro k _; split_ifs <;> simp_all
    have e2 : ∏ k, (if k = j then (1:ℂ) else if z k = y k then 1 else 0) =
        ∏ k, (if k = i then (if z i = y i then 1 else 0) else if k = j then 1 else
          (if z k = y k then 1 else 0)) := by
      apply Finset.prod_congr rfl; intro k _
      by_cases h1 : k = i
      · subst h1; simp [hij]
      · split_ifs <;> simp_all
    rw [e1, e2, prod_split3 hij, prod_split3 hij]
    rw [show (∏ k, (if k = i ∨ k = j then (1:ℂ) else (if x k = z k then 1 else 0) * (if z k = y k then 1 else 0))) =
      (∏ k, (if k = i ∨ k = j then (1:ℂ) else (if x k = z k then 1 else 0))) *
        ∏ k, (if k = i ∨ k = j then (1:ℂ) else (if z k = y k then 1 else 0)) by
      rw [← Finset.prod_mul_distrib]; apply Finset.prod_congr rfl; intro k _; split_ifs <;> simp]
    ring
  simp_rw [hrw]
  rw [sum_split hij (fun a b => A (x i) a * (if a = y i then 1 else 0) * ((if x j = b then 1 else 0) * B b (y j)))
    (fun k c => (if x k = c then (1:ℂ) else 0) * (if c = y k then 1 else 0))]
  congr 1
  · simp [Finset.sum_ite_eq', Finset.sum_ite_eq]
  · apply Finset.prod_congr rfl; intro k _
    split_ifs with h1 h2
    · rfl
    · simp [h2]
    · rw [Finset.sum_eq_zero]; intro c _; split_ifs <;> simp_all


theorem prod_ite_mul {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (f g : Fin n → ℂ) :
    (∏ k, (if p k then 1 else f k)) * ∏ k, (if p k then 1 else g k) =
      ∏ k, (if p k then 1 else f k * g k) := by
  rw [← Finset.prod_mul_distrib]; apply Finset.prod_congr rfl; intro k _; split_ifs <;> simp

theorem prod_split2 {n : ℕ} {l r : Fin n} (hlr : l ≠ r) (f : Fin n → ℂ) :
    ∏ k, f k = f l * f r * ∏ k, (if k = l ∨ k = r then 1 else f k) := by
  rw [← prod_split3 hlr]; apply Finset.prod_congr rfl; intro j _
  split_ifs with h1 h2 <;> simp_all

abbrev M4 := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

def emb {n : ℕ} (l r : Fin n) (M : M4) : QOp n :=
  fun x y => M (x l, x r) (y l, y r) *
    ∏ k, (if k = l ∨ k = r then 1 else if x k = y k then 1 else 0)

theorem emb_add {n : ℕ} (l r : Fin n) (M N : M4) : emb l r (M + N) = emb l r M + emb l r N := by
  ext x y; simp [emb, add_mul]

theorem emb_sub {n : ℕ} (l r : Fin n) (M N : M4) : emb l r (M - N) = emb l r M - emb l r N := by
  ext x y; simp [emb, sub_mul]

theorem emb_smul {n : ℕ} (l r : Fin n) (c : ℂ) (M : M4) : emb l r (c • M) = c • emb l r M := by
  ext x y; simp [emb, mul_assoc]

theorem emb_zero {n : ℕ} (l r : Fin n) : emb l r (0 : M4) = 0 := by
  ext x y; simp [emb]

theorem emb_one {n : ℕ} {l r : Fin n} (hlr : l ≠ r) : emb l r (1 : M4) = 1 := by
  ext x y
  simp only [emb, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨k, hk⟩ : ∃ k, x k ≠ y k := by
      by_contra hc; exact h (funext fun k => by_contra fun hk => hc ⟨k, hk⟩)
    by_cases hk2 : k = l ∨ k = r
    · rcases hk2 with rfl | rfl
      · simp [hk]
      · simp [hk]
    · rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk2, hk]), mul_zero]

theorem emb_mul {n : ℕ} {l r : Fin n} (hlr : l ≠ r) (M N : M4) :
    emb l r (M * N) = emb l r M * emb l r N := by
  ext x y
  rw [Matrix.mul_apply]
  have hrw : ∀ z : Config n, emb l r M x z * emb l r N z y =
      (M (x l, x r) (z l, z r) * N (z l, z r) (y l, y r)) *
        ∏ k, (if k = l ∨ k = r then 1 else (if x k = z k then (1:ℂ) else 0) * (if z k = y k then 1 else 0)) := by
    intro z; simp only [emb]; rw [← prod_ite_mul]; ring
  simp_rw [hrw]
  rw [sum_split hlr (fun a b => M (x l, x r) (a, b) * N (a, b) (y l, y r))
    (fun k c => (if x k = c then (1:ℂ) else 0) * (if c = y k then 1 else 0))]
  simp only [emb, Matrix.mul_apply, Fintype.sum_prod_type]
  congr 1
  apply Finset.prod_congr rfl; intro k _
  split_ifs with h1 h2
  · rfl
  · simp [h2]
  · rw [Finset.sum_eq_zero]; intro c _; split_ifs <;> simp_all

theorem emb_conjTranspose {n : ℕ} (l r : Fin n) (M : M4) : (emb l r M)ᴴ = emb l r Mᴴ := by
  ext x y
  simp only [emb, Matrix.conjTranspose_apply, star_mul', star_prod]
  congr 1
  apply Finset.prod_congr rfl; intro k _
  split_ifs <;> simp_all [eq_comm]

theorem atSite_mul_emb {n : ℕ} {l r : Fin n} (hlr : l ≠ r) (A B : Operator (Fin 2)) :
    atSite l A * atSite r B = emb l r (Matrix.kroneckerMap (· * ·) A B) := by
  ext x y; rw [atSite_mul hlr]; simp [emb, Matrix.kroneckerMap_apply]

theorem sum_config2 {β : Type*} [AddCommMonoid β] (f : Config 2 → β) : ∑ v, f v = ∑ a, ∑ b, f ![a, b] := by
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  simp

/-- the 2-qubit operator attached to a 4x4 matrix -/
def toQ2 (M : M4) : QOp 2 := fun v w => M (v 0, v 1) (w 0, w 1)

theorem sum_emb_row {n : ℕ} {l r : Fin n} (hlr : l ≠ r) (M : M4) (x : Config n) (w : Fin n → ℂ) :
    ∑ y : Config n, emb l r M x y * ∏ i, w i ^ (y i).val =
      (∑ a, ∑ b, M (x l, x r) (a, b) * (w l ^ a.val * w r ^ b.val)) *
        ∏ k, (if k = l ∨ k = r then 1 else w k ^ (x k).val) := by
  have hrw : ∀ y : Config n, emb l r M x y * ∏ i, w i ^ (y i).val =
      (M (x l, x r) (y l, y r) * (w l ^ (y l).val * w r ^ (y r).val)) *
        ∏ k, (if k = l ∨ k = r then 1 else (if x k = y k then (1:ℂ) else 0) * w k ^ (y k).val) := by
    intro y; simp only [emb]; rw [prod_split2 hlr (fun i => w i ^ (y i).val), ← prod_ite_mul]; ring
  simp_rw [hrw]
  rw [sum_split hlr (fun a b => M (x l, x r) (a, b) * (w l ^ a.val * w r ^ b.val))
    (fun k c => (if x k = c then (1:ℂ) else 0) * w k ^ c.val)]
  congr 1
  apply Finset.prod_congr rfl; intro k _
  split_ifs with h1
  · rfl
  · simp

theorem genPoly_emb {n : ℕ} {l r : Fin n} (hlr : l ≠ r) (M : M4) (z w : Fin n → ℂ) :
    genPoly (emb l r M) z w = genPoly (toQ2 M) ![z l, z r] ![w l, w r] *
      ∏ k, (if k = l ∨ k = r then 1 else 1 + z k * w k) := by
  unfold genPoly
  have h1 : ∀ x : Config n, ∑ y : Config n, emb l r M x y * (∏ i, z i ^ (x i).val) * ∏ i, w i ^ (y i).val =
      ((∑ a, ∑ b, M (x l, x r) (a, b) * (w l ^ a.val * w r ^ b.val)) * (z l ^ (x l).val * z r ^ (x r).val)) *
        ∏ k, (if k = l ∨ k = r then 1 else z k ^ (x k).val * w k ^ (x k).val) := by
    intro x
    have : ∀ y : Config n, emb l r M x y * (∏ i, z i ^ (x i).val) * ∏ i, w i ^ (y i).val =
        (∏ i, z i ^ (x i).val) * (emb l r M x y * ∏ i, w i ^ (y i).val) := by intro y; ring
    simp_rw [this]
    rw [← Finset.mul_sum, sum_emb_row hlr, prod_split2 hlr (fun i => z i ^ (x i).val)]
    rw [← prod_ite_mul]; ring
  simp_rw [h1]
  rw [sum_split hlr (fun a' b' => (∑ a, ∑ b, M (a', b') (a, b) * (w l ^ a.val * w r ^ b.val)) *
      (z l ^ a'.val * z r ^ b'.val)) (fun k c => z k ^ c.val * w k ^ c.val)]
  congr 1
  · simp only [toQ2, sum_config2, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    apply Finset.sum_congr rfl; intro a' _; apply Finset.sum_congr rfl; intro b' _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro b _
    ring
  · apply Finset.prod_congr rfl; intro k _
    split_ifs
    · rfl
    · simp [Fin.sum_univ_two]


def Pe : M4 := Matrix.diagonal (fun p => if p.1 = p.2 then 1 else 0)
def Po : M4 := Matrix.diagonal (fun p => if p.1 = p.2 then 0 else 1)
def Fe (u : ℂ) : M4 := fun p q =>
  if p = (0, 0) ∧ q = (1, 1) then u else if p = (1, 1) ∧ q = (0, 0) then star u else 0
def Fo (u : ℂ) : M4 := fun p q =>
  if p = (0, 1) ∧ q = (1, 0) then u else if p = (1, 0) ∧ q = (0, 1) then star u else 0

theorem Pe_mul_Pe : Pe * Pe = Pe := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Pe, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.diagonal_apply]

theorem Po_mul_Po : Po * Po = Po := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Po, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.diagonal_apply]

theorem Fe_mul_Fe {u : ℂ} (hu : star u * u = 1) : Fe u * Fe u = Pe := by
  have hu' : u * star u = 1 := by rw [mul_comm]; exact hu
  have h3 : u * (starRingEnd ℂ) u = 1 := hu'
  have h4 : (starRingEnd ℂ) u * u = 1 := hu
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Pe, Fe, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.diagonal_apply, hu, hu', h3, h4]

theorem Fo_mul_Fo {u : ℂ} (hu : star u * u = 1) : Fo u * Fo u = Po := by
  have hu' : u * star u = 1 := by rw [mul_comm]; exact hu
  have h3 : u * (starRingEnd ℂ) u = 1 := hu'
  have h4 : (starRingEnd ℂ) u * u = 1 := hu
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Po, Fo, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.diagonal_apply, hu, hu', h3, h4]

theorem Pe_mul_Fe (u : ℂ) : Pe * Fe u = Fe u := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Pe, Fe, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.diagonal_apply]

theorem Fe_mul_Pe (u : ℂ) : Fe u * Pe = Fe u := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Pe, Fe, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.diagonal_apply]

theorem Po_mul_Fo (u : ℂ) : Po * Fo u = Fo u := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Po, Fo, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.diagonal_apply]

theorem Fo_mul_Po (u : ℂ) : Fo u * Po = Fo u := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Po, Fo, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.diagonal_apply]

theorem even_mul_odd (c1 c2 c3 c4 u v : ℂ) :
    (c1 • Pe + c2 • Fe u) * (c3 • Po + c4 • Fo v) = 0 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Pe, Po, Fe, Fo, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.diagonal_apply]

theorem odd_mul_even (c1 c2 c3 c4 u v : ℂ) :
    (c3 • Po + c4 • Fo v) * (c1 • Pe + c2 • Fe u) = 0 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Pe, Po, Fe, Fo, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.diagonal_apply]

theorem Pe_add_Po : Pe + Po = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Pe, Po, Matrix.diagonal_apply, Matrix.one_apply]

theorem Pe_ct : Peᴴ = Pe := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Pe, Matrix.diagonal_apply]

theorem Po_ct : Poᴴ = Po := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Po, Matrix.diagonal_apply]

theorem Fe_ct (u : ℂ) : (Fe u)ᴴ = Fe u := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Fe]

theorem Fo_ct (u : ℂ) : (Fo u)ᴴ = Fo u := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Fo]

def phase (c : ℂ) : ℂ := if c = 0 then 1 else c / (‖c‖ : ℂ)

theorem phase_norm_mul (c : ℂ) : (‖c‖ : ℂ) * phase c = c := by
  unfold phase; split_ifs with h
  · simp [h]
  · have : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h)
    field_simp

theorem phase_norm (c : ℂ) : ‖phase c‖ = 1 := by
  unfold phase; split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_real, norm_norm]; exact div_self (norm_ne_zero_iff.mpr h)

theorem phase_star_mul (c : ℂ) : star (phase c) * phase c = 1 := by
  rw [Complex.star_def, Complex.conj_mul', phase_norm]; simp

theorem phase_star_norm (c : ℂ) : (‖c‖ : ℂ) * (starRingEnd ℂ) (phase c) = (starRingEnd ℂ) c := by
  have := congrArg (starRingEnd ℂ) (phase_norm_mul c)
  simpa [map_mul, Complex.conj_ofReal] using this

/-- 2-qubit Hamiltonian of a bond. -/
def kr (A B : Operator (Fin 2)) : M4 := Matrix.kroneckerMap (· * ·) A B

def h2 {n : ℕ} (b : Bond n) : M4 :=
  (-b.wz : ℂ) • kr DrezetGHZ.pauliZ DrezetGHZ.pauliZ + (b.wx : ℂ) • kr DrezetGHZ.pauliX DrezetGHZ.pauliX +
  (b.wy : ℂ) • kr DrezetGHZ.pauliY DrezetGHZ.pauliY + (b.wxy : ℂ) • kr DrezetGHZ.pauliX DrezetGHZ.pauliY +
  (b.wyx : ℂ) • kr DrezetGHZ.pauliY DrezetGHZ.pauliX

theorem bondHamiltonian_eq {n : ℕ} (b : Bond n) : bondHamiltonian b = emb b.left b.right (h2 b) := by
  simp only [bondHamiltonian, X, Y, Z, atSite_mul_emb b.distinct, h2, kr, emb_add, emb_smul]

def alpha {n : ℕ} (b : Bond n) : ℂ := (b.wx - b.wy : ℂ) - (b.wxy + b.wyx : ℂ) * Complex.I
def gam {n : ℕ} (b : Bond n) : ℂ := (b.wx + b.wy : ℂ) + (b.wxy - b.wyx : ℂ) * Complex.I

def h2dec {n : ℕ} (b : Bond n) : M4 :=
  (-b.wz : ℂ) • Pe + (‖alpha b‖ : ℂ) • Fe (phase (alpha b)) + (b.wz : ℂ) • Po +
    (‖gam b‖ : ℂ) • Fo (phase (gam b))

theorem h2_eq {n : ℕ} (b : Bond n) : h2 b = h2dec b := by
  have e1 := phase_norm_mul (alpha b)
  have e2 := phase_star_norm (alpha b)
  have e3 := phase_norm_mul (gam b)
  have e4 := phase_star_norm (gam b)
  simp only [alpha, gam] at e1 e2 e3 e4
  simp only [map_sub, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I] at e2 e4
  ext ⟨a, c⟩ ⟨d, e⟩
  fin_cases a <;> fin_cases c <;> fin_cases d <;> fin_cases e <;>
    simp [h2, h2dec, kr, Pe, Po, Fe, Fo, alpha, gam, DrezetGHZ.pauliX, DrezetGHZ.pauliY,
      DrezetGHZ.pauliZ, Matrix.diagonal_apply] <;>
    first | linear_combination -e1 | linear_combination -e2 | linear_combination -e3 | linear_combination -e4


theorem norm_alpha {n : ℕ} (b : Bond n) :
    ‖alpha b‖ = Real.sqrt ((b.wx - b.wy)^2 + (b.wxy + b.wyx)^2) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]; congr 1; simp [alpha]; ring

theorem norm_gam {n : ℕ} (b : Bond n) :
    ‖gam b‖ = Real.sqrt ((b.wx + b.wy)^2 + (b.wxy - b.wyx)^2) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]; congr 1; simp [gam]

theorem adm_bound {n : ℕ} {b : Bond n} (hb : b.Admissible) :
    ‖alpha b‖ + ‖gam b‖ ≤ 2 * b.wz ∧ 0 ≤ b.wz := by
  unfold Bond.Admissible at hb
  rw [← norm_alpha, ← norm_gam] at hb
  have := norm_nonneg (alpha b); have := norm_nonneg (gam b)
  constructor <;> linarith

theorem emb_diagonal {n : ℕ} {l r : Fin n} (hlr : l ≠ r) (d : Fin 2 × Fin 2 → ℂ) :
    emb l r (Matrix.diagonal d) = Matrix.diagonal (fun x => d (x l, x r)) := by
  ext x y
  simp only [emb, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨k, hk⟩ : ∃ k, x k ≠ y k := by
      by_contra hc; exact h (funext fun k => by_contra fun hk => hc ⟨k, hk⟩)
    by_cases hk2 : k = l ∨ k = r
    · rcases hk2 with rfl | rfl
      · simp [hk]
      · simp [hk]
    · rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk2, hk]), mul_zero]

theorem norm_diag_le {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i, ‖d i‖ ≤ c) : ‖(Matrix.diagonal d : Operator ι)‖ ≤ c := by
  rw [Matrix.l2_opNorm_diagonal]; exact (pi_norm_le_iff_of_nonneg hc).mpr h

theorem h2dec_ct {n : ℕ} (b : Bond n) : (h2dec b)ᴴ = h2dec b := by
  simp [h2dec, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Pe_ct, Po_ct, Fe_ct, Fo_ct]

theorem Fe_mul_Fo (u v : ℂ) : Fe u * Fo v = 0 := by
  have := even_mul_odd 0 1 0 1 u v; simpa using this

theorem Fo_mul_Fe (u v : ℂ) : Fo v * Fe u = 0 := by
  have := odd_mul_even 0 1 0 1 u v; simpa using this

theorem bond_basic_aux {n : ℕ} (b : Bond n) :
    (bondHamiltonian b).IsHermitian ∧
    (b.Admissible → 0 ≤ b.wz ∧ ‖bondHamiltonian b‖ ≤ 3 * b.wz) := by
  have hlr := b.distinct
  rw [bondHamiltonian_eq, h2_eq]
  refine ⟨?_, fun hb => ?_⟩
  · show (emb b.left b.right (h2dec b))ᴴ = _
    rw [emb_conjTranspose, h2dec_ct]
  obtain ⟨hag, hw⟩ := adm_bound hb
  refine ⟨hw, ?_⟩
  set G : M4 := (‖alpha b‖ : ℂ) • Fe (phase (alpha b)) + (‖gam b‖ : ℂ) • Fo (phase (gam b)) with hG
  have hsplit : h2dec b = (b.wz : ℂ) • Matrix.diagonal (fun p : Fin 2 × Fin 2 => if p.1 = p.2 then (-1 : ℂ) else 1) + G := by
    have : Matrix.diagonal (fun p : Fin 2 × Fin 2 => if p.1 = p.2 then (-1 : ℂ) else 1) = Po - Pe := by
      ext ⟨a, c⟩ ⟨d, e⟩
      fin_cases a <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> simp [Pe, Po, Matrix.diagonal_apply]
    rw [this, hG, h2dec]; module
  rw [hsplit, emb_add, emb_smul, emb_diagonal hlr]
  have hD : ‖(Matrix.diagonal (fun x : Config n => if (x b.left, x b.right).1 = (x b.left, x b.right).2 then (-1 : ℂ) else 1))‖ ≤ 1 :=
    norm_diag_le _ 1 zero_le_one (fun x => by split_ifs <;> simp)
  have hGG : Gᴴ * G = Matrix.diagonal (fun p : Fin 2 × Fin 2 => if p.1 = p.2 then ((‖alpha b‖ : ℂ))^2 else (‖gam b‖ : ℂ)^2) := by
    have hGc : Gᴴ = G := by
      simp [hG, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Fe_ct, Fo_ct]
    rw [hGc, hG]
    simp only [add_mul, mul_add, smul_mul_smul_comm, Fe_mul_Fe (phase_star_mul _), Fo_mul_Fo (phase_star_mul _),
      Fe_mul_Fo, Fo_mul_Fe, smul_zero, add_zero, zero_add]
    ext ⟨a, c⟩ ⟨d, e⟩
    fin_cases a <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> simp [Pe, Po, Matrix.diagonal_apply, sq]
  have hEG : ‖emb b.left b.right G‖ ≤ 2 * b.wz := by
    have h1 : ‖emb b.left b.right G‖ * ‖emb b.left b.right G‖ ≤ (2 * b.wz) * (2 * b.wz) := by
      rw [← CStarRing.norm_star_mul_self, Matrix.star_eq_conjTranspose, emb_conjTranspose, ← emb_mul hlr, hGG,
        emb_diagonal hlr]
      apply norm_diag_le _ _ (by positivity)
      intro x
      have ha := norm_nonneg (alpha b); have hg := norm_nonneg (gam b)
      split_ifs
      · rw [norm_pow, Complex.norm_real, norm_norm]; nlinarith
      · rw [norm_pow, Complex.norm_real, norm_norm]; nlinarith
    exact (mul_self_le_mul_self_iff (norm_nonneg _) (by linarith)).mpr h1
  calc ‖(b.wz : ℂ) • Matrix.diagonal _ + emb b.left b.right G‖
      ≤ ‖(b.wz : ℂ) • Matrix.diagonal (fun x : Config n => if (x b.left, x b.right).1 = (x b.left, x b.right).2 then (-1 : ℂ) else 1)‖ + ‖emb b.left b.right G‖ := norm_add_le _ _
    _ ≤ b.wz * 1 + 2 * b.wz := by
        gcongr
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hw]
        exact mul_le_mul_of_nonneg_left hD hw
    _ = 3 * b.wz := by ring


theorem Z_diag {n : ℕ} (i : Fin n) :
    Z i = Matrix.diagonal (fun x : Config n => if x i = 0 then (1:ℂ) else -1) := by
  ext x y
  simp only [Z, atSite, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h
    simp only [if_true, ite_self, Finset.prod_const_one, mul_one]
    generalize x i = a; fin_cases a <;> simp [DrezetGHZ.pauliZ]
  · rw [if_neg h]
    obtain ⟨k, hk⟩ : ∃ k, x k ≠ y k := by
      by_contra hc; exact h (funext fun k => by_contra fun hk => hc ⟨k, hk⟩)
    by_cases hki : k = i
    · subst hki
      have : DrezetGHZ.pauliZ (x k) (y k) = 0 := by
        revert hk; generalize x k = a; generalize y k = c
        fin_cases a <;> fin_cases c <;> simp [DrezetGHZ.pauliZ]
      rw [this, zero_mul]
    · rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hki, hk]), mul_zero]

theorem Z_herm {n : ℕ} (i : Fin n) : (Z i).IsHermitian := by
  rw [Z_diag]
  show (Matrix.diagonal _)ᴴ = _
  rw [Matrix.diagonal_conjTranspose]
  congr 1; funext x; by_cases hx : x i = 0 <;> simp [hx]

theorem Z_norm {n : ℕ} (i : Fin n) : ‖Z i‖ ≤ 1 := by
  rw [Z_diag]; exact norm_diag_le _ 1 zero_le_one (fun x => by split_ifs <;> simp)

theorem ham_cons {n : ℕ} (b : Bond n) (B : System n) :
    hamiltonian (b :: B) = bondHamiltonian b + hamiltonian B := by
  simp [hamiltonian]

theorem weight_cons {n : ℕ} (b : Bond n) (B : System n) :
    weight (b :: B) = b.wz + weight B := by
  simp [weight]

theorem ham_herm {n : ℕ} (B : System n) : (hamiltonian B).IsHermitian := by
  induction B with
  | nil => simpa [hamiltonian] using Matrix.isHermitian_zero
  | cons b B ih => rw [ham_cons]; exact (bond_basic_aux b).1.add ih

theorem ham_norm {n : ℕ} (B : System n) (hB : IsLeeYang B) :
    0 ≤ weight B ∧ ‖hamiltonian B‖ ≤ 3 * weight B := by
  induction B with
  | nil => simp [hamiltonian, weight]
  | cons b B ih =>
    have hb := (bond_basic_aux b).2 (hB b (by simp))
    obtain ⟨h1, h2⟩ := ih (fun b' hb' => hB b' (by simp [hb']))
    rw [ham_cons, weight_cons]
    refine ⟨by linarith [hb.1], ?_⟩
    calc ‖bondHamiltonian b + hamiltonian B‖ ≤ ‖bondHamiltonian b‖ + ‖hamiltonian B‖ := norm_add_le _ _
      _ ≤ 3 * b.wz + 3 * weight B := add_le_add hb.2 h2
      _ = 3 * (b.wz + weight B) := by ring

theorem field_basic_aux {n : ℕ} (B : System n) (h : ℝ) :
    (fieldHamiltonian B h).IsHermitian ∧
    (IsLeeYang B → 0 ≤ weight B ∧ (0 ≤ h → ‖fieldHamiltonian B h‖ ≤ gamma B h)) := by
  have hF : (fieldSum n).IsHermitian := by
    unfold fieldSum
    exact Finset.sum_induction _ (fun A : QOp n => A.IsHermitian) (fun A B hA hB => hA.add hB)
      Matrix.isHermitian_zero (fun i _ => Z_herm i)
  refine ⟨?_, fun hB => ?_⟩
  · show (hamiltonian B - (h : ℂ) • fieldSum n)ᴴ = hamiltonian B - (h : ℂ) • fieldSum n
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, (ham_herm B).eq, hF.eq]
    simp
  obtain ⟨hw, hn⟩ := ham_norm B hB
  refine ⟨hw, fun hh => ?_⟩
  have hFn : ‖fieldSum n‖ ≤ n := by
    unfold fieldSum
    calc ‖∑ i : Fin n, Z i‖ ≤ ∑ i : Fin n, ‖Z i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, (1:ℝ) := Finset.sum_le_sum (fun i _ => Z_norm i)
      _ = n := by simp
  unfold fieldHamiltonian gamma
  calc ‖hamiltonian B - (h : ℂ) • fieldSum n‖ ≤ ‖hamiltonian B‖ + ‖(h : ℂ) • fieldSum n‖ := norm_sub_le _ _
    _ ≤ 3 * weight B + h * n := by
      gcongr
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hh]
      exact mul_le_mul_of_nonneg_left hFn hh
    _ = 3 * weight B + n * h := by ring

end BondAux

theorem solution {n : ℕ} (B : LeeYangGap.SpectralGap.System n) (h : ℝ) :
    (fieldHamiltonian B h).IsHermitian ∧
    (IsLeeYang B → 0 ≤ weight B ∧ (0 ≤ h → ‖fieldHamiltonian B h‖ ≤ gamma B h)) :=
  BondAux.field_basic_aux B h
