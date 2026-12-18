-- Prove2me | solution 1 for GongMSD.construction_4_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:44:10.114262+00:00
-- url     : https://prove2.me/submissions/9876c557-1734-41ca-a635-79f304fd6b56

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

open GongMSD

namespace A19C411

abbrev F8 := BinField 3

theorem two_eq_zero : (2 : F8) = 0 := by
  have h11 : (1 : F8) + 1 = 0 := CharTwo.add_self_eq_zero 1
  rw [← h11]; norm_num

theorem card_F8 : Fintype.card F8 = 8 := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 3 (by norm_num)]; norm_num

/-- `F_8` contains a root of `X³ + X + 1`. -/
theorem exists_alpha : ∃ α : F8, α ^ 3 = α + 1 := by
  have h2 := two_eq_zero
  obtain ⟨x, hx0, hx1⟩ : ∃ x : F8, x ≠ 0 ∧ x ≠ 1 := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset F8) ⊆ {0, 1} := by
      intro x _
      by_cases hx : x = 0
      · simp [hx]
      · simp [h x hx]
    have := Finset.card_le_card hsub
    rw [Finset.card_univ, card_F8] at this
    have h' := Finset.card_le_two (a := (0 : F8)) (b := 1)
    omega
  have h7 : x ^ 7 = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one x hx0
    rwa [card_F8] at this
  have hfac : (x ^ 3 + x + 1) * (x ^ 3 + x ^ 2 + 1) = 0 := by
    have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
    have : (x - 1) * ((x ^ 3 + x + 1) * (x ^ 3 + x ^ 2 + 1)) = 0 := by
      linear_combination h7 + (x ^ 4 - x ^ 3) * h2
    exact (mul_eq_zero.mp this).resolve_left hx1'
  rcases mul_eq_zero.mp hfac with h | h
  · exact ⟨x, by linear_combination h - (x + 1) * h2⟩
  · refine ⟨x⁻¹, ?_⟩
    field_simp
    linear_combination (-1 : F8) * h + h2

/-! ### A computable model of `F_8`: bit `k` is the coefficient of `α^k` -/

def madd (a b : Fin 8) : Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7],
    ![1, 0, 3, 2, 5, 4, 7, 6],
    ![2, 3, 0, 1, 6, 7, 4, 5],
    ![3, 2, 1, 0, 7, 6, 5, 4],
    ![4, 5, 6, 7, 0, 1, 2, 3],
    ![5, 4, 7, 6, 1, 0, 3, 2],
    ![6, 7, 4, 5, 2, 3, 0, 1],
    ![7, 6, 5, 4, 3, 2, 1, 0]] a b

def mmul (a b : Fin 8) : Fin 8 :=
  ![![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 2, 3, 4, 5, 6, 7],
    ![0, 2, 4, 6, 3, 1, 7, 5],
    ![0, 3, 6, 5, 7, 4, 1, 2],
    ![0, 4, 3, 7, 6, 2, 5, 1],
    ![0, 5, 1, 4, 2, 7, 3, 6],
    ![0, 6, 7, 1, 5, 3, 2, 4],
    ![0, 7, 5, 2, 1, 6, 4, 3]] a b

def emb (α : F8) : Fin 8 → F8 :=
  ![0, 1, α, α + 1, α ^ 2, α ^ 2 + 1, α ^ 2 + α, α ^ 2 + α + 1]

theorem emb_add (α : F8) (a b : Fin 8) : emb α (madd a b) = emb α a + emb α b := by
  have h2 := two_eq_zero
  fin_cases a <;> fin_cases b <;> simp [madd, emb] <;> grind

section
variable (α : F8) (hα : α ^ 3 = α + 1)
include hα

theorem emb_mul (a b : Fin 8) : emb α (mmul a b) = emb α a * emb α b := by
  have h2 := two_eq_zero
  fin_cases a <;> fin_cases b <;> simp [mmul, emb] <;> grind

theorem emb_inj : Function.Injective (emb α) := by
  have h2 := two_eq_zero
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [emb] at h ⊢ <;> grind

theorem emb_bij : Function.Bijective (emb α) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨emb_inj α hα, by simp [card_F8]⟩

end

def mpowN (x : Fin 8) : ℕ → Fin 8
  | 0 => 1
  | n + 1 => mmul (mpowN x n) x

theorem emb_pow (α : F8) (hα : α ^ 3 = α + 1) (x : Fin 8) (n : ℕ) :
    emb α (mpowN x n) = emb α x ^ n := by
  induction n with
  | zero => simp [mpowN, emb]
  | succ n ih => rw [mpowN, emb_mul α hα, ih, pow_succ]

/-- exponents modulo the multiplicative order `7`, keeping `0` -/
def red (h : ℕ) : ℕ := if h = 0 then 0 else (h - 1) % 7 + 1

theorem red_lt (h : ℕ) : red h < 8 := by
  unfold red; split_ifs <;> omega

theorem pow_red (x : F8) (h : ℕ) : x ^ h = x ^ red h := by
  unfold red
  split_ifs with h0
  · rw [h0]
  · by_cases hx : x = 0
    · rw [hx, zero_pow h0, zero_pow (by omega)]
    · have h7 : x ^ 7 = 1 := by
        have := FiniteField.pow_card_sub_one_eq_one x hx
        rwa [card_F8] at this
      have e : h = 7 * ((h - 1) / 7) + ((h - 1) % 7 + 1) := by omega
      rw [e, pow_add, pow_mul, h7, one_pow, one_mul]
      congr 1
      omega



/-! ### Power sums over `F_8` and `F_8²` -/

def msum8 (f : Fin 8 → Fin 8) : Fin 8 := (List.finRange 8).foldr (fun i acc => madd (f i) acc) 0

theorem emb_foldr (α : F8) (f : Fin 8 → Fin 8) (l : List (Fin 8)) :
    emb α (l.foldr (fun i acc => madd (f i) acc) 0) = (l.map fun i => emb α (f i)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [List.foldr_cons, emb_add, ih]

theorem emb_msum8 (α : F8) (f : Fin 8 → Fin 8) : emb α (msum8 f) = ∑ i, emb α (f i) := by
  rw [msum8, emb_foldr, Fin.sum_univ_def]

theorem psum_model : ∀ r : Fin 8, msum8 (fun m => mpowN m r.val) = if r.val = 7 then 1 else 0 := by
  decide

theorem red_eq7 (n : ℕ) : red n = 7 ↔ (0 < n ∧ n % 7 = 0) := by
  simp only [red]
  by_cases h : n = 0
  · subst h; simp
  · rw [if_neg h]; omega

/-- `Σ_{x ∈ F_8} x^n = [n > 0 ∧ 7 ∣ n]` -/
theorem psum (n : ℕ) : ∑ x : F8, x ^ n = if 0 < n ∧ n % 7 = 0 then 1 else 0 := by
  obtain ⟨α, hα⟩ := exists_alpha
  have e1 : ∑ x : F8, x ^ n = ∑ x : F8, x ^ red n := Finset.sum_congr rfl fun x _ => pow_red x n
  rw [e1, ← (emb_bij α hα).sum_comp]
  simp only [← emb_pow α hα]
  rw [← emb_msum8]
  have := psum_model ⟨red n, red_lt n⟩
  simp only at this
  rw [this]
  have hr : red n = 7 ↔ (0 < n ∧ n % 7 = 0) := red_eq7 n
  by_cases h : red n = 7
  · rw [if_pos h, if_pos (hr.mp h)]; rfl
  · rw [if_neg h, if_neg (fun h' => h (hr.mpr h'))]; rfl

theorem psum2 (A B : ℕ) :
    ∑ p : F8 × F8, p.1 ^ A * p.2 ^ B =
      (if 0 < A ∧ A % 7 = 0 then 1 else 0) * (if 0 < B ∧ B % 7 = 0 then 1 else 0) := by
  rw [Fintype.sum_prod_type, ← psum A, ← psum B, Finset.sum_mul_sum]

/-! ### The Eq. (41) bridge for monomial matrices -/

def condE (e f g : ℕ × ℕ) : Prop :=
  (0 < 4 * e.1 + 2 * f.1 + g.1 ∧ (4 * e.1 + 2 * f.1 + g.1) % 7 = 0) ∧
    (0 < 4 * e.2 + 2 * f.2 + g.2 ∧ (4 * e.2 + 2 * f.2 + g.2) % 7 = 0)

instance (e f g : ℕ × ℕ) : Decidable (condE e f g) := by unfold condE; infer_instance

theorem ite01_eq (P Q : Prop) [Decidable P] [Decidable Q] :
    ((if P then (1 : F8) else 0) = if Q then 1 else 0) ↔ (P ↔ Q) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

theorem eq41_mono {m : ℕ} (R : Fin m → ℕ × ℕ) (k : ℕ) :
    Eq41 (fun a (p : F8 × F8) => evMon2 (R a) p) k ↔
      ∀ a b c, (condE (R a) (R b) (R c) ↔ (a = b ∧ b = c ∧ a.val < k)) := by
  unfold Eq41 TwistedTriorth
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun c => ?_
  have hs : ∑ i : F8 × F8, (fun _ => (1 : F8)) i * evMon2 (R a) i ^ 4 * evMon2 (R b) i ^ 2 *
      evMon2 (R c) i = if condE (R a) (R b) (R c) then 1 else 0 := by
    have e : ∀ i : F8 × F8, (fun _ => (1 : F8)) i * evMon2 (R a) i ^ 4 * evMon2 (R b) i ^ 2 *
        evMon2 (R c) i = i.1 ^ (4 * (R a).1 + 2 * (R b).1 + (R c).1) *
          i.2 ^ (4 * (R a).2 + 2 * (R b).2 + (R c).2) := by
      intro i; simp only [evMon2]; ring
    simp only [e]
    rw [psum2]
    unfold condE
    split_ifs <;> simp_all
  rw [hs]
  have hr : (if a = b ∧ b = c ∧ a.val < k then (fun _ => (1 : F8)) a else 0) =
      if a = b ∧ b = c ∧ a.val < k then 1 else 0 := by split_ifs <;> rfl
  rw [hr, ite01_eq]

def stab411 : Fin 5 → ℕ × ℕ := ![(0, 0), (1, 0), (0, 1), (2, 0), (0, 2)]

def Rgen {r : ℕ} (E : Fin r → ℕ × ℕ) : Fin (r + 5) → ℕ × ℕ := Fin.append E stab411

theorem mat411gen_eq {r : ℕ} (E : Fin r → ℕ × ℕ) :
    mat411gen (F := F8) E = fun a p => evMon2 (Rgen E a) p := by
  funext a p
  refine Fin.addCases (fun i => ?_) (fun j => ?_) a
  · simp only [mat411gen, Rgen, Fin.append_left]
  · simp only [mat411gen, Rgen, Fin.append_right, stab411]

def R411 (E : Fin 8 → ℕ × ℕ) (a : Fin 13) : ℕ × ℕ :=
  if h : a.val < 8 then E ⟨a.val, h⟩ else stab411 ⟨a.val - 8, by omega⟩

theorem mat411_eq (E : Fin 8 → ℕ × ℕ) : mat411 (F := F8) E = fun a p => evMon2 (R411 E a) p := by
  funext a p
  unfold mat411 R411
  split_ifs <;> rfl


/-! ### Full rank -/

def cN (N : ℕ) : Prop := 0 < N ∧ N % 7 = 0

instance (N : ℕ) : Decidable (cN N) := by unfold cN; infer_instance

theorem xgen_of (E : Fin 8 → ℕ × ℕ)
    (hE : ∀ a b : Fin 13, (cN ((R411 E b).1 + (7 - (R411 E a).1)) ∧ cN ((R411 E b).2 + (7 - (R411 E a).2)))
      ↔ b = a) : IsXGenerator (mat411 (F := F8) E) 8 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have hpt : ∀ p : F8 × F8, ∑ b, g b * mat411 E b p = 0 := by
    intro p
    have := congrFun hg p
    simpa [Finset.sum_apply] using this
  let D : F8 × F8 → F8 := fun p => p.1 ^ (7 - (R411 E a).1) * p.2 ^ (7 - (R411 E a).2)
  have : ∑ p : F8 × F8, (∑ b, g b * mat411 E b p) * D p = 0 := by simp [hpt]
  rw [← this]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have e : ∀ b, ∑ p : F8 × F8, g b * mat411 E b p * D p = if b = a then g b else 0 := by
    intro b
    have e1 : ∀ p : F8 × F8, g b * mat411 E b p * D p =
        g b * (p.1 ^ ((R411 E b).1 + (7 - (R411 E a).1)) * p.2 ^ ((R411 E b).2 + (7 - (R411 E a).2))) := by
      intro p; rw [mat411_eq]; simp only [evMon2, D]; ring
    simp only [e1, ← Finset.mul_sum, psum2]
    have := hE a b
    unfold cN at this
    by_cases hba : b = a
    · rw [if_pos hba, if_pos (this.mpr hba).1, if_pos (this.mpr hba).2]; ring
    · rw [if_neg hba]
      by_cases h1 : 0 < (R411 E b).1 + (7 - (R411 E a).1) ∧ ((R411 E b).1 + (7 - (R411 E a).1)) % 7 = 0
      · rw [if_pos h1, if_neg (fun h2 => hba (this.mp ⟨h1, h2⟩))]; ring
      · rw [if_neg h1]; ring
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-! ### Z-distance -/

theorem orth_span {F : Type*} [Field F] {ι : Type*} [Fintype ι] (v : ι → F) (S : Set (ι → F)) :
    IsOrthTo v (Submodule.span F S) ↔ ∀ w ∈ S, v ⬝ᵥ w = 0 := by
  constructor
  · intro h w hw; exact h w (Submodule.subset_span hw)
  · intro h w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]

/-- three distinct points: the rows `1, x, y, x², y²` kill no nonzero combination -/
theorem three_pt (a b c xp xq xr yp yq yr : F8) (hpq : ¬ (xp = xq ∧ yp = yq))
    (hpr : ¬ (xp = xr ∧ yp = yr)) (hqr : ¬ (xq = xr ∧ yq = yr))
    (e1 : a + b + c = 0) (ex : a * xp + b * xq + c * xr = 0) (ey : a * yp + b * yq + c * yr = 0)
    (ex2 : a * xp ^ 2 + b * xq ^ 2 + c * xr ^ 2 = 0) (ey2 : a * yp ^ 2 + b * yq ^ 2 + c * yr ^ 2 = 0) :
    a = 0 := by
  by_cases hqr' : xq = xr
  · by_cases hpq' : xp = xq
    · -- all x equal: Vandermonde in y
      have hy1 : yp ≠ yq := fun h => hpq ⟨hpq', h⟩
      have hy2 : yp ≠ yr := fun h => hpr ⟨hpq'.trans hqr', h⟩
      have : a * ((yp - yq) * (yp - yr)) = 0 := by
        linear_combination ey2 - (yq + yr) * ey + yq * yr * e1
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · rcases mul_eq_zero.mp h with h' | h'
        · exact absurd (sub_eq_zero.mp h') hy1
        · exact absurd (sub_eq_zero.mp h') hy2
    · have : a * (xp - xq) = 0 := by
        rw [← hqr'] at ex; linear_combination ex - xq * e1
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp h) hpq'
  · by_cases hpq' : xp = xq
    · have hc : c * (xr - xp) = 0 := by
        rw [hpq'] at ex ⊢; linear_combination ex - xq * e1
      have hc0 : c = 0 := by
        rcases mul_eq_zero.mp hc with h | h
        · exact h
        · exact absurd (hpq'.symm.trans (sub_eq_zero.mp h).symm) hqr'
      have hy1 : yp ≠ yq := fun h => hpq ⟨hpq', h⟩
      have : a * (yp - yq) = 0 := by
        rw [hc0] at e1 ey; linear_combination ey - yq * e1
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp h) hy1
    · by_cases hpr' : xp = xr
      · have hb : b * (xq - xp) = 0 := by
          rw [hpr'] at ex ⊢; linear_combination ex - xr * e1
        have hb0 : b = 0 := by
          rcases mul_eq_zero.mp hb with h | h
          · exact h
          · exact absurd (sub_eq_zero.mp h) (fun h' => hpq' h'.symm)
        have hy1 : yp ≠ yr := fun h => hpr ⟨hpr', h⟩
        have : a * (yp - yr) = 0 := by
          rw [hb0] at e1 ey; linear_combination ey - yr * e1
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · exact absurd (sub_eq_zero.mp h) hy1
      · have : a * ((xp - xq) * (xp - xr)) = 0 := by
          linear_combination ex2 - (xq + xr) * ex + xq * xr * e1
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · rcases mul_eq_zero.mp h with h' | h'
          · exact absurd (sub_eq_zero.mp h') hpq'
          · exact absurd (sub_eq_zero.mp h') hpr'

theorem low_gen (v : F8 × F8 → F8) (h1 : ∑ p, v p = 0) (hx : ∑ p, v p * p.1 = 0)
    (hy : ∑ p, v p * p.2 = 0) (hx2 : ∑ p, v p * p.1 ^ 2 = 0) (hy2 : ∑ p, v p * p.2 ^ 2 = 0)
    (hw : hammingNorm v ≤ 3) : v = 0 := by
  classical
  set s := Finset.univ.filter (fun p => v p ≠ 0) with hs
  have hcard : s.card ≤ 3 := by
    have : hammingNorm v = s.card := by rw [hammingNorm]
    omega
  have hsum : ∀ f : F8 × F8 → F8, ∑ p, v p * f p = ∑ p ∈ s, v p * f p := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => v p ≠ 0)]
    have e1 : ∑ p ∈ Finset.univ.filter (fun p => ¬ v p ≠ 0), v p * f p = 0 :=
      Finset.sum_eq_zero fun p hp => by
        simp only [Finset.mem_filter, not_not] at hp; rw [hp.2, zero_mul]
    rw [e1, add_zero]
  have hmem : ∀ p, p ∈ s → v p ≠ 0 := fun p hp => by simpa [hs] using hp
  have h1' := h1
  have hx' := hx
  have hy' := hy
  have hx2' := hx2
  have hy2' := hy2
  rw [show ∑ p, v p = ∑ p, v p * (fun _ => (1 : F8)) p by simp] at h1'
  rw [hsum] at h1' hx' hy' hx2' hy2'
  funext p0
  simp only [Pi.zero_apply]
  by_contra hp0
  have hp0s : p0 ∈ s := by simp [hs, hp0]
  interval_cases hc : s.card
  · rw [Finset.card_eq_zero.mp hc] at hp0s; simp at hp0s
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
    rw [hp, Finset.sum_singleton] at h1'
    have : v p = 0 := by simpa using h1'
    exact hmem p (by rw [hp]; simp) this
  · obtain ⟨p, q, hpq, hpq'⟩ := Finset.card_eq_two.mp hc
    rw [hpq', Finset.sum_pair hpq] at h1' hx' hy'
    simp only [mul_one] at h1'
    have ha : v p * (p.1 - q.1) = 0 := by linear_combination hx' - q.1 * h1'
    have hb : v p * (p.2 - q.2) = 0 := by linear_combination hy' - q.2 * h1'
    have hvp : v p ≠ 0 := hmem p (by rw [hpq']; simp)
    apply hpq
    exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left hvp))
      (sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left hvp))
  · obtain ⟨p, q, r, hpq, hpr, hqr, hpqr⟩ := Finset.card_eq_three.mp hc
    have hins : p ∉ ({q, r} : Finset (F8 × F8)) := by simp [hpq, hpr]
    rw [hpqr, Finset.sum_insert hins, Finset.sum_pair hqr] at h1' hx' hy' hx2' hy2'
    simp only [mul_one] at h1'
    have hvp : v p ≠ 0 := hmem p (by rw [hpqr]; simp)
    apply hvp
    refine three_pt (v p) (v q) (v r) p.1 q.1 r.1 p.2 q.2 r.2
      (fun h => hpq (Prod.ext h.1 h.2)) (fun h => hpr (Prod.ext h.1 h.2))
      (fun h => hqr (Prod.ext h.1 h.2)) ?_ ?_ ?_ ?_ ?_
    · linear_combination h1'
    · linear_combination hx'
    · linear_combination hy'
    · linear_combination hx2'
    · linear_combination hy2'

theorem low411 (E : Fin 8 → ℕ × ℕ) (v : F8 × F8 → F8)
    (hS : IsOrthTo v (stabSpace (mat411 (F := F8) E) 8))
    (hL : ¬ IsOrthTo v (rowSpace (mat411 (F := F8) E))) : 4 ≤ hammingNorm v := by
  have hrow : ∀ a : Fin 13, 8 ≤ a.val → ∑ p, v p * mat411 E a p = 0 := by
    intro a ha
    have := hS (mat411 E a) (Submodule.subset_span ⟨a, ha, rfl⟩)
    simpa [dotProduct] using this
  have r8 := hrow 8 (by decide)
  have r9 := hrow 9 (by decide)
  have r10 := hrow 10 (by decide)
  have r11 := hrow 11 (by decide)
  have r12 := hrow 12 (by decide)
  simp only [mat411_eq, R411, evMon2, stab411] at r8 r9 r10 r11 r12
  simp at r8 r9 r10 r11 r12
  by_contra hlt
  push Not at hlt
  have hv0 := low_gen v r8 r9 r10 r11 r12 (by omega)
  apply hL
  rw [hv0]; intro w _; simp

def P4 : Finset (F8 × F8) := {(0, 0), (1, 0), (0, 1), (1, 1)}

theorem P4_sum (f : F8 × F8 → F8) : ∑ p ∈ P4, f p = f (0, 0) + f (1, 0) + f (0, 1) + f (1, 1) := by
  have h01 : (0 : F8) ≠ 1 := zero_ne_one
  unfold P4
  rw [Finset.sum_insert (by simp [h01]), Finset.sum_insert (by simp [h01]),
    Finset.sum_pair (by simp [h01])]
  ring

theorem zdist411 (E : Fin 8 → ℕ × ℕ) (hlog : ∀ t, 1 ≤ (E t).1 ∧ 1 ≤ (E t).2) :
    zDistance (mat411 (F := F8) E) 8 = 4 := by
  unfold zDistance zDistanceOf
  have h2 := two_eq_zero
  let v0 : F8 × F8 → F8 := fun p => if p ∈ P4 then 1 else 0
  have hdot : ∀ a : Fin 13, v0 ⬝ᵥ mat411 E a = ∑ p ∈ P4, mat411 E a p := by
    intro a
    unfold dotProduct
    simp only [v0, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  apply le_antisymm
  · refine iInf_le_of_le v0 (iInf_le_of_le ?_ (iInf_le_of_le ?_ ?_))
    · unfold stabSpace; rw [orth_span]; rintro _ ⟨a, ha, rfl⟩
      rw [hdot, P4_sum]
      simp only [mat411_eq, R411, evMon2]
      fin_cases a <;> simp [stab411] at ha ⊢ <;>
        first | linear_combination h2 | linear_combination (2 : F8) * h2
    · intro h
      have := h (mat411 E 0) (Submodule.subset_span ⟨0, rfl⟩)
      rw [hdot, P4_sum] at this
      have hR : R411 E 0 = E 0 := rfl
      simp only [mat411_eq, hR, evMon2] at this
      obtain ⟨h1, h2'⟩ := hlog 0
      rw [zero_pow (by omega : (E 0).1 ≠ 0), zero_pow (by omega : (E 0).2 ≠ 0)] at this
      simp at this
    · have hsub : (Finset.univ.filter fun p => v0 p ≠ 0) ⊆ P4 := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, v0] at hp
        by_contra hc; exact hp (if_neg hc)
      have : hammingNorm v0 ≤ 4 := by
        unfold hammingNorm
        exact (Finset.card_le_card hsub).trans (Finset.card_le_card (le_refl _) |>.trans (by
          unfold P4; exact Finset.card_le_four))
      exact_mod_cast this
  · exact le_iInf fun w => le_iInf fun a => le_iInf fun b => by exact_mod_cast low411 E w a b


/-! ### Single, pair and triple compatibility -/

theorem restrict {r s : ℕ} (E : Fin r → ℕ × ℕ) (E' : Fin s → ℕ × ℕ) (ψ : Fin s → Fin r)
    (hψ : Function.Injective ψ) (hE : ∀ t, E' t = E (ψ t))
    (hm : ∀ a b c : Fin (r + 5), (condE (Rgen E a) (Rgen E b) (Rgen E c) ↔ (a = b ∧ b = c ∧ a.val < r))) :
    ∀ a b c : Fin (s + 5), (condE (Rgen E' a) (Rgen E' b) (Rgen E' c) ↔ (a = b ∧ b = c ∧ a.val < s)) := by
  let φ : Fin (s + 5) → Fin (r + 5) :=
    Fin.addCases (fun t => Fin.castAdd 5 (ψ t)) (fun j => Fin.natAdd r j)
  have hφE : ∀ a, Rgen E' a = Rgen E (φ a) := by
    intro a
    refine Fin.addCases (fun t => ?_) (fun j => ?_) a
    · simp only [φ, Rgen, Fin.addCases_left, Fin.append_left, hE]
    · simp only [φ, Rgen, Fin.addCases_right, Fin.append_right]
  have hφval : ∀ a : Fin (s + 5), (φ a).val = if h : a.val < s then (ψ ⟨a.val, h⟩).val else r + (a.val - s) := by
    intro a
    refine Fin.addCases (fun t => ?_) (fun j => ?_) a
    · simp [φ]
    · simp [φ]
  have hφinj : Function.Injective φ := by
    intro a b hab
    have hv := congrArg Fin.val hab
    rw [hφval, hφval] at hv
    apply Fin.ext
    by_cases ha : a.val < s <;> by_cases hb : b.val < s <;> simp only [ha, hb, dite_true, dite_false] at hv
    · have := hψ (Fin.ext hv); simpa using congrArg Fin.val this
    · have := (ψ ⟨a.val, ha⟩).isLt; omega
    · have := (ψ ⟨b.val, hb⟩).isLt; omega
    · omega
  have hφlt : ∀ a : Fin (s + 5), (φ a).val < r ↔ a.val < s := by
    intro a
    rw [hφval]
    by_cases ha : a.val < s
    · simp only [ha, dite_true, iff_true]; exact (ψ _).isLt
    · simp only [ha, dite_false, iff_false]; omega
  intro a b c
  rw [hφE, hφE, hφE, hm]
  simp only [hφinj.eq_iff, hφlt]

def singleOK (e : ℕ × ℕ) : Prop :=
  ∀ a b c : Fin (1 + 5), (condE (Rgen (fun _ : Fin 1 => e) a) (Rgen (fun _ : Fin 1 => e) b)
    (Rgen (fun _ : Fin 1 => e) c) ↔ (a = b ∧ b = c ∧ a.val < 1))

instance (e : ℕ × ℕ) : Decidable (singleOK e) := by unfold singleOK; infer_instance

def pairOK (e f : ℕ × ℕ) : Prop :=
  ∀ a b c : Fin (2 + 5), (condE (Rgen ![e, f] a) (Rgen ![e, f] b) (Rgen ![e, f] c) ↔
    (a = b ∧ b = c ∧ a.val < 2))

instance (e f : ℕ × ℕ) : Decidable (pairOK e f) := by unfold pairOK; infer_instance

def cl : Fin 29 → ℕ × ℕ :=
  ![(1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6),
    (3, 1), (3, 2), (3, 4), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (5, 1), (5, 2), (5, 4),
    (5, 5), (6, 1), (6, 2), (6, 4), (6, 6)]

set_option maxRecDepth 100000 in
theorem cl_spec : ∀ e : Fin 6 × Fin 6, singleOK (e.1.val + 1, e.2.val + 1) →
    ∃ i, cl i = (e.1.val + 1, e.2.val + 1) := by
  decide +kernel

def C2N : ℕ := 7208006873034235974073705348976581298667304767428928802056067054288138457235665334228871762542315847902168301912012608042868414067858760745875013086445143775245959753399992334934980131038524157815911437936406741500216788112237054639115062136810629492714

def C3N : ℕ := 3080593402823291978356170764974830958408939102057342239599267830566128059118398958073562121365596875536872484394297362137359054246789784154998666060371615719655169140687338208468937251861277599112926994026575772032279108259633358552202246102245064636103416524935367359521101749550040715043029978260310017392873143020994822943505830063067097432439541310483481210426108555313540962834527021064427857798769706309559137117222520939964172179464916213576812751557311535379577144715377245465017414912029569636911639838554792601494526493218284803639758156091638865741737247930527166684724107853811969583021034142232439247051462677149587584619450967946825376416274043255253883582534813322457321524901235048714552067314527850143192469196399348838461145780643468296254814364936432846950569272793021567408469324326158750744466589732639923962892638159153894523932143103727291099048017796455873611847119271242705002450335994586454955512972871513173026073603924843593871398297650652108354752691914920465272258383656139219752551514834335894560022860795261509422800727681138822207867723917593922035406288172881579830429534171601486779736362088786929878235238788324890436996875673189889618831312383580711780965230757012130158218274529776646995008463675361072716123729644586521603583215843760998222537356074554767628168133870226641964318796338103870784286548582283485280326526894034439210583070185434555139641112593511906164276903083053470261616051813407444861100087624253396212244141978916052831321947165734320223366640055809671766261505681500845666872874073249540311717040217806810168488931300140419730225539862214777260884224597243765493494925572485374218423433774472579294071274210277684669635847151802020719284403333038199448794795750988816522415190890936257416936038798577622415180528659699410460931896838592453008692392438192200199050639551923924123827992389591866538562767508882640688993811189582150701523841093621555892886762957633966716094552938548750114166787120178126644512210733003343830377529303895303950065118081199348001957601821942665521249132675640365792212486296595513131987885771584178336615748423507006228937413212581408735775430984354433494631309913755523401982039246971033746788574308123410431881298426844325441956841728023322184334929521237690420446789835642302494936120222725812261159718481395210667032320466636841169955412209605720165831568916323344396381611240931294696642708587037276700489878467853348668139193172020313989654597422276259059276989741159739488962226642506852864478889664685214240371540335262550744744242830249607608677029581512119753129876638504036439093092903117834254181006814544519364345409578479810657182709109452122624076796900735020962649382238443001254122839825945938445241649491976820317107027911511990088914304687306270759403986381426027236867185288785914279928905122680104551753936277149111106224997462800203963424618154434382845571558610845615220820040161549871123352404646587925953457354610524131662708631453569844023972378702133152900236289519396410276320226191968947773846443767397113372871001909969380530954908311311120746135568403572014001342467807985965009822094244961892873032272503925044100798735466797981077780117596080972764242007521330113292409659604476012168174479537060784189339063108832361251633714804704977472401039722539180294042038939050081240993292339259250837784898133199470608373524320049015245740369638114398394327097777440531542964414287640338518447743107566279421238235067618186346896550519575011389911417723704065453302532267837827036649197723823640097682633432594055561794922642865348515808206415986391471336173974467769982866859184397993805922918246721369973332976351177703044191502775406167313299618289270589434776992064942151042301072345355179756987893136449881724696880781177833224027140024597508330996868465887460228084366031032710184573175229340807378576759645224158499430627079412824692737330588284437885362829530860331223899137807940813402996169264451920147864626022233169954121728500656385474932279841500128349225107902742050787605549369631982968321962616308992996905318380629788780679298498800400496320463092874697791445694165146273251084098584429363901463258364020428249706263779303521700207190690936634382717772877899584928193218096640172014683189144981465129747316646295993786449104948164638023470294274168412314225611014433577447339521410423917958717530115507733120543889175687870716314727883502084547743711272801797917668086371011729038474519709491907389108518969564899514788076042103856250118049956826796656882350861263078553146393739196483455813331837871533571909839854880428776549727849900691763889443928136576859286888800317883368881905210156751865770547682249031095486672647059576235327085014902464179870331704483890414168900512869456245820486896932775224648584988441562062554030713757320374564737211888107753599135486924150912880223557427744336304361304396015128305356183096639807756923089485587392924193576362380865747804257654105896063662683605873410068280024266712418268428185038722783324776799931672317747512732375367014647735149817388293458241381998216289745566066581267883535338086909798850838713523542475367381786802731717734769568384605240304279396278992034563801151482798520445682171579112909486292500657987339676821310475102648883175929719058668955749131969251291668573638315866480627166334400723545125312308454448852916463227188292943412851020820471237612024323113105149910173606428153635042252174658679635089430640451370851050323739270980081770737095217069142429014587659492293366215937784017443507844382132967666863711074685964943619684649399326390008822047467122844349822120274253253846300524412801819260902540248841042284499159527845538966488352599240830111908758056506021189682998150194808191047682760873864129003412554175257065569949791921786680942019987703607813498159504644874983906210526697897478656004943776238800857121138424887983165507335082162043529032972895030396666349347198947990290934662864221693634945043110314901890085956034923708230567765071182554589010075202083214283697054970211908825545905567819377543939585240491252020638600780583675703608684991203546825083981026080973221192762110766884217738677188224741111687162270774846331816702466389411794452749307797150436397859675512372946877449567589577719326738335091294573267657010445329207554209656466624273100703366480386636968778889549300315825466080396805691714782283033787266449102914996810293349623688739169360642444732061621537071019660946015935413971105656956834264677675206752364777645770764154894926474377464027706117947011726488076593842162470213312034877874676163814384135854342482296771065020046700761501110166006196503067434165524473531400877450839104808033951634221252826276791107647086851994680051811096092921601147352150659713690856325806461105021754423112901348407340984887395184411362377006540783106070093998990128777494048704359737549040306028543082799688408688714524224364169916546461563812778410191206075852291608530480713861396258110816072454505659187380294994474671070316906601666885002761883602265835037855658817861872301464226690942716735482425053646046357216013016422265742320026211289784734731536408660224394109740192959322761884356287621869587074144994105970127228676544693077041605306026887501387239888127198785322279667188830035544546122679273167673809056111894736170570041375643354312273491536462608959148067466000428016688983575527077969920

def c2 (i j : Fin 29) : Bool := Nat.testBit C2N (29 * i.val + j.val)

def c3 (i j k : Fin 29) : Bool := Nat.testBit C3N (841 * i.val + 29 * j.val + k.val)

set_option maxRecDepth 100000 in
theorem c2_spec : ∀ i j : Fin 29, c2 i j = true ∨ ¬ pairOK (cl i) (cl j) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c3_spec : ∀ i j k : Fin 29, c3 i j k = true ∨ i = j ∨ j = k ∨ i = k ∨
    condE (cl i) (cl j) (cl k) ∨ condE (cl i) (cl k) (cl j) ∨ condE (cl j) (cl i) (cl k) ∨
    condE (cl j) (cl k) (cl i) ∨ condE (cl k) (cl i) (cl j) ∨ condE (cl k) (cl j) (cl i) := by
  decide +kernel

/-! ### The exhaustive search -/

def allPairs (l : List (Fin 29)) (p : Fin 29 → Fin 29 → Bool) : Bool :=
  match l with
  | [] => true
  | a :: rest => rest.all (p a) && allPairs rest p

/-- extension test; `cur` lists the chosen indices, most recent first -/
def okExt (cur : List (Fin 29)) (i : Fin 29) : Bool :=
  (match cur with
    | [] => true
    | l :: _ => decide (l < i)) && cur.all (fun j => c2 j i) && allPairs cur (fun a b => c3 a b i)

def allExt : ℕ → List (Fin 29) → (List (Fin 29) → Bool) → Bool
  | 0, cur, final => final cur
  | n + 1, cur, final => (List.finRange 29).all (fun i => !okExt cur i || allExt n (i :: cur) final)

def finalCheck (l : List (Fin 29)) : Bool :=
  (l = [24, 21, 20, 16, 11, 10, 4, 1] || l = [18, 17, 16, 14, 12, 9, 7, 2] ||
    l = [27, 26, 24, 22, 21, 9, 6, 4]) && (List.finRange 29).all (fun i => !okExt l i)

theorem search_bool : allExt 8 [] finalCheck = true := by decide +kernel

def validList : List (Fin 29) → Prop
  | [] => True
  | i :: l => validList l ∧ okExt l i = true

theorem allExt_sound : ∀ (n : ℕ) (cur : List (Fin 29)) (final : List (Fin 29) → Bool),
    allExt n cur final = true → ∀ ext : List (Fin 29), ext.length = n → validList (ext ++ cur) →
      final (ext ++ cur) = true := by
  intro n
  induction n with
  | zero =>
    intro cur final h ext hlen _
    rw [List.length_eq_zero_iff] at hlen
    subst hlen; simpa [allExt] using h
  | succ n ih =>
    intro cur final h ext hlen hv
    obtain ⟨ext', i, rfl⟩ : ∃ ext' i, ext = ext' ++ [i] := by
      rcases List.eq_nil_or_concat ext with h0 | ⟨L, b, hb⟩
      · subst h0; simp at hlen
      · exact ⟨L, b, by rw [hb, List.concat_eq_append]⟩
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
    have hv' : validList (ext' ++ (i :: cur)) := by simpa using hv
    have hsuf : ∀ (e : List (Fin 29)) (c : List (Fin 29)), validList (e ++ c) → validList c := by
      intro e c hec
      induction e with
      | nil => simpa using hec
      | cons x e ihe => exact ihe hec.1
    have hic := hsuf ext' _ hv'
    have hstep : allExt n (i :: cur) final = true := by
      simp only [allExt, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
        Bool.not_eq_eq_eq_not, Bool.not_true] at h
      rcases h i with h1 | h1
      · rw [hic.2] at h1; exact absurd h1 (by decide)
      · exact h1
    have := ih (i :: cur) final hstep ext' hlen hv'
    simpa using this

theorem allPairs_of (l : List (Fin 29)) (p : Fin 29 → Fin 29 → Bool) (hl : l.Nodup)
    (hp : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → p x y = true) : allPairs l p = true := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [allPairs, Bool.and_eq_true, List.all_eq_true]
    rw [List.nodup_cons] at hl
    refine ⟨fun y hy => hp a (by simp) y (by simp [hy]) (fun h => hl.1 (h ▸ hy)), ih hl.2 ?_⟩
    intro x hx y hy hxy
    exact hp x (by simp [hx]) y (by simp [hy]) hxy

theorem valid_of (L : List (Fin 29)) (hsort : L.Pairwise (· > ·))
    (hc2 : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → c2 x y = true)
    (hc3 : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, x ≠ y → y ≠ z → x ≠ z → c3 x y z = true) : validList L := by
  induction L with
  | nil => trivial
  | cons i l ih =>
    rw [List.pairwise_cons] at hsort
    refine ⟨ih hsort.2 (fun x hx y hy => hc2 x (by simp [hx]) y (by simp [hy]))
      (fun x hx y hy z hz => hc3 x (by simp [hx]) y (by simp [hy]) z (by simp [hz])), ?_⟩
    have hnd : l.Nodup := (List.Pairwise.imp (fun h => ne_of_gt h) hsort.2)
    simp only [okExt, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · cases l with
      | nil => rfl
      | cons b rest => simp only [decide_eq_true_eq]; exact hsort.1 b (by simp)
    · intro j hj
      exact hc2 j (by simp [hj]) i (by simp) (ne_of_lt (hsort.1 j hj))
    · refine allPairs_of l _ hnd ?_
      intro x hx y hy hxy
      exact hc3 x (by simp [hx]) y (by simp [hy]) i (by simp) hxy (ne_of_lt (hsort.1 y hy))
        (ne_of_lt (hsort.1 x hx))


theorem suffix_valid : ∀ (k : ℕ) (L : List (Fin 29)), validList L → validList (L.drop k) := by
  intro k
  induction k with
  | zero => intro L h; simpa using h
  | succ k ih =>
    intro L h
    cases L with
    | nil => simpa using h
    | cons x l => simpa using ih l h.1

/-! ### Assembly -/

theorem eq41_411 (E : Fin 8 → ℕ × ℕ)
    (h : ∀ a b c : Fin 13, (condE (R411 E a) (R411 E b) (R411 E c) ↔ (a = b ∧ b = c ∧ a.val < 8))) :
    Eq41 (mat411 (F := F8) E) 8 := by
  rw [mat411_eq]; exact (eq41_mono (R411 E) 8).mpr h

def singleSet : Finset (Fin 6 × Fin 6) := Finset.univ.filter fun e => singleOK (e.1.val + 1, e.2.val + 1)

set_option maxRecDepth 100000 in
theorem singleSet_card : singleSet.card = 29 := by decide +kernel

open Classical in
theorem count29 : (Finset.univ.filter fun e : Fin 6 × Fin 6 =>
    Eq41 (mat411gen (F := F8) (r := 1) fun _ => (e.1.val + 1, e.2.val + 1)) 1).card = 29 := by
  rw [← singleSet_card]
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, singleSet]
  rw [mat411gen_eq, eq41_mono]
  rfl

open Classical in
theorem maximal : ∀ (r : ℕ) (E : Fin r → ℕ × ℕ), Function.Injective E →
    (∀ t, 1 ≤ (E t).1 ∧ (E t).1 ≤ 6 ∧ 1 ≤ (E t).2 ∧ (E t).2 ≤ 6) →
    Eq41 (mat411gen (F := F8) E) r →
      r ≤ 8 ∧ (r = 8 → Set.range E ∈ ({Set.range exps55, Set.range exps56, Set.range exps57} :
        Set (Set (ℕ × ℕ)))) := by
  intro r E hinj hrange hEq
  rw [mat411gen_eq, eq41_mono] at hEq
  have hm := hEq
  have hsingle : ∀ t, singleOK (E t) := fun t =>
    restrict E (fun _ => E t) (fun _ => t) (fun a b _ => Subsingleton.elim a b) (fun _ => rfl) hm
  have hpair : ∀ t t', t ≠ t' → pairOK (E t) (E t') := by
    intro t t' htt
    refine restrict E ![E t, E t'] ![t, t'] ?_ ?_ hm
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    · intro u; fin_cases u <;> rfl
  have hcond : ∀ t t' t'', t ≠ t' → ¬ condE (E t) (E t') (E t'') := by
    intro t t' t'' h h'
    have := (hm (Fin.castAdd 5 t) (Fin.castAdd 5 t') (Fin.castAdd 5 t'')).mp
      (by simpa only [Rgen, Fin.append_left] using h')
    exact h (Fin.castAdd_injective _ _ this.1)
  have hcond' : ∀ t t' t'', t' ≠ t'' → ¬ condE (E t) (E t') (E t'') := by
    intro t t' t'' h h'
    have := (hm (Fin.castAdd 5 t) (Fin.castAdd 5 t') (Fin.castAdd 5 t'')).mp
      (by simpa only [Rgen, Fin.append_left] using h')
    exact h (Fin.castAdd_injective _ _ this.2.1)
  have hex : ∀ t, ∃ i, cl i = E t := by
    intro t
    obtain ⟨h1, h2, h3, h4⟩ := hrange t
    have he : E t = ((⟨(E t).1 - 1, by omega⟩ : Fin 6).val + 1, (⟨(E t).2 - 1, by omega⟩ : Fin 6).val + 1) := by
      ext <;> simp <;> omega
    obtain ⟨i, hi⟩ := cl_spec (⟨(E t).1 - 1, by omega⟩, ⟨(E t).2 - 1, by omega⟩) (by rw [← he]; exact hsingle t)
    exact ⟨i, by rw [hi, ← he]⟩
  choose idx hidx using hex
  have hidx_inj : Function.Injective idx := by
    intro t t' h; apply hinj; rw [← hidx, ← hidx, h]
  have hc2 : ∀ t t', t ≠ t' → c2 (idx t) (idx t') = true := by
    intro t t' h
    rcases c2_spec (idx t) (idx t') with h' | h'
    · exact h'
    · rw [hidx, hidx] at h'; exact absurd (hpair t t' h) h'
  have hc3 : ∀ t t' t'', t ≠ t' → t' ≠ t'' → t ≠ t'' → c3 (idx t) (idx t') (idx t'') = true := by
    intro t t' t'' h1 h2 h3
    rcases c3_spec (idx t) (idx t') (idx t'') with h | h | h | h | h | h | h | h | h | h
    · exact h
    · exact absurd (hidx_inj h) h1
    · exact absurd (hidx_inj h) h2
    · exact absurd (hidx_inj h) h3
    · rw [hidx, hidx, hidx] at h; exact absurd h (hcond _ _ _ h1)
    · rw [hidx, hidx, hidx] at h; exact absurd h (hcond _ _ _ h3)
    · rw [hidx, hidx, hidx] at h; exact absurd h (hcond _ _ _ (Ne.symm h1))
    · rw [hidx, hidx, hidx] at h; exact absurd h (hcond _ _ _ h2)
    · rw [hidx, hidx, hidx] at h; exact absurd h (hcond _ _ _ (Ne.symm h3))
    · rw [hidx, hidx, hidx] at h; exact absurd h (hcond _ _ _ (Ne.symm h2))
  set T : Finset (Fin 29) := Finset.univ.image idx with hT
  have hTcard : T.card = r := by
    rw [hT, Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_fin]
  set L : List (Fin 29) := T.sort (· ≥ ·) with hL
  have hLlen : L.length = r := by rw [hL, Finset.length_sort, hTcard]
  have hLmem : ∀ x, x ∈ L ↔ x ∈ T := fun x => Finset.mem_sort _
  have hLnd : L.Nodup := Finset.sort_nodup _ _
  have hLsort : L.Pairwise (· > ·) := by
    have hs := Finset.pairwise_sort T (· ≥ ·)
    exact (hs.and hLnd).imp (fun h => lt_of_le_of_ne h.1 (Ne.symm h.2))
  have hmemT : ∀ x ∈ T, ∃ t, idx t = x := by
    intro x hx; simpa [hT] using hx
  have hvalid : validList L := by
    refine valid_of L hLsort ?_ ?_
    · intro x hx y hy hxy
      obtain ⟨t, rfl⟩ := hmemT x ((hLmem x).mp hx)
      obtain ⟨t', rfl⟩ := hmemT y ((hLmem y).mp hy)
      exact hc2 t t' (fun h => hxy (by rw [h]))
    · intro x hx y hy z hz hxy hyz hxz
      obtain ⟨t, rfl⟩ := hmemT x ((hLmem x).mp hx)
      obtain ⟨t', rfl⟩ := hmemT y ((hLmem y).mp hy)
      obtain ⟨t'', rfl⟩ := hmemT z ((hLmem z).mp hz)
      exact hc3 t t' t'' (fun h => hxy (by rw [h])) (fun h => hyz (by rw [h])) (fun h => hxz (by rw [h]))
  by_cases hr : r ≤ 8
  · refine ⟨hr, fun hr8 => ?_⟩
    have hfin := allExt_sound 8 [] finalCheck search_bool L (by rw [hLlen, hr8]) (by simpa using hvalid)
    simp only [List.append_nil, finalCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hfin
    have hrange_eq : Set.range E = ↑((L.toFinset).image cl) := by
      have hTL : L.toFinset = T := by rw [hL]; exact Finset.sort_toFinset _ _
      rw [hTL, hT, Finset.image_image]
      ext x
      simp only [Set.mem_range, Finset.coe_image, Finset.coe_univ, Set.image_univ, Function.comp, hidx]
    rw [hrange_eq]
    have h55 : Set.range exps55 = ↑(([24, 21, 20, 16, 11, 10, 4, 1] : List (Fin 29)).toFinset.image cl) := by
      rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image]; congr 1; decide
    have h56 : Set.range exps56 = ↑(([18, 17, 16, 14, 12, 9, 7, 2] : List (Fin 29)).toFinset.image cl) := by
      rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image]; congr 1; decide
    have h57 : Set.range exps57 = ↑(([27, 26, 24, 22, 21, 9, 6, 4] : List (Fin 29)).toFinset.image cl) := by
      rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image]; congr 1; decide
    rcases hfin.1 with (h | h) | h
    · rw [h, ← h55]; simp
    · rw [h, ← h56]; simp
    · rw [h, ← h57]; simp
  · exfalso
    push Not at hr
    have hdrop := suffix_valid (r - 8) L hvalid
    have hlen8 : (L.drop (r - 8)).length = 8 := by rw [List.length_drop, hLlen]; omega
    have hfin := allExt_sound 8 [] finalCheck search_bool (L.drop (r - 8)) hlen8 (by simpa using hdrop)
    simp only [List.append_nil, finalCheck, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
      true_implies, Bool.not_eq_eq_eq_not, Bool.not_true] at hfin
    have h9 := suffix_valid (r - 9) L hvalid
    have hlt : r - 9 < L.length := by rw [hLlen]; omega
    rw [List.drop_eq_getElem_cons hlt] at h9
    have heq : r - 9 + 1 = r - 8 := by omega
    rw [heq] at h9
    have := hfin.2 (L[r - 9])
    rw [h9.2] at this
    exact absurd this (by decide)

end A19C411

open A19C411 in
open Classical in
theorem solution :
    (∀ E ∈ ({exps55, exps56, exps57} : Set (Fin 8 → ℕ × ℕ)),
        IsXGenerator (mat411 (F := BinField 3) E) 8 ∧ Eq41 (mat411 (F := BinField 3) E) 8 ∧
          zDistance (mat411 (F := BinField 3) E) 8 = 4) ∧
      (Finset.univ.filter fun e : Fin 6 × Fin 6 =>
          Eq41 (mat411gen (F := BinField 3) (r := 1) fun _ => (e.1.val + 1, e.2.val + 1)) 1).card = 29 ∧
      ∀ (r : ℕ) (E : Fin r → ℕ × ℕ), Function.Injective E →
        (∀ t, 1 ≤ (E t).1 ∧ (E t).1 ≤ 6 ∧ 1 ≤ (E t).2 ∧ (E t).2 ≤ 6) →
        Eq41 (mat411gen (F := BinField 3) E) r →
          r ≤ 8 ∧ (r = 8 → Set.range E ∈ ({Set.range exps55, Set.range exps56, Set.range exps57} :
            Set (Set (ℕ × ℕ)))) := by
  refine ⟨?_, count29, maximal⟩
  intro E hE
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hE
  rcases hE with rfl | rfl | rfl
  · exact ⟨xgen_of exps55 (by decide), eq41_411 exps55 (by decide), zdist411 exps55 (by decide)⟩
  · exact ⟨xgen_of exps56 (by decide), eq41_411 exps56 (by decide), zdist411 exps56 (by decide)⟩
  · exact ⟨xgen_of exps57 (by decide), eq41_411 exps57 (by decide), zdist411 exps57 (by decide)⟩
