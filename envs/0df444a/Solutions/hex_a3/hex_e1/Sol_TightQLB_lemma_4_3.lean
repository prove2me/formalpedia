-- Prove2me | solution 1 for TightQLB.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:12:24.284812+00:00
-- url     : https://prove2.me/submissions/39781a59-345e-4144-9319-1867d0993de0

import Mathlib
import Definitions.hex_84.hex_f0.Def_TightQLB_RecordingState
open QAlgorithms
open TightQLB

noncomputable section
namespace H314

variable {n : ℕ}

theorem add_self_q (a : Qubits n) : a + a = 0 := by
  funext x; show a x + a x = false; cases a x <;> rfl

theorem dot_add_right (a b c : Qubits n) :
    dotBits c (a + b) = dotBits c a + dotBits c b := by
  unfold dotBits
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  show (c k && (a k + b k)) = (c k && a k) + (c k && b k)
  cases a k <;> cases b k <;> cases c k <;> rfl

theorem chi_add_right (a b c : Qubits n) : chi c (a + b) = chi c a * chi c b := by
  simp only [chi, dot_add_right]
  have h1 : (false + false : Bool) = false := rfl
  have h2 : (false + true : Bool) = true := rfl
  have h3 : (true + false : Bool) = true := rfl
  have h4 : (true + true : Bool) = false := rfl
  cases dotBits c a <;> cases dotBits c b <;> simp [h1, h2, h3, h4]

theorem chi_sq (a b : Qubits n) : chi a b * chi a b = 1 := by
  unfold chi; split_ifs <;> simp

theorem chi_zero_right (b : Qubits n) : chi b 0 = 1 := by
  have : dotBits b 0 = false := by
    unfold dotBits
    refine Finset.sum_eq_zero fun k _ => ?_
    show (b k && false) = false
    simp
  simp [chi, this]

theorem chi_sum (a : Qubits n) :
    ∑ w : Qubits n, chi w a = if a = 0 then (2 : ℝ) ^ n else 0 := by
  split_ifs with h
  · subst h; simp [chi_zero_right]
  · have : ∃ x, a x = true := by
      by_contra hc
      push_neg at hc
      exact h (funext fun x => by show a x = false; simpa using hc x)
    obtain ⟨x, hx⟩ := this
    set δ : Qubits n := fun y => decide (y = x) with hδ
    have hd : ∀ k : Qubits n, chi (k + δ) a = - chi k a := by
      intro k
      have e : dotBits (k + δ) a = dotBits k a + true := by
        unfold dotBits
        have : (true : Bool) = ∑ j : Fin n, (δ j && a j) := by
          rw [Finset.sum_eq_single x]
          · simp [hδ, hx]
          · intro b _ hb; show (decide (b = x) && a b) = false; simp [hb]
          · simp
        rw [this, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        show ((k j + δ j) && a j) = (k j && a j) + (δ j && a j)
        cases k j <;> cases δ j <;> cases a j <;> rfl
      unfold chi
      rw [e]
      have h2 : (false + true : Bool) = true := rfl
      have h4 : (true + true : Bool) = false := rfl
      cases dotBits k a <;> simp [h2, h4]
    have e : ∑ k : Qubits n, chi k a = ∑ k : Qubits n, chi (k + δ) a :=
      (Fintype.sum_equiv (Equiv.addRight δ) (fun k => chi (k + δ) a)
        (fun k => chi k a) fun k => rfl).symm
    simp only [hd, Finset.sum_neg_distrib] at e
    linarith

theorem chi_orth (x y : Qubits n) :
    ∑ w : Qubits n, chi w x * chi w y = if x = y then (2 : ℝ) ^ n else 0 := by
  simp only [← chi_add_right, chi_sum]
  have : x + y = 0 ↔ x = y := by
    constructor
    · intro h
      have : x + (x + y) = x + 0 := by rw [h]
      rw [← add_assoc, add_self_q, zero_add, add_zero] at this
      exact this.symm
    · rintro rfl; exact add_self_q x
  simp [this]

/-! Walsh characters -/

def sgn (b : Bool) : ℝ := if b then -1 else 1

theorem fval_eq (f : Qubits n → Bool) (y : Qubits n) : fval f y = sgn (f y) := rfl

theorem charS_eq (S : Finset (Qubits n)) (f : Qubits n → Bool) :
    charS S f = ∏ y : Qubits n, (if y ∈ S then sgn (f y) else 1) := by
  unfold charS
  rw [Finset.prod_ite_mem, Finset.univ_inter]
  rfl

theorem charS_orth (S T : Finset (Qubits n)) :
    ∑ f : Qubits n → Bool, charS S f * charS T f =
      if S = T then (Fintype.card (Qubits n → Bool) : ℝ) else 0 := by
  have h1 : ∀ f : Qubits n → Bool, charS S f * charS T f =
      ∏ y : Qubits n, ((if y ∈ S then sgn (f y) else 1) * (if y ∈ T then sgn (f y) else 1)) := by
    intro f; rw [charS_eq, charS_eq, Finset.prod_mul_distrib]
  simp only [h1]
  have h2 := Finset.prod_univ_sum (fun _ : Qubits n => (Finset.univ : Finset Bool))
    (fun (y : Qubits n) (b : Bool) => (if y ∈ S then sgn b else 1) * (if y ∈ T then sgn b else 1))
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  split_ifs with h
  · subst h
    have : ∀ y : Qubits n, ∑ b : Bool, ((if y ∈ S then sgn b else 1) * (if y ∈ S then sgn b else 1)) = 2 := by
      intro y; by_cases hy : y ∈ S <;> simp [hy, sgn] <;> norm_num
    simp only [this]
    simp
  · have : ∃ y, ¬ (y ∈ S ↔ y ∈ T) := by
      by_contra hc
      push_neg at hc
      exact h (Finset.ext hc)
    obtain ⟨y, hy⟩ := this
    refine Finset.prod_eq_zero (Finset.mem_univ y) ?_
    by_cases h1 : y ∈ S <;> by_cases h2 : y ∈ T <;> simp_all [sgn]

theorem charS_complete (f g : Qubits n → Bool) :
    ∑ S : Finset (Qubits n), charS S f * charS S g =
      if f = g then (Fintype.card (Qubits n → Bool) : ℝ) else 0 := by
  have h1 : ∀ S : Finset (Qubits n), charS S f * charS S g = ∏ y ∈ S, (fval f y * fval g y) := by
    intro S; unfold charS; rw [Finset.prod_mul_distrib]
  simp only [h1]
  have h2 := Finset.prod_one_add (Finset.univ : Finset (Qubits n)) (f := fun y => fval f y * fval g y)
  rw [Finset.powerset_univ] at h2
  rw [← h2]
  split_ifs with h
  · subst h
    have : ∀ y : Qubits n, 1 + fval f y * fval f y = 2 := by
      intro y; unfold fval; split_ifs <;> norm_num
    simp only [this]
    simp
  · have : ∃ y, f y ≠ g y := by
      by_contra hc
      push_neg at hc
      exact h (funext hc)
    obtain ⟨y, hy⟩ := this
    refine Finset.prod_eq_zero (Finset.mem_univ y) ?_
    unfold fval
    cases hf : f y <;> cases hg : g y <;> simp_all

variable {H : Type}

/-- synthesis from coefficients -/
def syn (c : Finset (Qubits n) → H → ℂ) : Fn n H :=
  fun f h => ∑ S : Finset (Qubits n), (charS S f : ℂ) * c S h

theorem cardK_ne : (Fintype.card (Qubits n → Bool) : ℂ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

theorem syn_coeff (Φ : Fn n H) : syn (coeff Φ) = Φ := by
  funext f h
  unfold syn coeff
  have : ∀ S : Finset (Qubits n), (charS S f : ℂ) * ((Fintype.card (Qubits n → Bool) : ℂ)⁻¹ *
      ∑ g, (charS S g : ℂ) * Φ g h) =
      ∑ g, (Fintype.card (Qubits n → Bool) : ℂ)⁻¹ * (((charS S f * charS S g : ℝ) : ℂ) * Φ g h) := by
    intro S
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    push_cast; ring
  simp only [this]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have h2 : ∀ g : Qubits n → Bool, (∑ S : Finset (Qubits n), ((charS S f * charS S g : ℝ) : ℂ)) =
      if f = g then (Fintype.card (Qubits n → Bool) : ℂ) else 0 := by
    intro g
    rw [← Complex.ofReal_sum, charS_complete]
    split_ifs <;> simp
  simp only [h2]
  simp [cardK_ne]

theorem coeff_syn (c : Finset (Qubits n) → H → ℂ) : coeff (syn c) = c := by
  funext T h
  unfold syn coeff
  have : ∀ f : Qubits n → Bool, (charS T f : ℂ) * ∑ S : Finset (Qubits n), (charS S f : ℂ) * c S h =
      ∑ S : Finset (Qubits n), (((charS T f * charS S f : ℝ) : ℂ) * c S h) := by
    intro f
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    push_cast; ring
  simp only [this]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  have h2 : ∀ S : Finset (Qubits n), (∑ f : Qubits n → Bool, ((charS T f * charS S f : ℝ) : ℂ)) =
      if T = S then (Fintype.card (Qubits n → Bool) : ℂ) else 0 := by
    intro g
    rw [← Complex.ofReal_sum, charS_orth]
    split_ifs <;> simp
  simp only [h2]
  simp [cardK_ne]

theorem fn_ext {Φ Ψ : Fn n H} (h : ∀ S, coeff Φ S = coeff Ψ S) : Φ = Ψ := by
  rw [← syn_coeff Φ, ← syn_coeff Ψ]
  congr 1
  funext S
  exact h S

theorem aOp_eq_syn (x : Qubits n) (Φ : Fn n H) :
    aOp x Φ = syn (fun T h => if x ∉ T then coeff Φ (insert x T) h else 0) := by
  funext f h
  unfold aOp syn
  simp only [mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun S => S.erase x) (fun T => insert x T) ?_ ?_ ?_ ?_ ?_
  · intro S hS; simp
  · intro T hT; simp
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact Finset.insert_erase hS
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    exact Finset.erase_insert hT
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rw [Finset.insert_erase hS]

theorem aOpAdj_eq_syn (x : Qubits n) (Φ : Fn n H) :
    aOpAdj x Φ = syn (fun T h => if x ∈ T then coeff Φ (T.erase x) h else 0) := by
  funext f h
  unfold aOpAdj syn
  simp only [mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun S => insert x S) (fun T => T.erase x) ?_ ?_ ?_ ?_ ?_
  · intro S hS; simp
  · intro T hT; simp
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact Finset.erase_insert hS
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    exact Finset.insert_erase hT
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rw [Finset.erase_insert hS]

theorem coeff_aOp (x : Qubits n) (Φ : Fn n H) (T : Finset (Qubits n)) (h : H) :
    coeff (aOp x Φ) T h = if x ∉ T then coeff Φ (insert x T) h else 0 := by
  rw [aOp_eq_syn, coeff_syn]

theorem coeff_aOpAdj (x : Qubits n) (Φ : Fn n H) (T : Finset (Qubits n)) (h : H) :
    coeff (aOpAdj x Φ) T h = if x ∈ T then coeff Φ (T.erase x) h else 0 := by
  rw [aOpAdj_eq_syn, coeff_syn]

theorem coeff_add (Φ Ψ : Fn n H) (T : Finset (Qubits n)) (h : H) :
    coeff (Φ + Ψ) T h = coeff Φ T h + coeff Ψ T h := by
  simp [coeff, mul_add, Finset.sum_add_distrib]

theorem coeff_sub (Φ Ψ : Fn n H) (T : Finset (Qubits n)) (h : H) :
    coeff (Φ - Ψ) T h = coeff Φ T h - coeff Ψ T h := by
  simp [coeff, mul_sub, Finset.sum_sub_distrib]

theorem coeff_smul (r : ℝ) (Φ : Fn n H) (T : Finset (Qubits n)) (h : H) :
    coeff (r • Φ) T h = (r : ℂ) * coeff Φ T h := by
  simp only [coeff, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  ring

theorem coeff_zero (T : Finset (Qubits n)) (h : H) : coeff (0 : Fn n H) T h = 0 := by
  simp [coeff]

theorem coeff_sum {ι : Type} (s : Finset ι) (F : ι → Fn n H) (T : Finset (Qubits n)) (h : H) :
    coeff (∑ i ∈ s, F i) T h = ∑ i ∈ s, coeff (F i) T h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

theorem star_coeff (Φ : Fn n H) (S : Finset (Qubits n)) (h : H) :
    star (coeff Φ S h) =
      (Fintype.card (Qubits n → Bool) : ℂ)⁻¹ * ∑ f, (charS S f : ℂ) * star (Φ f h) := by
  unfold coeff
  simp only [star_mul', star_sum, Complex.star_def, Complex.conj_ofReal, map_inv₀, map_natCast]

theorem ip_parseval [Fintype H] (Φ Ψ : Fn n H) :
    ip Φ Ψ = ∑ S : Finset (Qubits n), ∑ h, star (coeff Φ S h) * coeff Ψ S h := by
  have hΨ : ∀ f h, Ψ f h = ∑ S : Finset (Qubits n), (charS S f : ℂ) * coeff Ψ S h := by
    intro f h
    have := congrFun (congrFun (syn_coeff Ψ) f) h
    exact this.symm
  have e1 : ip Φ Ψ = (Fintype.card (Qubits n → Bool) : ℂ)⁻¹ *
      ∑ f, ∑ h, ∑ S : Finset (Qubits n), star (Φ f h) * ((charS S f : ℂ) * coeff Ψ S h) := by
    unfold ip
    congr 1
    refine Finset.sum_congr rfl fun f _ => ?_
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Finset.mul_sum, ← hΨ]
  have e2 : ∑ S : Finset (Qubits n), ∑ h, star (coeff Φ S h) * coeff Ψ S h =
      (Fintype.card (Qubits n → Bool) : ℂ)⁻¹ *
      ∑ S : Finset (Qubits n), ∑ h, ∑ f, star (Φ f h) * ((charS S f : ℂ) * coeff Ψ S h) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [star_coeff, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    ring
  rw [e1, e2]
  congr 1
  calc ∑ f, ∑ h, ∑ S : Finset (Qubits n), star (Φ f h) * ((charS S f : ℂ) * coeff Ψ S h)
      = ∑ f, ∑ S : Finset (Qubits n), ∑ h, star (Φ f h) * ((charS S f : ℂ) * coeff Ψ S h) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ S : Finset (Qubits n), ∑ f, ∑ h, star (Φ f h) * ((charS S f : ℂ) * coeff Ψ S h) :=
        Finset.sum_comm
    _ = ∑ S : Finset (Qubits n), ∑ h, ∑ f, star (Φ f h) * ((charS S f : ℂ) * coeff Ψ S h) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-! Linear maps -/

def A (x : Qubits n) : Fn n H →ₗ[ℝ] Fn n H where
  toFun := aOp x
  map_add' Φ Ψ := by
    apply fn_ext; intro T; funext h
    simp only [coeff_aOp, coeff_add]; split_ifs <;> simp
  map_smul' r Φ := by
    apply fn_ext; intro T; funext h
    simp only [coeff_aOp, coeff_smul, RingHom.id_apply]; split_ifs <;> simp

def A' (x : Qubits n) : Fn n H →ₗ[ℝ] Fn n H where
  toFun := aOpAdj x
  map_add' Φ Ψ := by
    apply fn_ext; intro T; funext h
    simp only [coeff_aOpAdj, coeff_add]; split_ifs <;> simp
  map_smul' r Φ := by
    apply fn_ext; intro T; funext h
    simp only [coeff_aOpAdj, coeff_smul, RingHom.id_apply]; split_ifs <;> simp

theorem A_apply (x : Qubits n) (Φ : Fn n H) : A x Φ = aOp x Φ := rfl
theorem A'_apply (x : Qubits n) (Φ : Fn n H) : A' x Φ = aOpAdj x Φ := rfl

theorem R1 (x y : Qubits n) : (A x * A y : Module.End ℝ (Fn n H)) = A y * A x := by
  apply LinearMap.ext; intro Φ
  show aOp x (aOp y Φ) = aOp y (aOp x Φ)
  apply fn_ext; intro T; funext h
  simp only [coeff_aOp, Finset.mem_insert]
  by_cases hx : x ∈ T <;> by_cases hy : y ∈ T <;> by_cases hxy : x = y <;>
    simp_all [Finset.insert_comm, eq_comm]

theorem R1' (x : Qubits n) : (A x * A x : Module.End ℝ (Fn n H)) = 0 := by
  apply LinearMap.ext; intro Φ
  show aOp x (aOp x Φ) = 0
  apply fn_ext; intro T; funext h
  simp [coeff_aOp, coeff_zero]

theorem R2 (x y : Qubits n) (hxy : x ≠ y) :
    (A x * A' y : Module.End ℝ (Fn n H)) = A' y * A x := by
  apply LinearMap.ext; intro Φ
  show aOp x (aOpAdj y Φ) = aOpAdj y (aOp x Φ)
  apply fn_ext; intro T; funext h
  simp only [coeff_aOp, coeff_aOpAdj, Finset.mem_insert, Finset.mem_erase]
  have hyx : y ≠ x := fun e => hxy e.symm
  by_cases hx : x ∈ T <;> by_cases hy : y ∈ T <;>
    simp [hx, hy, hxy, hyx, Finset.erase_insert_of_ne hxy]

theorem coeff_num (x : Qubits n) (Φ : Fn n H) (T : Finset (Qubits n)) (h : H) :
    coeff (aOpAdj x (aOp x Φ)) T h = if x ∈ T then coeff Φ T h else 0 := by
  simp only [coeff_aOp, coeff_aOpAdj]
  by_cases hx : x ∈ T <;> simp [hx, Finset.insert_erase]

theorem R3 (x : Qubits n) :
    (A x * A' x : Module.End ℝ (Fn n H)) = 1 - A' x * A x := by
  apply LinearMap.ext; intro Φ
  show aOp x (aOpAdj x Φ) = Φ - aOpAdj x (aOp x Φ)
  apply fn_ext; intro T; funext h
  rw [coeff_sub, coeff_num]
  simp only [coeff_aOp, coeff_aOpAdj]
  by_cases hx : x ∈ T <;> simp [hx, Finset.erase_insert]

def sN (n : ℕ) : ℝ := (Real.sqrt ((2 : ℝ) ^ n))⁻¹

theorem sN_sq (n : ℕ) : sN n * sN n = ((2 : ℝ) ^ n)⁻¹ := by
  unfold sN
  rw [← mul_inv, Real.mul_self_sqrt (by positivity)]

def B (z : Qubits n) : Module.End ℝ (Fn n H) := sN n • ∑ x, chi z x • A x
def B' (z : Qubits n) : Module.End ℝ (Fn n H) := sN n • ∑ x, chi z x • A' x

theorem B_apply (z : Qubits n) (Φ : Fn n H) : B z Φ = bOp z Φ := by
  simp [B, bOp, sN, LinearMap.sum_apply, A_apply]

theorem B'_apply (z : Qubits n) (Φ : Fn n H) : B' z Φ = bOpAdj z Φ := by
  simp [B', bOpAdj, sN, LinearMap.sum_apply, A'_apply]

theorem bilin {M : Type} [AddCommGroup M] [Module ℝ M] (s t : ℝ) (c d : Qubits n → ℝ)
    (P Q : Qubits n → Module.End ℝ M) :
    (s • ∑ x, c x • P x) * (t • ∑ y, d y • Q y) =
      (s * t) • ∑ x, ∑ y, (c x * d y) • (P x * Q y) := by
  rw [smul_mul_smul_comm, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [smul_mul_smul_comm]

theorem part1 : (∑ w : Qubits n, B' w * B w : Module.End ℝ (Fn n H)) = ∑ x, A' x * A x := by
  simp only [B, B', bilin]
  rw [← Finset.smul_sum, Finset.sum_comm]
  have : ∀ x : Qubits n, ∑ w : Qubits n, ∑ y : Qubits n, (chi w x * chi w y) • (A' x * A y : Module.End ℝ (Fn n H))
      = (2 : ℝ) ^ n • (A' x * A x) := by
    intro x
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, chi_orth]
    simp
  simp only [this]
  rw [← Finset.smul_sum, smul_smul, sN_sq, inv_mul_cancel₀ (by positivity), one_smul]

theorem part2 (z : Qubits n) : (B z * B' z - B' z * B z : Module.End ℝ (Fn n H)) =
    1 - (2 / (2 : ℝ) ^ n) • ∑ x, A' x * A x := by
  simp only [B, B', bilin]
  rw [Finset.sum_comm (f := fun x y => (chi z x * chi z y) • (A' x * A y : Module.End ℝ (Fn n H)))]
  rw [show ∀ (c : ℝ) (U V : Module.End ℝ (Fn n H)), c • U - c • V = c • (U - V) from
    fun c U V => (smul_sub c U V).symm, ← Finset.sum_sub_distrib]
  have : ∀ x : Qubits n, (∑ y : Qubits n, (chi z x * chi z y) • (A x * A' y : Module.End ℝ (Fn n H)) -
      ∑ y : Qubits n, (chi z y * chi z x) • (A' y * A x : Module.End ℝ (Fn n H))) =
      1 - (2 : ℝ) • (A' x * A x) := by
    intro x
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single x]
    · rw [chi_sq, R3]; simp [two_smul]; abel
    · intro y _ hy
      rw [R2 x y (fun e => hy e.symm), mul_comm (chi z y)]
      simp
    · simp
  simp only [this]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, smul_sub, smul_smul, sN_sq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Fintype.card_bool,
    Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have h2 : ((2 : ℝ) ^ n)⁻¹ * ((2 ^ n : ℕ) : ℝ) = 1 := by
    push_cast; exact inv_mul_cancel₀ (by positivity)
  rw [h2, one_smul]
  congr 2
  ring


/-! Part 3 -/

def Pm (x : Qubits n) : Module.End ℝ (Fn n H) := 1 - (2 : ℝ) • (A' x * A x)

theorem comm_B_X (w x : Qubits n) :
    (B w * (A x + A' x) - (A x + A' x) * B w : Module.End ℝ (Fn n H)) =
      (sN n * chi w x) • Pm x := by
  have e1 : (B w * A x - A x * B w : Module.End ℝ (Fn n H)) = 0 := by
    simp only [B, smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum, R1 x]
    exact sub_self _
  have e2 : (B w * A' x - A' x * B w : Module.End ℝ (Fn n H)) = (sN n * chi w x) • Pm x := by
    simp only [B, smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
    rw [show ∀ (c : ℝ) (U V : Module.End ℝ (Fn n H)), c • U - c • V = c • (U - V) from
      fun c U V => (smul_sub c U V).symm, ← Finset.sum_sub_distrib, mul_smul]
    congr 1
    rw [Finset.sum_eq_single x]
    · rw [R3, Pm, show ∀ (c : ℝ) (U V : Module.End ℝ (Fn n H)), c • U - c • V = c • (U - V) from
        fun c U V => (smul_sub c U V).symm]
      congr 1
      rw [two_smul]; abel
    · intro y _ hy
      rw [R2 y x hy]; exact sub_self _
    · simp
  calc (B w * (A x + A' x) - (A x + A' x) * B w : Module.End ℝ (Fn n H))
      = (B w * A x - A x * B w) + (B w * A' x - A' x * B w) := by noncomm_ring
    _ = _ := by rw [e1, e2, zero_add]

theorem APm_self (x : Qubits n) : (A x * Pm x + Pm x * A x : Module.End ℝ (Fn n H)) = 0 := by
  have h1 : (A x * (A' x * A x) : Module.End ℝ (Fn n H)) = A x := by
    rw [← mul_assoc, R3, sub_mul, one_mul, mul_assoc, R1', mul_zero, sub_zero]
  have h2 : ((A' x * A x) * A x : Module.End ℝ (Fn n H)) = 0 := by
    rw [mul_assoc, R1', mul_zero]
  simp only [Pm, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, h1, h2]
  rw [two_smul]; simp

theorem APm_ne (x y : Qubits n) (hy : y ≠ x) :
    (Pm x * A y : Module.End ℝ (Fn n H)) = A y * Pm x := by
  have h1 : ((A' x * A x) * A y : Module.End ℝ (Fn n H)) = A y * (A' x * A x) := by
    rw [mul_assoc, R1 x y, ← mul_assoc, ← R2 y x hy, mul_assoc]
  simp only [Pm, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, h1]

theorem comm_B2_X (w x : Qubits n) :
    (B w * B w * (A x + A' x) - (A x + A' x) * (B w * B w) : Module.End ℝ (Fn n H)) =
      (2 * (sN n * sN n) * chi w x) • ∑ y ∈ Finset.univ.erase x, chi w y • (A y * Pm x) := by
  have e0 : (B w * B w * (A x + A' x) - (A x + A' x) * (B w * B w) : Module.End ℝ (Fn n H)) =
      B w * (B w * (A x + A' x) - (A x + A' x) * B w) +
        (B w * (A x + A' x) - (A x + A' x) * B w) * B w := by
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc]; abel
  rw [e0, comm_B_X]
  have e1 : (B w * Pm x + Pm x * B w : Module.End ℝ (Fn n H)) =
      (2 * sN n) • ∑ y ∈ Finset.univ.erase x, chi w y • (A y * Pm x) := by
    simp only [B, smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
    rw [← smul_add, ← Finset.sum_add_distrib, mul_comm 2, mul_smul]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    rw [← smul_add, APm_self, smul_zero, zero_add, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [APm_ne x y (Finset.ne_of_mem_erase hy), ← two_smul ℝ]
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add, e1, smul_smul]
  congr 1
  ring

theorem nsq_coeff [Fintype H] (Φ : Fn n H) :
    nsq Φ = ∑ S : Finset (Qubits n), ∑ h, (star (coeff Φ S h) * coeff Φ S h).re := by
  unfold nsq
  rw [ip_parseval, Complex.re_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Complex.re_sum]

theorem charS_mul_fval (x : Qubits n) (T : Finset (Qubits n)) (f : Qubits n → Bool) :
    charS T f * fval f x = if x ∈ T then charS (T.erase x) f else charS (insert x T) f := by
  have hsq : fval f x * fval f x = 1 := by unfold fval; split_ifs <;> norm_num
  unfold charS
  split_ifs with hx
  · rw [← Finset.mul_prod_erase T _ hx]
    rw [mul_comm, ← mul_assoc, hsq, one_mul]
  · rw [Finset.prod_insert hx, mul_comm]

theorem mulX_eq (x : Qubits n) (Φ : Fn n H) : mulX x Φ = A x Φ + A' x Φ := by
  show mulX x Φ = aOp x Φ + aOpAdj x Φ
  apply fn_ext; intro T; funext h
  rw [coeff_add, coeff_aOp, coeff_aOpAdj]
  have e : coeff (mulX x Φ) T h = if x ∈ T then coeff Φ (T.erase x) h else coeff Φ (insert x T) h := by
    unfold coeff mulX
    have : ∀ f : Qubits n → Bool, (charS T f : ℂ) * ((fval f x : ℂ) * Φ f h) =
        ((charS T f * fval f x : ℝ) : ℂ) * Φ f h := by
      intro f; push_cast; ring
    simp only [this, charS_mul_fval]
    split_ifs <;> rfl
  rw [e]
  by_cases hx : x ∈ T <;> simp [hx]

theorem scalarL (t : Finset (Qubits n)) (v : Qubits n → ℂ) :
    ∑ w : Qubits n, star (∑ y ∈ t, (chi w y : ℂ) * v y) * (∑ y ∈ t, (chi w y : ℂ) * v y) =
      (((2 : ℝ) ^ n : ℝ) : ℂ) * ∑ y ∈ t, star (v y) * v y := by
  have h1 : ∀ w : Qubits n, star (∑ y ∈ t, (chi w y : ℂ) * v y) * (∑ y ∈ t, (chi w y : ℂ) * v y) =
      ∑ y ∈ t, ∑ y' ∈ t, ((chi w y * chi w y' : ℝ) : ℂ) * (star (v y) * v y') := by
    intro w
    simp only [star_sum, star_mul', Complex.star_def, Complex.conj_ofReal, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine Finset.sum_congr rfl fun y' _ => ?_
    push_cast; ring
  simp only [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Complex.ofReal_sum, chi_orth]
  rw [Finset.sum_eq_single y]
  · simp
  · intro y' _ hy'
    simp [Ne.symm hy']
  · intro h; exact absurd hy h

theorem reindex (y : Qubits n) (g : Finset (Qubits n) → ℝ) :
    ∑ S : Finset (Qubits n), (if y ∉ S then g (insert y S) else 0) =
      ∑ S : Finset (Qubits n), (if y ∈ S then g S else 0) := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun S => insert y S) (fun T => T.erase y) ?_ ?_ ?_ ?_ ?_
  · intro S hS; simp
  · intro T hT; simp
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact Finset.erase_insert hS
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    exact Finset.insert_erase hT
  · intro S hS; rfl

theorem coeff_Pm (x : Qubits n) (Φ : Fn n H) (T : Finset (Qubits n)) (h : H) :
    coeff (Pm x Φ) T h = (if x ∈ T then -1 else 1) * coeff Φ T h := by
  show coeff (Φ - (2 : ℝ) • aOpAdj x (aOp x Φ)) T h = _
  rw [coeff_sub, coeff_smul, coeff_num]
  split_ifs <;> push_cast <;> ring

theorem part3 [Fintype H] (x : Qubits n) (Φ : Fn n H) :
    (∑ w, nsq (bOp w (bOp w (mulX x Φ)) - mulX x (bOp w (bOp w Φ)))) =
      4 / (2 : ℝ) ^ n * (ip Φ (Dop Φ - numOp x Φ)).re := by
  set q : Finset (Qubits n) → H → ℝ := fun T h => (star (coeff Φ T h) * coeff Φ T h).re with hq
  -- left side
  have hL : ∀ w : Qubits n, nsq (bOp w (bOp w (mulX x Φ)) - mulX x (bOp w (bOp w Φ))) =
      ∑ S : Finset (Qubits n), ∑ h, (4 * ((2 : ℝ) ^ n)⁻¹ ^ 2) *
        (star (∑ y ∈ Finset.univ.erase x, (chi w y : ℂ) * coeff (aOp y (Pm x Φ)) S h) *
          (∑ y ∈ Finset.univ.erase x, (chi w y : ℂ) * coeff (aOp y (Pm x Φ)) S h)).re := by
    intro w
    have e : bOp w (bOp w (mulX x Φ)) - mulX x (bOp w (bOp w Φ)) =
        (2 * (sN n * sN n) * chi w x) • ∑ y ∈ Finset.univ.erase x, chi w y • aOp y (Pm x Φ) := by
      have h1 : bOp w (bOp w (mulX x Φ)) - mulX x (bOp w (bOp w Φ)) =
          (B w * B w * (A x + A' x) - (A x + A' x) * (B w * B w) : Module.End ℝ (Fn n H)) Φ := by
        simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply, B_apply, mulX_eq]
      rw [h1, comm_B2_X]
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, Module.End.mul_apply, A_apply]
    rw [e, nsq_coeff]
    refine Finset.sum_congr rfl fun S _ => ?_
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [coeff_smul, coeff_sum]
    simp only [coeff_smul]
    rw [show ∀ (c : ℝ) (Z : ℂ), star ((c : ℂ) * Z) * ((c : ℂ) * Z) =
      ((c * c : ℝ) : ℂ) * (star Z * Z) from fun c Z => by
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal]; push_cast; ring]
    rw [Complex.re_ofReal_mul]
    congr 1
    rw [sN_sq]
    have := chi_sq w x
    nlinarith [this]
  have hv : ∀ (y : Qubits n) (S : Finset (Qubits n)) (h : H),
      (star (coeff (aOp y (Pm x Φ)) S h) * coeff (aOp y (Pm x Φ)) S h).re =
        if y ∉ S then q (insert y S) h else 0 := by
    intro y S h
    rw [coeff_aOp]
    by_cases hy : y ∈ S
    · simp [hy]
    · simp only [hy, not_false_eq_true, if_true]
      rw [coeff_Pm]
      simp only [hq]
      split_ifs <;> simp
  have hLsum : (∑ w, nsq (bOp w (bOp w (mulX x Φ)) - mulX x (bOp w (bOp w Φ)))) =
      4 / (2 : ℝ) ^ n * ∑ y ∈ Finset.univ.erase x, ∑ S : Finset (Qubits n), ∑ h,
        (if y ∉ S then q (insert y S) h else 0) := by
    simp only [hL]
    rw [Finset.sum_comm]
    have : ∀ S : Finset (Qubits n), (∑ w : Qubits n, ∑ h, (4 * ((2 : ℝ) ^ n)⁻¹ ^ 2) *
        (star (∑ y ∈ Finset.univ.erase x, (chi w y : ℂ) * coeff (aOp y (Pm x Φ)) S h) *
          (∑ y ∈ Finset.univ.erase x, (chi w y : ℂ) * coeff (aOp y (Pm x Φ)) S h)).re) =
        4 / (2 : ℝ) ^ n * ∑ h, ∑ y ∈ Finset.univ.erase x,
          (if y ∉ S then q (insert y S) h else 0) := by
      intro S
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← Finset.mul_sum, ← Complex.re_sum, scalarL, Complex.re_ofReal_mul, Complex.re_sum]
      simp only [hv]
      have h2 : ((2 : ℝ) ^ n) ≠ 0 := by positivity
      field_simp
    simp only [this]
    rw [← Finset.mul_sum]
    congr 1
    exact (Finset.sum_congr rfl fun S _ => Finset.sum_comm).trans Finset.sum_comm
  -- right side
  have hR : (ip Φ (Dop Φ - numOp x Φ)).re =
      ∑ y ∈ Finset.univ.erase x, ∑ S : Finset (Qubits n), ∑ h,
        (if y ∈ S then q S h else 0) := by
    rw [ip_parseval, Complex.re_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Complex.re_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    have : coeff (Dop Φ - numOp x Φ) S h =
        ∑ y ∈ Finset.univ.erase x, (if y ∈ S then coeff Φ S h else 0) := by
      rw [coeff_sub]
      unfold Dop
      rw [coeff_sum]
      unfold numOp
      simp only [coeff_num]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
      ring
    rw [this, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp [hq]
  rw [hLsum, hR]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 : ∀ S : Finset (Qubits n), (∑ h, (if y ∉ S then q (insert y S) h else 0)) =
      if y ∉ S then ∑ h, q (insert y S) h else 0 := by
    intro S; split_ifs <;> simp
  have h2 : ∀ S : Finset (Qubits n), (∑ h, (if y ∈ S then q S h else 0)) =
      if y ∈ S then ∑ h, q S h else 0 := by
    intro S; split_ifs <;> simp
  simp only [h1, h2]
  exact reindex y (fun T => ∑ h, q T h)


theorem nsq_pt [Fintype H] (Φ : Fn n H) :
    nsq Φ = (Fintype.card (Qubits n → Bool) : ℝ)⁻¹ * ∑ fb, ∑ h, ‖Φ fb h‖ ^ 2 := by
  unfold nsq ip
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun fb _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem bsum_pt (z : Qubits n) (Φ : Fn n H) (fb : Qubits n → Bool) (h : H) :
    (bOp z Φ + bOpAdj z Φ) fb h = ((sN n * ((2 : ℝ) ^ n * fhat fb z) : ℝ) : ℂ) * Φ fb h := by
  have e : bOp z Φ + bOpAdj z Φ = sN n • ∑ x, chi z x • mulX x Φ := by
    unfold bOp bOpAdj
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← smul_add, mulX_eq]; rfl
  rw [e]
  have h2 : (2 : ℝ) ^ n * fhat fb z = ∑ x, chi z x * fval fb x := by
    unfold fhat
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [h2]
  simp only [Pi.smul_apply, Finset.sum_apply, mulX, Complex.real_smul]
  push_cast
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

end H314

noncomputable section
namespace H314

variable {n : ℕ}

section QQ
variable {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]

abbrev HH (n : ℕ) (W E : Type) := Reg (Qubits n × Bool) W × E

/-- flip the target bit -/
def sig (h : HH n W E) : HH n W E := (((h.1.1.1, (h.1.1.2.1, !h.1.1.2.2)), h.1.2), h.2)

/-- the query as an operator on `F` -/
def Qop (Φ : Fn n (HH n W E)) : Fn n (HH n W E) :=
  fun fb => (Matrix.kronecker (queryOn (valueOracle fb) W) (1 : Matrix E E ℂ)).mulVec (Φ fb)

theorem Q_pt (fb : Qubits n → Bool) (v : HH n W E → ℂ) (h : HH n W E) :
    ((Matrix.kronecker (queryOn (valueOracle fb) W) (1 : Matrix E E ℂ)).mulVec v) h =
      v h + (if h.1.1.1 then ((1 - fval fb h.1.1.2.1) / 2 : ℂ) * (v (sig h) - v h) else 0) := by
  obtain ⟨⟨⟨c, x, b⟩, w⟩, e⟩ := h
  have hent : ∀ h' : HH n W E,
      (Matrix.kronecker (queryOn (valueOracle fb) W) (1 : Matrix E E ℂ)) (((c, x, b), w), e) h' =
        if h' = (((c, x, if c then b + fb x else b), w), e) then 1 else 0 := by
    rintro ⟨⟨⟨c', x', b'⟩, w'⟩, e'⟩
    simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, queryOn, ctrl, valueOracle, xorOracle,
      Matrix.one_apply, Matrix.of_apply, Prod.mk.injEq]
    have hb : ∀ a b c : Bool, (a = b + c) = (b = a + c) := by decide
    cases c <;> cases c' <;> simp [hb, eq_comm, and_comm, and_left_comm] <;>
      by_cases he : e = e' <;> by_cases hw : w = w' <;> by_cases hx : x = x' <;> simp [he, hw, hx]
  rw [Matrix.mulVec, dotProduct]
  simp only [hent, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  cases c <;> cases hf : fb x <;> cases b <;> simp [sig, fval, hf] <;> rfl



theorem card_sum_zero {H : Type} (Φ : Fn n H) (S : Finset (Qubits n)) (h : H)
    (h0 : coeff Φ S = 0) : ∑ fb, (charS S fb : ℂ) * Φ fb h = 0 := by
  have := congrFun h0 h
  unfold coeff at this
  simpa [cardK_ne] using this

theorem coeff_pw {H : Type} [Fintype H] (T : Matrix H H ℂ) (Φ : Fn n H) (S : Finset (Qubits n)) :
    coeff (pw T Φ) S = T.mulVec (coeff Φ S) := by
  funext h
  unfold coeff pw
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun fb _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem vanish_step (Φ : Fn n (HH n W E)) (t : ℕ)
    (hΦ : ∀ S : Finset (Qubits n), t < S.card → coeff Φ S = 0)
    (S : Finset (Qubits n)) (hS : t + 1 < S.card) : coeff (Qop Φ) S = 0 := by
  funext h
  have key : ∀ (T : Finset (Qubits n)) (h : HH n W E), t < T.card →
      ∑ fb, (charS T fb : ℂ) * Φ fb h = 0 := fun T h hT => card_sum_zero Φ T h (hΦ T hT)
  show coeff (Qop Φ) S h = 0
  unfold coeff Qop
  simp only [Q_pt]
  rw [mul_eq_zero]; right
  by_cases hc : h.1.1.1 = true
  · simp only [hc, if_true]
    set x := h.1.1.2.1 with hx
    set S' : Finset (Qubits n) := if x ∈ S then S.erase x else insert x S with hS'
    have hχ : ∀ fb, charS S' fb = charS S fb * fval fb x := by
      intro fb; rw [charS_mul_fval]; rw [hS']; split_ifs <;> rfl
    have hcard : t < S'.card := by
      rw [hS']; split_ifs with hm
      · rw [Finset.card_erase_of_mem hm]; omega
      · rw [Finset.card_insert_of_notMem hm]; omega
    have e : ∑ fb, (charS S fb : ℂ) * (Φ fb h + (1 - (fval fb x : ℂ)) / 2 * (Φ fb (sig h) - Φ fb h)) =
        (1 / 2 : ℂ) * ∑ fb, (charS S fb : ℂ) * Φ fb h
        + (1 / 2 : ℂ) * ∑ fb, (charS S fb : ℂ) * Φ fb (sig h)
        - (1 / 2 : ℂ) * ∑ fb, (charS S' fb : ℂ) * Φ fb (sig h)
        + (1 / 2 : ℂ) * ∑ fb, (charS S' fb : ℂ) * Φ fb h := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun fb _ => ?_
      rw [hχ fb]; push_cast; ring
    rw [e, key S h (by omega), key S (sig h) (by omega), key S' h hcard, key S' (sig h) hcard]
    simp
  · simp only [hc]
    simpa using key S h (by omega)

theorem coeff_D {H : Type} (Φ : Fn n H) (S : Finset (Qubits n)) (h : H) :
    coeff (Dop Φ) S h = (S.card : ℂ) * coeff Φ S h := by
  unfold Dop numOp
  rw [coeff_sum]
  simp only [coeff_num]
  rw [← Finset.sum_filter]
  simp

theorem D_bound {H : Type} [Fintype H] (Φ : Fn n H) (t : ℕ)
    (hΦ : ∀ S : Finset (Qubits n), t < S.card → coeff Φ S = 0) :
    (ip Φ (Dop Φ)).re ≤ (t : ℝ) * nsq Φ := by
  rw [nsq_coeff, ip_parseval, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ => ?_
  rw [coeff_D]
  by_cases hS : t < S.card
  · rw [hΦ S hS]; simp
  · have h1 : (star (coeff Φ S h) * ((S.card : ℂ) * coeff Φ S h)).re =
        (S.card : ℝ) * (star (coeff Φ S h) * coeff Φ S h).re := by
      rw [show star (coeff Φ S h) * ((S.card : ℂ) * coeff Φ S h) =
        ((S.card : ℝ) : ℂ) * (star (coeff Φ S h) * coeff Φ S h) by push_cast; ring,
        Complex.re_ofReal_mul]
    rw [h1]
    have h2 : 0 ≤ (star (coeff Φ S h) * coeff Φ S h).re := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
      rw [Complex.ofReal_re]; exact Complex.normSq_nonneg _
    have h3 : (S.card : ℝ) ≤ t := by exact_mod_cast not_lt.mp hS
    exact mul_le_mul_of_nonneg_right h3 h2

theorem stateFn_zero {q : ℕ} (B : NormalForm n q (Qubits n × Bool) W E) :
    B.stateFn 0 = fun _ => (Matrix.kronecker (B.U 0).1 (1 : Matrix E E ℂ)).mulVec
      (WithLp.ofLp B.ψ₀) := by
  funext fb
  simp [NormalForm.stateFn, NormalForm.stateVec, NormalForm.V, act]

theorem stateFn_succ {q : ℕ} (B : NormalForm n q (Qubits n × Bool) W E) (t : Fin q) :
    B.stateFn t.succ = pw (Matrix.kronecker (B.U t.succ).1 (1 : Matrix E E ℂ))
      (Qop (B.stateFn t.castSucc)) := by
  funext fb
  have hV : B.V (valueOracle fb) t.succ =
      (B.U t.succ).1 * queryOn (valueOracle fb) W * B.V (valueOracle fb) t.castSucc := by
    simp [NormalForm.V, Fin.induction_succ]
  have hk : Matrix.kronecker (B.V (valueOracle fb) t.succ) (1 : Matrix E E ℂ) =
      Matrix.kronecker (B.U t.succ).1 (1 : Matrix E E ℂ) *
      (Matrix.kronecker (queryOn (valueOracle fb) W) (1 : Matrix E E ℂ) *
        Matrix.kronecker (B.V (valueOracle fb) t.castSucc) (1 : Matrix E E ℂ)) := by
    rw [hV, Matrix.mul_assoc]
    have h1 := Matrix.mul_kronecker_mul (B.U t.succ).1
      (queryOn (valueOracle fb) W * B.V (valueOracle fb) t.castSucc)
      (1 : Matrix E E ℂ) (1 : Matrix E E ℂ)
    have h2 := Matrix.mul_kronecker_mul (queryOn (valueOracle fb) W)
      (B.V (valueOracle fb) t.castSucc) (1 : Matrix E E ℂ) (1 : Matrix E E ℂ)
    rw [one_mul] at h1 h2
    exact h1.trans (congrArg _ h2)
  show WithLp.ofLp (B.stateVec (valueOracle fb) t.succ) = _
  unfold NormalForm.stateVec act pw Qop NormalForm.stateFn NormalForm.stateVec act
  simp only [Matrix.mulVec_mulVec]
  rw [hk]

theorem vanish {q : ℕ} (B : NormalForm n q (Qubits n × Bool) W E) (t : Fin (q + 1)) :
    ∀ S : Finset (Qubits n), (t : ℕ) < S.card → coeff (B.stateFn t) S = 0 := by
  induction t using Fin.induction with
  | zero =>
    intro S hS
    rw [stateFn_zero]
    funext h
    unfold coeff
    rw [← Finset.sum_mul]
    have h1 := charS_orth S (∅ : Finset (Qubits n))
    have hne : S ≠ ∅ := by
      rintro rfl; simp at hS
    simp only [charS, Finset.prod_empty, mul_one, hne, if_false] at h1
    have h2 : ∑ fb : Qubits n → Bool, (charS S fb : ℂ) = 0 := by
      unfold charS; exact_mod_cast h1
    rw [h2]; simp
  | succ t ih =>
    intro S hS
    rw [stateFn_succ, coeff_pw, vanish_step _ (t : ℕ) (by simpa using ih) S (by simpa using hS)]
    simp
end QQ

end H314


noncomputable section
namespace H314

variable {n : ℕ}

section Lift
variable {H : Type}

/-- pointwise linear operator -/
def LiftL (ℓ : (H → ℂ) →ₗ[ℂ] (H → ℂ)) : Module.End ℝ (Fn n H) where
  toFun Φ := fun fb => ℓ (Φ fb)
  map_add' Φ Ψ := by funext fb; simp
  map_smul' r Φ := by
    funext fb
    show ℓ (r • Φ fb) = r • ℓ (Φ fb)
    exact LinearMap.map_smul_of_tower ℓ r (Φ fb)

theorem LiftL_apply (ℓ : (H → ℂ) →ₗ[ℂ] (H → ℂ)) (Φ : Fn n H) (fb : Qubits n → Bool) :
    LiftL ℓ Φ fb = ℓ (Φ fb) := rfl

theorem coeff_fun (Φ : Fn n H) (S : Finset (Qubits n)) :
    coeff Φ S = (Fintype.card (Qubits n → Bool) : ℂ)⁻¹ • ∑ fb, (charS S fb : ℂ) • Φ fb := by
  funext h
  simp [coeff, Finset.sum_apply]

theorem coeff_lift (ℓ : (H → ℂ) →ₗ[ℂ] (H → ℂ)) (Φ : Fn n H) (S : Finset (Qubits n)) :
    coeff (LiftL ℓ Φ) S = ℓ (coeff Φ S) := by
  rw [coeff_fun, coeff_fun, map_smul, map_sum]
  simp only [map_smul, LiftL_apply]

theorem A_lift (ℓ : (H → ℂ) →ₗ[ℂ] (H → ℂ)) (x : Qubits n) :
    (A x * LiftL ℓ : Module.End ℝ (Fn n H)) = LiftL ℓ * A x := by
  apply LinearMap.ext; intro Φ
  show aOp x (LiftL ℓ Φ) = LiftL ℓ (aOp x Φ)
  apply fn_ext; intro T
  have hc : ∀ Ψ : Fn n H, coeff (aOp x Ψ) T = if x ∉ T then coeff Ψ (insert x T) else 0 := by
    intro Ψ; funext h; rw [coeff_aOp]; split_ifs <;> rfl
  rw [coeff_lift, hc, hc, coeff_lift]
  split_ifs <;> simp

theorem A'_lift (ℓ : (H → ℂ) →ₗ[ℂ] (H → ℂ)) (x : Qubits n) :
    (A' x * LiftL ℓ : Module.End ℝ (Fn n H)) = LiftL ℓ * A' x := by
  apply LinearMap.ext; intro Φ
  show aOpAdj x (LiftL ℓ Φ) = LiftL ℓ (aOpAdj x Φ)
  apply fn_ext; intro T
  have hc : ∀ Ψ : Fn n H, coeff (aOpAdj x Ψ) T = if x ∈ T then coeff Ψ (T.erase x) else 0 := by
    intro Ψ; funext h; rw [coeff_aOpAdj]; split_ifs <;> rfl
  rw [coeff_lift, hc, hc, coeff_lift]
  split_ifs <;> simp

theorem B_lift (ℓ : (H → ℂ) →ₗ[ℂ] (H → ℂ)) (z : Qubits n) :
    (B z * LiftL ℓ : Module.End ℝ (Fn n H)) = LiftL ℓ * B z := by
  unfold B
  rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, A_lift]

theorem B2_lift (ℓ : (H → ℂ) →ₗ[ℂ] (H → ℂ)) (z : Qubits n) :
    (B z * B z * LiftL ℓ : Module.End ℝ (Fn n H)) = LiftL ℓ * (B z * B z) := by
  rw [mul_assoc, B_lift, ← mul_assoc, B_lift, mul_assoc]

theorem X_lift (ℓ : (H → ℂ) →ₗ[ℂ] (H → ℂ)) (x : Qubits n) :
    ((A x + A' x) * LiftL ℓ : Module.End ℝ (Fn n H)) = LiftL ℓ * (A x + A' x) := by
  rw [add_mul, mul_add, A_lift, A'_lift]

theorem ring_comm {R ι : Type} [Ring R] [Fintype ι] (Bw M : R) (X L : ι → R) (hBM : Bw * M = M * Bw)
    (hBL : ∀ x, Bw * L x = L x * Bw) (hXL : ∀ x, X x * L x = L x * X x)
    (hLL : ∀ x, L x * L x = L x) :
    Bw * (1 - M + ∑ x, X x * (L x * M)) = (1 - M + ∑ x, X x * (L x * M)) * Bw +
      ∑ x, L x * ((Bw * X x - X x * Bw) * (L x * M)) := by
  rw [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, hBM, Finset.mul_sum, Finset.sum_mul,
    add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have e1 : X x * (L x * M) * Bw = X x * Bw * (L x * M) := by
    calc X x * (L x * M) * Bw = X x * (L x * (M * Bw)) := by noncomm_ring
      _ = X x * (L x * (Bw * M)) := by rw [hBM]
      _ = X x * ((L x * Bw) * M) := by noncomm_ring
      _ = X x * ((Bw * L x) * M) := by rw [hBL]
      _ = X x * Bw * (L x * M) := by noncomm_ring
  have e3 : L x * (Bw * X x - X x * Bw) = (Bw * X x - X x * Bw) * L x := by
    calc L x * (Bw * X x - X x * Bw) = (L x * Bw) * X x - (L x * X x) * Bw := by noncomm_ring
      _ = (Bw * L x) * X x - (X x * L x) * Bw := by rw [hBL, hXL]
      _ = Bw * (L x * X x) - X x * (L x * Bw) := by noncomm_ring
      _ = Bw * (X x * L x) - X x * (Bw * L x) := by rw [hXL, hBL]
      _ = (Bw * X x - X x * Bw) * L x := by noncomm_ring
  have e2 : L x * ((Bw * X x - X x * Bw) * (L x * M)) = (Bw * X x - X x * Bw) * (L x * M) := by
    calc L x * ((Bw * X x - X x * Bw) * (L x * M))
        = (L x * (Bw * X x - X x * Bw)) * (L x * M) := by noncomm_ring
      _ = (Bw * X x - X x * Bw) * L x * (L x * M) := by rw [e3]
      _ = (Bw * X x - X x * Bw) * ((L x * L x) * M) := by noncomm_ring
      _ = (Bw * X x - X x * Bw) * (L x * M) := by rw [hLL]
  rw [e1, e2]; noncomm_ring

theorem ip_sub [Fintype H] (Φ Ψ Ψ' : Fn n H) : ip Φ (Ψ - Ψ') = ip Φ Ψ - ip Φ Ψ' := by
  unfold ip
  simp [mul_sub, Finset.sum_sub_distrib]

theorem num_nonneg [Fintype H] (x : Qubits n) (Φ : Fn n H) : 0 ≤ (ip Φ (numOp x Φ)).re := by
  rw [ip_parseval, Complex.re_sum]
  refine Finset.sum_nonneg fun S _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun h _ => ?_
  unfold numOp
  rw [coeff_num]
  split_ifs
  · rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  · simp

theorem nsq_zero [Fintype H] : nsq (0 : Fn n H) = 0 := by simp [nsq, ip]

theorem nsq_nonneg [Fintype H] (Φ : Fn n H) : 0 ≤ nsq Φ := by
  rw [nsq_pt]; positivity

/-- Minkowski for families -/
theorem mink [Fintype H] (F G : Qubits n → Fn n H) :
    Real.sqrt (∑ w, nsq (F w + G w)) ≤ Real.sqrt (∑ w, nsq (F w)) + Real.sqrt (∑ w, nsq (G w)) := by
  let emb : (Qubits n → Fn n H) → EuclideanSpace ℂ (Qubits n × ((Qubits n → Bool) × H)) :=
    fun F => WithLp.toLp 2 fun p => F p.1 p.2.1 p.2.2
  have hn : ∀ F : Qubits n → Fn n H, ∑ w, nsq (F w) =
      (Fintype.card (Qubits n → Bool) : ℝ)⁻¹ * ‖emb F‖ ^ 2 := by
    intro F
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [nsq_pt, Fintype.sum_prod_type]
  have hs : ∀ F : Qubits n → Fn n H, Real.sqrt (∑ w, nsq (F w)) =
      Real.sqrt ((Fintype.card (Qubits n → Bool) : ℝ)⁻¹) * ‖emb F‖ := by
    intro F
    rw [hn, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
  have he : emb (fun w => F w + G w) = emb F + emb G := rfl
  rw [hs, hs, hs, he, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)

end Lift
end H314

noncomputable section
namespace H314

variable {n : ℕ}

section QQ2
variable {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]

theorem sig_sig (h : HH n W E) : sig (sig h) = h := by
  obtain ⟨⟨⟨c, x, b⟩, w⟩, e⟩ := h
  simp [sig]

def sigE : HH n W E ≃ HH n W E := ⟨sig, sig, sig_sig, sig_sig⟩

/-- projection onto control `1`, target `|−⟩` -/
def mL : (HH n W E → ℂ) →ₗ[ℂ] (HH n W E → ℂ) where
  toFun v := fun h => if h.1.1.1 then (v h - v (sig h)) / 2 else 0
  map_add' v v' := by
    funext h; simp only [Pi.add_apply]; split_ifs
    · ring
    · simp
  map_smul' r v := by
    funext h; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs
    · ring
    · simp

/-- restriction to address `x` -/
def rL (x : Qubits n) : (HH n W E → ℂ) →ₗ[ℂ] (HH n W E → ℂ) where
  toFun v := fun h => if h.1.1.2.1 = x then v h else 0
  map_add' v v' := by
    funext h; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' r v := by
    funext h; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

def Xl {H : Type} (x : Qubits n) : Module.End ℝ (Fn n H) := A x + A' x

theorem X_apply {H : Type} (x : Qubits n) (Φ : Fn n H) : Xl x Φ = mulX x Φ := by
  rw [mulX_eq]; rfl

def QE : Module.End ℝ (Fn n (HH n W E)) :=
  1 - LiftL mL + ∑ x, Xl x * (LiftL (rL x) * LiftL mL)

theorem QE_apply (Φ : Fn n (HH n W E)) : QE Φ = Qop Φ := by
  funext fb h
  unfold QE Qop
  rw [Q_pt]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply,
    Module.End.one_apply, X_apply, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, mulX]
  have h1 : ∀ x : Qubits n, LiftL (rL x) (LiftL mL Φ) fb h =
      if h.1.1.2.1 = x then (if h.1.1.1 then (Φ fb h - Φ fb (sig h)) / 2 else 0) else 0 :=
    fun x => rfl
  have h2 : LiftL mL Φ fb h = if h.1.1.1 then (Φ fb h - Φ fb (sig h)) / 2 else 0 := rfl
  simp only [h1, h2, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  split_ifs <;> ring

theorem rL_idem (x : Qubits n) :
    (LiftL (rL x) * LiftL (rL x) : Module.End ℝ (Fn n (HH n W E))) = LiftL (rL x) := by
  apply LinearMap.ext; intro Φ
  funext fb h
  show (if h.1.1.2.1 = x then (if h.1.1.2.1 = x then Φ fb h else 0) else 0) =
    if h.1.1.2.1 = x then Φ fb h else 0
  split_ifs <;> rfl

/-- the commutator identity -/
theorem comm_id (w : Qubits n) (Φ : Fn n (HH n W E)) :
    bOp w (bOp w (Qop Φ)) = Qop (bOp w (bOp w Φ)) +
      ∑ x, LiftL (rL x) (bOp w (bOp w (mulX x (LiftL (rL x) (LiftL mL Φ)))) -
        mulX x (bOp w (bOp w (LiftL (rL x) (LiftL mL Φ))))) := by
  have h := ring_comm (B w * B w : Module.End ℝ (Fn n (HH n W E))) (LiftL mL)
    (fun x => Xl x) (fun x => LiftL (rL x)) (B2_lift _ _) (fun x => B2_lift _ _)
    (fun x => X_lift _ _) rL_idem
  have h' := congrArg (fun T : Module.End ℝ (Fn n (HH n W E)) => T Φ) h
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply,
    Module.End.one_apply, X_apply, B_apply] at h'
  rw [← QE_apply, ← QE_apply]
  unfold QE
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply,
    Module.End.one_apply, X_apply]
  exact h'


/-! norm facts -/

theorem nsq_le_of_pt {H : Type} [Fintype H] (Φ Ψ : Fn n H)
    (h : ∀ fb, ∑ h, ‖Φ fb h‖ ^ 2 ≤ ∑ h, ‖Ψ fb h‖ ^ 2) : nsq Φ ≤ nsq Ψ := by
  rw [nsq_pt, nsq_pt]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun fb _ => h fb) (by positivity)

theorem nsq_eq_of_pt {H : Type} [Fintype H] (Φ Ψ : Fn n H)
    (h : ∀ fb, ∑ h, ‖Φ fb h‖ ^ 2 = ∑ h, ‖Ψ fb h‖ ^ 2) : nsq Φ = nsq Ψ := by
  rw [nsq_pt, nsq_pt]
  congr 1
  exact Finset.sum_congr rfl fun fb _ => h fb

theorem nsq_Qop (Ψ : Fn n (HH n W E)) : nsq (Qop Ψ) = nsq Ψ := by
  apply nsq_eq_of_pt
  intro fb
  let τ : HH n W E → HH n W E := fun h => if h.1.1.1 = true ∧ fb h.1.1.2.1 = true then sig h else h
  have hττ : ∀ h, τ (τ h) = h := by
    rintro ⟨⟨⟨c, x, b⟩, w⟩, e⟩
    by_cases hc : c = true ∧ fb x = true
    · simp [τ, sig, hc]
    · simp [τ, hc]
  let τE : HH n W E ≃ HH n W E := ⟨τ, τ, hττ, hττ⟩
  have hQ : ∀ h, Qop Ψ fb h = Ψ fb (τE h) := by
    intro h
    show ((Matrix.kronecker (queryOn (valueOracle fb) W) (1 : Matrix E E ℂ)).mulVec (Ψ fb)) h =
      Ψ fb (τ h)
    rw [Q_pt]
    by_cases hc : h.1.1.1 = true
    · by_cases hf : fb h.1.1.2.1 = true
      · simp [τ, hc, hf, fval]
      · simp [τ, hc, hf, fval]
    · simp [τ, hc]
  simp only [hQ]
  exact Equiv.sum_comp τE (fun h => ‖Ψ fb h‖ ^ 2)

theorem nsq_sum_r (Y : Qubits n → Fn n (HH n W E)) :
    nsq (∑ x, LiftL (rL x) (Y x)) ≤ ∑ x, nsq (Y x) := by
  have key : ∀ fb : Qubits n → Bool, ∑ h, ‖(∑ x, LiftL (rL x) (Y x)) fb h‖ ^ 2 ≤
      ∑ x, ∑ h, ‖Y x fb h‖ ^ 2 := by
    intro fb
    calc ∑ h, ‖(∑ x, LiftL (rL x) (Y x)) fb h‖ ^ 2 ≤ ∑ h, ∑ x, ‖Y x fb h‖ ^ 2 := by
          refine Finset.sum_le_sum fun h _ => ?_
          have h1 : (∑ x, LiftL (rL x) (Y x)) fb h = Y h.1.1.2.1 fb h := by
            simp only [Finset.sum_apply]
            have : ∀ x : Qubits n, LiftL (rL x) (Y x) fb h =
                if h.1.1.2.1 = x then Y x fb h else 0 := fun x => rfl
            simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]
          rw [h1]
          exact Finset.single_le_sum (f := fun x => ‖Y x fb h‖ ^ 2) (fun x _ => by positivity)
            (Finset.mem_univ _)
      _ = ∑ x, ∑ h, ‖Y x fb h‖ ^ 2 := Finset.sum_comm
  simp only [nsq_pt]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ fb, ∑ h, ‖(∑ x, LiftL (rL x) (Y x)) fb h‖ ^ 2 ≤ ∑ fb, ∑ x, ∑ h, ‖Y x fb h‖ ^ 2 :=
        Finset.sum_le_sum fun fb _ => key fb
    _ = ∑ x, ∑ fb, ∑ h, ‖Y x fb h‖ ^ 2 := Finset.sum_comm

theorem nsq_r_sum (G : Fn n (HH n W E)) : ∑ x, nsq (LiftL (rL x) G) = nsq G := by
  simp only [nsq_pt]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun fb _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  have : ∀ x : Qubits n, ‖LiftL (rL x) G fb h‖ ^ 2 = if h.1.1.2.1 = x then ‖G fb h‖ ^ 2 else 0 := by
    intro x
    show ‖(if h.1.1.2.1 = x then G fb h else 0)‖ ^ 2 = _
    split_ifs <;> simp
  simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem nsq_m (Φ : Fn n (HH n W E)) : nsq (LiftL mL Φ) ≤ nsq Φ := by
  apply nsq_le_of_pt
  intro fb
  have h1 : ∀ h : HH n W E, ‖LiftL mL Φ fb h‖ ^ 2 ≤ (‖Φ fb h‖ ^ 2 + ‖Φ fb (sig h)‖ ^ 2) / 2 := by
    intro h
    show ‖(if h.1.1.1 then (Φ fb h - Φ fb (sig h)) / 2 else 0)‖ ^ 2 ≤ _
    split_ifs
    · rw [norm_div]
      have h3 : ‖Φ fb h - Φ fb (sig h)‖ ≤ ‖Φ fb h‖ + ‖Φ fb (sig h)‖ := norm_sub_le _ _
      have h4 := norm_nonneg (Φ fb h - Φ fb (sig h))
      have h5 : ‖(2 : ℂ)‖ = 2 := by simp
      rw [h5, div_pow]
      nlinarith [sq_nonneg (‖Φ fb h‖ - ‖Φ fb (sig h)‖), norm_nonneg (Φ fb h),
        norm_nonneg (Φ fb (sig h))]
    · simp; positivity
  have h2 : ∑ h : HH n W E, ‖Φ fb (sig h)‖ ^ 2 = ∑ h : HH n W E, ‖Φ fb h‖ ^ 2 :=
    Equiv.sum_comp sigE (fun h => ‖Φ fb h‖ ^ 2)
  calc ∑ h, ‖LiftL mL Φ fb h‖ ^ 2 ≤ ∑ h : HH n W E, (‖Φ fb h‖ ^ 2 + ‖Φ fb (sig h)‖ ^ 2) / 2 :=
        Finset.sum_le_sum fun h _ => h1 h
    _ = ∑ h, ‖Φ fb h‖ ^ 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, h2]; ring

theorem lift_vanish {H : Type} (ℓ : (H → ℂ) →ₗ[ℂ] (H → ℂ)) (Φ : Fn n H) (t : ℕ)
    (hΦ : ∀ S : Finset (Qubits n), t < S.card → coeff Φ S = 0) :
    ∀ S : Finset (Qubits n), t < S.card → coeff (LiftL ℓ Φ) S = 0 := by
  intro S hS
  rw [coeff_lift, hΦ S hS, map_zero]

def Cc (Φ : Fn n (HH n W E)) (w x : Qubits n) : Fn n (HH n W E) :=
  bOp w (bOp w (mulX x (LiftL (rL x) (LiftL mL Φ)))) -
    mulX x (bOp w (bOp w (LiftL (rL x) (LiftL mL Φ))))

theorem comm_id' (w : Qubits n) (Φ : Fn n (HH n W E)) :
    bOp w (bOp w (Qop Φ)) = Qop (bOp w (bOp w Φ)) + ∑ x, LiftL (rL x) (Cc Φ w x) :=
  comm_id w Φ

theorem Cc_sum (Φ : Fn n (HH n W E)) (x : Qubits n) :
    ∑ w, nsq (Cc Φ w x) = 4 / (2 : ℝ) ^ n * (ip (LiftL (rL x) (LiftL mL Φ))
      (Dop (LiftL (rL x) (LiftL mL Φ)) - numOp x (LiftL (rL x) (LiftL mL Φ)))).re :=
  part3 x _

theorem h3_bound (Φ : Fn n (HH n W E)) (t : ℕ)
    (hΦ : ∀ S : Finset (Qubits n), t < S.card → coeff Φ S = 0) :
    ∑ w, nsq (∑ x, LiftL (rL x) (Cc Φ w x)) ≤ 4 / (2 : ℝ) ^ n * ((t : ℝ) * nsq Φ) := by
  calc ∑ w, nsq (∑ x, LiftL (rL x) (Cc Φ w x)) ≤ ∑ w, ∑ x, nsq (Cc Φ w x) :=
        Finset.sum_le_sum fun w _ => nsq_sum_r _
    _ = ∑ x, ∑ w, nsq (Cc Φ w x) := Finset.sum_comm
    _ ≤ ∑ x, 4 / (2 : ℝ) ^ n * ((t : ℝ) * nsq (LiftL (rL x) (LiftL mL Φ))) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [Cc_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [ip_sub, Complex.sub_re]
        have ha := D_bound (LiftL (rL x) (LiftL mL Φ)) t
          (lift_vanish _ _ t (lift_vanish _ _ t hΦ))
        have hb := num_nonneg x (LiftL (rL x) (LiftL mL Φ))
        linarith
    _ = 4 / (2 : ℝ) ^ n * ((t : ℝ) * nsq (LiftL mL Φ)) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, nsq_r_sum]
    _ ≤ 4 / (2 : ℝ) ^ n * ((t : ℝ) * nsq Φ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left (nsq_m Φ) (by positivity)

def Fq (Φ : Fn n (HH n W E)) (w : Qubits n) : Fn n (HH n W E) := Qop (bOp w (bOp w Φ))
def Gq (Φ : Fn n (HH n W E)) (w : Qubits n) : Fn n (HH n W E) := ∑ x, LiftL (rL x) (Cc Φ w x)

theorem step_bound (Φ : Fn n (HH n W E)) (t : ℕ)
    (hΦ : ∀ S : Finset (Qubits n), t < S.card → coeff Φ S = 0) :
    lam (Qop Φ) ≤ lam Φ + Real.sqrt (4 / (2 : ℝ) ^ n * ((t : ℝ) * nsq Φ)) := by
  have hw : ∀ w, bOp w (bOp w (Qop Φ)) = Fq Φ w + Gq Φ w := fun w => comm_id' w Φ
  have h1 : lam (Qop Φ) = Real.sqrt (∑ w, nsq (Fq Φ w + Gq Φ w)) := by
    unfold lam
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun w _ => congrArg nsq (hw w))
  have h2 : Real.sqrt (∑ w, nsq (Fq Φ w)) = lam Φ := by
    unfold lam
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun w _ => nsq_Qop _)
  have h3 : ∑ w, nsq (Gq Φ w) ≤ 4 / (2 : ℝ) ^ n * ((t : ℝ) * nsq Φ) := h3_bound Φ t hΦ
  have h4 := mink (Fq Φ) (Gq Φ)
  have h5 := Real.sqrt_le_sqrt h3
  rw [h1]
  rw [h2] at h4
  linarith

end QQ2
end H314

noncomputable section
namespace H314

variable {n : ℕ}

theorem normsq_dot {H : Type} [Fintype H] (v : H → ℂ) :
    ((∑ h, ‖v h‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
  rw [dotProduct]
  push_cast
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']

theorem unitary_normsq {H : Type} [Fintype H] [DecidableEq H] (K : Matrix H H ℂ)
    (hK : K.conjTranspose * K = 1) (v : H → ℂ) :
    ∑ h, ‖(K.mulVec v) h‖ ^ 2 = ∑ h, ‖v h‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [normsq_dot, normsq_dot, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    hK, Matrix.vecMul_one]

section QQ3
variable {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]

theorem kron_unitary (U : Matrix.unitaryGroup (Reg (Qubits n × Bool) W) ℂ) :
    (Matrix.kronecker U.1 (1 : Matrix E E ℂ)).conjTranspose *
      Matrix.kronecker U.1 (1 : Matrix E E ℂ) = 1 := by
  have h1 : (Matrix.kronecker U.1 (1 : Matrix E E ℂ)).conjTranspose =
      Matrix.kronecker U.1.conjTranspose (1 : Matrix E E ℂ) := by
    have := Matrix.conjTranspose_kronecker U.1 (1 : Matrix E E ℂ)
    rw [Matrix.conjTranspose_one] at this
    exact this
  have h2 := Matrix.mul_kronecker_mul U.1.conjTranspose U.1 (1 : Matrix E E ℂ) (1 : Matrix E E ℂ)
  have h3 : U.1.conjTranspose * U.1 = 1 := by
    have := Matrix.UnitaryGroup.star_mul_self U
    rwa [Matrix.star_eq_conjTranspose] at this
  rw [h3, one_mul] at h2
  rw [h1]
  exact h2.symm.trans Matrix.one_kronecker_one

theorem nsq_pwU (U : Matrix.unitaryGroup (Reg (Qubits n × Bool) W) ℂ) (Ψ : Fn n (HH n W E)) :
    nsq (pw (Matrix.kronecker U.1 (1 : Matrix E E ℂ)) Ψ) = nsq Ψ :=
  nsq_eq_of_pt _ _ fun fb => unitary_normsq _ (kron_unitary U) (Ψ fb)

theorem pw_eq_lift {H : Type} [Fintype H] [DecidableEq H] (K : Matrix H H ℂ) (Ψ : Fn n H) :
    pw K Ψ = LiftL (Matrix.mulVecLin K) Ψ := rfl

theorem bb_pw {H : Type} [Fintype H] [DecidableEq H] (K : Matrix H H ℂ) (Ψ : Fn n H) (z : Qubits n) :
    bOp z (bOp z (pw K Ψ)) = pw K (bOp z (bOp z Ψ)) := by
  have h := congrArg (fun T : Module.End ℝ (Fn n H) => T Ψ) (B2_lift (Matrix.mulVecLin K) z)
  simp only [Module.End.mul_apply, B_apply] at h
  rw [pw_eq_lift, pw_eq_lift]
  exact h

theorem lam_pwU (U : Matrix.unitaryGroup (Reg (Qubits n × Bool) W) ℂ) (Ψ : Fn n (HH n W E)) :
    lam (pw (Matrix.kronecker U.1 (1 : Matrix E E ℂ)) Ψ) = lam Ψ := by
  unfold lam
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun z _ => ?_)
  rw [bb_pw, nsq_pwU]

theorem nsq_state {q : ℕ} (B : NormalForm n q (Qubits n × Bool) W E) (t : Fin (q + 1)) :
    nsq (B.stateFn t) = 1 := by
  induction t using Fin.induction with
  | zero =>
    rw [stateFn_zero, nsq_pt]
    have h1 : ∀ fb : Qubits n → Bool, ∑ h, ‖(fun _ : Qubits n → Bool =>
        (Matrix.kronecker (B.U 0).1 (1 : Matrix E E ℂ)).mulVec (WithLp.ofLp B.ψ₀)) fb h‖ ^ 2 = 1 := by
      intro fb
      show ∑ h, ‖((Matrix.kronecker (B.U 0).1 (1 : Matrix E E ℂ)).mulVec (WithLp.ofLp B.ψ₀)) h‖ ^ 2 = 1
      rw [unitary_normsq _ (kron_unitary (B.U 0))]
      have := EuclideanSpace.norm_sq_eq B.ψ₀
      rw [B.ψ₀_unit] at this
      rw [← this]; norm_num
    rw [Finset.sum_congr rfl fun fb _ => h1 fb]
    simp
  | succ t ih =>
    rw [stateFn_succ, nsq_pwU, nsq_Qop, ih]

theorem lam_zero {q : ℕ} (B : NormalForm n q (Qubits n × Bool) W E) : lam (B.stateFn 0) = 0 := by
  have hv := vanish B 0
  have ha : ∀ x : Qubits n, aOp x (B.stateFn 0) = 0 := by
    intro x
    apply fn_ext; intro T; funext h
    rw [coeff_aOp, coeff_zero]
    split_ifs with hx
    · rfl
    · rw [hv (insert x T) (by simp)]; rfl
  have hb : ∀ z : Qubits n, bOp z (B.stateFn 0) = 0 := by
    intro z
    unfold bOp
    simp [ha]
  have hb0 : ∀ z : Qubits n, bOp z (0 : Fn n (HH n W E)) = 0 := by
    intro z; rw [← B_apply]; exact map_zero _
  unfold lam
  simp [hb, hb0, nsq_zero]

theorem step_state {q : ℕ} (B : NormalForm n q (Qubits n × Bool) W E) (t : Fin q) :
    lam (B.stateFn t.succ) ≤ lam (B.stateFn t.castSucc) +
      2 * Real.sqrt ((t : ℝ) / (2 : ℝ) ^ n) := by
  rw [stateFn_succ, lam_pwU]
  have h := step_bound (B.stateFn t.castSucc) t (by simpa using vanish B t.castSucc)
  rw [nsq_state, mul_one] at h
  have e : Real.sqrt (4 / (2 : ℝ) ^ n * (t : ℝ)) = 2 * Real.sqrt ((t : ℝ) / (2 : ℝ) ^ n) := by
    rw [show 4 / (2 : ℝ) ^ n * (t : ℝ) = 2 ^ 2 * ((t : ℝ) / (2 : ℝ) ^ n) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [e] at h
  exact_mod_cast h

end QQ3

theorem sqrt_sum_le (q : ℕ) :
    ∑ t ∈ Finset.range q, Real.sqrt (t : ℝ) ≤ 2 / 3 * (q : ℝ) ^ (3 / 2 : ℝ) := by
  have hp : ∀ k : ℕ, (k : ℝ) ^ (3 / 2 : ℝ) = (k : ℝ) * Real.sqrt k := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hk', Real.rpow_one,
        Real.sqrt_eq_rpow]
  induction q with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, hp]
    rw [hp] at ih
    set a := Real.sqrt (k : ℝ) with ha
    set b := Real.sqrt ((k + 1 : ℕ) : ℝ) with hb
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hb0 : 0 ≤ b := Real.sqrt_nonneg _
    have ha2 : a * a = k := Real.mul_self_sqrt (by positivity)
    have hb2 : b * b = (k : ℝ) + 1 := by
      rw [hb, Real.mul_self_sqrt (by positivity)]; push_cast; ring
    have key : 0 ≤ (b - a) ^ 2 * (2 * b + a) := by positivity
    have e1 : ((k + 1 : ℕ) : ℝ) = b * b := by rw [hb2]; push_cast; ring
    rw [e1]
    rw [← ha2] at ih
    have hk1 : b * b = a * a + 1 := by rw [hb2, ha2]
    nlinarith [key, hk1, mul_nonneg ha0 hb0]

end H314


noncomputable section
namespace H314

variable {n : ℕ}

section RR
variable {H : Type} [Fintype H]

theorem rip_pt (Φ Ψ : Fn n H) : (ip Φ Ψ).re = (Fintype.card (Qubits n → Bool) : ℝ)⁻¹ *
    ∑ fb, ∑ h, ((Φ fb h).re * (Ψ fb h).re + (Φ fb h).im * (Ψ fb h).im) := by
  unfold ip
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun fb _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp [Complex.mul_re]

/-- the real inner product on `F` -/
def R : Fn n H →ₗ[ℝ] Fn n H →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun Φ Ψ => (ip Φ Ψ).re)
    (fun Φ Φ' Ψ => by
      simp only [rip_pt]
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun fb _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp only [Pi.add_apply, Complex.add_re, Complex.add_im]; ring)
    (fun c Φ Ψ => by
      simp only [rip_pt, smul_eq_mul]
      rw [mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun fb _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp only [Pi.smul_apply, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring)
    (fun Φ Ψ Ψ' => by
      simp only [rip_pt]
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun fb _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp only [Pi.add_apply, Complex.add_re, Complex.add_im]; ring)
    (fun c Φ Ψ => by
      simp only [rip_pt, smul_eq_mul]
      rw [mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun fb _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp only [Pi.smul_apply, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring)

theorem R_apply (Φ Ψ : Fn n H) : R Φ Ψ = (ip Φ Ψ).re := rfl
theorem R_self (Φ : Fn n H) : R Φ Φ = nsq Φ := rfl

theorem R_comm (Φ Ψ : Fn n H) : R Φ Ψ = R Ψ Φ := by
  rw [R_apply, R_apply, rip_pt, rip_pt]
  congr 1
  refine Finset.sum_congr rfl fun fb _ => ?_
  refine Finset.sum_congr rfl fun h _ => ?_
  ring

theorem R_par (Φ Ψ : Fn n H) :
    R Φ Ψ = ∑ S : Finset (Qubits n), ∑ h, (star (coeff Φ S h) * coeff Ψ S h).re := by
  rw [R_apply, ip_parseval, Complex.re_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Complex.re_sum]

theorem adjA (x : Qubits n) (Φ Ψ : Fn n H) : R (A' x Φ) Ψ = R Φ (A x Ψ) := by
  rw [R_par, R_par]
  have h := reindex x (fun S => ∑ h, (star (coeff Φ (S.erase x) h) * coeff Ψ S h).re)
  have e1 : ∀ S : Finset (Qubits n), ∑ h, (star (coeff (A' x Φ) S h) * coeff Ψ S h).re =
      if x ∈ S then ∑ h, (star (coeff Φ (S.erase x) h) * coeff Ψ S h).re else 0 := by
    intro S
    simp only [A'_apply, coeff_aOpAdj]
    split_ifs <;> simp
  have e2 : ∀ S : Finset (Qubits n), ∑ h, (star (coeff Φ S h) * coeff (A x Ψ) S h).re =
      if x ∉ S then ∑ h, (star (coeff Φ ((insert x S).erase x) h) * coeff Ψ (insert x S) h).re
        else 0 := by
    intro S
    simp only [A_apply, coeff_aOp]
    split_ifs with hx
    · simp
    · rw [Finset.erase_insert hx]
  simp only [e1, e2]
  exact h.symm

theorem adjB (z : Qubits n) (Φ Ψ : Fn n H) : R (B' z Φ) Ψ = R Φ (B z Ψ) := by
  unfold B B'
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, adjA]

/-- `D` as an endomorphism -/
def DD : Module.End ℝ (Fn n H) := ∑ x, A' x * A x

theorem DD_ge (z : Qubits n) (Ψ : Fn n H) : nsq (B z Ψ) ≤ R Ψ (DD Ψ) := by
  have h : R Ψ (DD Ψ) = ∑ w, nsq (B w Ψ) := by
    unfold DD
    rw [← part1]
    simp only [LinearMap.sum_apply, Module.End.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [R_comm, adjB]; rfl
  rw [h]
  exact Finset.single_le_sum (f := fun w => nsq (B w Ψ)) (fun w _ => nsq_nonneg _) (Finset.mem_univ z)

theorem comm_vec (z : Qubits n) (Ψ : Fn n H) :
    B z (B' z Ψ) = B' z (B z Ψ) + Ψ - (2 / (2 : ℝ) ^ n) • DD Ψ := by
  have h := congrArg (fun T : Module.End ℝ (Fn n H) => T Ψ) (part2 (H := H) z)
  simp only [LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, LinearMap.smul_apply] at h
  unfold DD
  rw [sub_eq_iff_eq_add] at h
  rw [h]; abel

theorem perz (z : Qubits n) (φ : Fn n H) :
    nsq (B z φ + B' z φ) ≤ 2 * (1 - 1 / (2 : ℝ) ^ n) *
      (nsq φ + nsq (B z (B z φ)) - nsq (B' z (B z φ) - φ)) + nsq φ + 2 * R φ (B z (B z φ)) := by
  have hN : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hN' : 0 ≤ 1 - 1 / (2 : ℝ) ^ n := by
    rw [sub_nonneg, div_le_one (by positivity)]; exact hN
  have x1 : R φ (B' z (B z φ)) = nsq (B z φ) := by rw [R_comm, adjB]; rfl
  have e1 : nsq (B z φ + B' z φ) = nsq (B z φ) + 2 * R (B' z φ) (B z φ) + R (B' z φ) (B' z φ) := by
    rw [← R_self, ← R_self]
    simp only [map_add, LinearMap.add_apply]
    rw [R_comm (B z φ) (B' z φ)]; ring
  have e2 : R (B' z φ) (B' z φ) = nsq (B z φ) + nsq φ - 2 / (2 : ℝ) ^ n * R φ (DD φ) := by
    rw [adjB, comm_vec]
    simp only [map_add, map_sub, map_smul, smul_eq_mul, x1, R_self]
  have e3 : nsq (B' z (B z φ) - φ) =
      nsq (B' z (B z φ)) - 2 * nsq (B z φ) + nsq φ := by
    rw [← R_self (B' z (B z φ) - φ)]
    simp only [map_sub, LinearMap.sub_apply, R_self]
    rw [R_comm (B' z (B z φ)) φ, x1]; ring
  have e4 : nsq (B' z (B z φ)) = nsq (B z (B z φ)) + nsq (B z φ)
      - 2 / (2 : ℝ) ^ n * R (B z φ) (DD (B z φ)) := by
    rw [← R_self (B' z (B z φ)), adjB, comm_vec]
    simp only [map_add, map_sub, map_smul, smul_eq_mul, R_self]
    rw [R_comm (B z φ) (B' z (B z (B z φ))), adjB, R_self]
  have p1 := DD_ge z φ
  have p2 : 0 ≤ R (B z φ) (DD (B z φ)) := (nsq_nonneg _).trans (DD_ge z (B z φ))
  have hpos : 0 ≤ 2 / (2 : ℝ) ^ n := by positivity
  have k1 : nsq (B z φ + B' z φ) ≤ 2 * (1 - 1 / (2 : ℝ) ^ n) * nsq (B z φ) + nsq φ
      + 2 * R φ (B z (B z φ)) := by
    rw [e1, e2, adjB]
    have := mul_le_mul_of_nonneg_left p1 hpos
    have e : 2 * (1 - 1 / (2 : ℝ) ^ n) * nsq (B z φ) = 2 * nsq (B z φ) - 2 / (2 : ℝ) ^ n * nsq (B z φ) := by
      ring
    rw [e]; linarith
  have k2 : nsq (B z φ) ≤ nsq φ + nsq (B z (B z φ)) - nsq (B' z (B z φ) - φ) := by
    rw [e3, e4]
    have := mul_nonneg hpos p2
    linarith
  have := mul_le_mul_of_nonneg_left k2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hN')
  linarith

theorem young (F G : Fn n H) (μ : ℝ) (hμ : 0 < μ) :
    2 * R F G ≤ μ * nsq F + μ⁻¹ * nsq G := by
  have h := nsq_nonneg (μ • F - G)
  rw [← R_self] at h
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, R_self] at h
  rw [R_comm G F] at h
  have h2 : 0 ≤ μ * nsq F - 2 * R F G + μ⁻¹ * nsq G := by
    have : μ * nsq F - 2 * R F G + μ⁻¹ * nsq G =
        μ⁻¹ * (μ * (μ * nsq F - R F G) - (μ * R F G - nsq G)) := by
      field_simp; ring
    rw [this]; exact mul_nonneg (by positivity) h
  linarith

theorem cs_sum (F G : Qubits n → Fn n H) (lamv : ℝ) (hl : 0 ≤ lamv)
    (hF : ∑ z, nsq (F z) = 1) (hG : ∑ z, nsq (G z) ≤ lamv ^ 2) :
    ∑ z, R (F z) (G z) ≤ lamv := by
  have key : ∀ μ : ℝ, 0 < μ → 2 * ∑ z, R (F z) (G z) ≤ μ + μ⁻¹ * ∑ z, nsq (G z) := by
    intro μ hμ
    calc 2 * ∑ z, R (F z) (G z) = ∑ z, 2 * R (F z) (G z) := Finset.mul_sum _ _ _
      _ ≤ ∑ z, (μ * nsq (F z) + μ⁻¹ * nsq (G z)) := Finset.sum_le_sum fun z _ => young _ _ μ hμ
      _ = μ + μ⁻¹ * ∑ z, nsq (G z) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hF, mul_one]
  rcases hl.lt_or_eq with hpos | h0
  · have h1 := key lamv hpos
    have h2 : lamv⁻¹ * ∑ z, nsq (G z) ≤ lamv⁻¹ * lamv ^ 2 :=
      mul_le_mul_of_nonneg_left hG (by positivity)
    have h3 : lamv⁻¹ * lamv ^ 2 = lamv := by field_simp
    linarith
  · rw [← h0] at hG ⊢
    by_contra hc
    rw [not_le] at hc
    have h1 := key _ hc
    have h2 : (∑ z, R (F z) (G z))⁻¹ * ∑ z, nsq (G z) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by simpa using hG)
    linarith

end RR

section PP
variable {H : Type} [Fintype H] [DecidableEq H] {ι : Type} [Fintype ι]

theorem proj_sum_normsq (K : ι → Matrix H H ℂ) (hh : ∀ z, (K z).conjTranspose = K z)
    (hi : ∀ z, K z * K z = K z) (hs : ∑ z, K z = 1) (v : H → ℂ) :
    ∑ z, ∑ h, ‖((K z).mulVec v) h‖ ^ 2 = ∑ h, ‖v h‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  have h1 : ∀ z, ((∑ h, ‖((K z).mulVec v) h‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ (K z).mulVec v := by
    intro z
    rw [normsq_dot, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hh, hi,
      ← Matrix.dotProduct_mulVec]
  simp only [h1]
  rw [← dotProduct_sum, ← Matrix.sum_mulVec, hs, Matrix.one_mulVec, normsq_dot]

theorem nsq_proj_sum (K : ι → Matrix H H ℂ) (hh : ∀ z, (K z).conjTranspose = K z)
    (hi : ∀ z, K z * K z = K z) (hs : ∑ z, K z = 1) (Φ : Fn n H) :
    ∑ z, nsq (pw (K z) Φ) = nsq Φ := by
  simp only [nsq_pt]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun fb _ => proj_sum_normsq K hh hi hs (Φ fb)

theorem nsq_proj_le (K : ι → Matrix H H ℂ) (hh : ∀ z, (K z).conjTranspose = K z)
    (hi : ∀ z, K z * K z = K z) (hs : ∑ z, K z = 1) (Φ : Fn n H) (z : ι) :
    nsq (pw (K z) Φ) ≤ nsq Φ := by
  rw [← nsq_proj_sum K hh hi hs Φ]
  exact Finset.single_le_sum (f := fun z => nsq (pw (K z) Φ)) (fun z _ => nsq_nonneg _)
    (Finset.mem_univ z)

end PP
end H314

noncomputable section

open H314 in
theorem H314_score26 {n q : ℕ} {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
    (B : NormalForm n q (Qubits n × Bool) W E) :
    B.score = ∑ z, avgF (fun fb => (2 : ℝ) ^ n * idealDist fb z * ‖B.branch (valueOracle fb) z‖ ^ 2) ∧
    B.score = ∑ z, nsq (bOp z (B.branchFn z) + bOpAdj z (B.branchFn z)) := by
  have h1 : B.score = ∑ z, avgF (fun fb => (2 : ℝ) ^ n * idealDist fb z * ‖B.branch (valueOracle fb) z‖ ^ 2) := by
    unfold NormalForm.score avgF
    rw [← Finset.mul_sum, Finset.sum_comm]
  refine ⟨h1, ?_⟩
  rw [h1]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [nsq_pt]
  unfold avgF
  congr 1
  refine Finset.sum_congr rfl fun fb _ => ?_
  have hb : ∑ h, ‖B.branchFn z fb h‖ ^ 2 = ‖B.branch (valueOracle fb) z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun h _ => ?_
    congr 2
    unfold NormalForm.branchFn NormalForm.finalFn NormalForm.stateFn NormalForm.stateVec
      NormalForm.branch pw act
    simp only [Matrix.mulVec_mulVec]
    rw [show Matrix.kronecker (B.proj z * B.V (valueOracle fb) (Fin.last q)) (1 : Matrix E E ℂ) =
      Matrix.kronecker (B.proj z) (1 : Matrix E E ℂ) *
        Matrix.kronecker (B.V (valueOracle fb) (Fin.last q)) (1 : Matrix E E ℂ) from by
      have := Matrix.mul_kronecker_mul (B.proj z) (B.V (valueOracle fb) (Fin.last q))
        (1 : Matrix E E ℂ) (1 : Matrix E E ℂ)
      rw [one_mul] at this
      exact this]
  beta_reduce
  rw [← hb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [bsum_pt, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  congr 1
  rw [mul_pow, pow_two (sN n), sN_sq]
  unfold idealDist
  have : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  field_simp


namespace H314
variable {n : ℕ}

section FF
variable {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]

def Kz {q : ℕ} (B : NormalForm n q (Qubits n × Bool) W E) (z : Qubits n) :
    Matrix (HH n W E) (HH n W E) ℂ := Matrix.kronecker (B.proj z) (1 : Matrix E E ℂ)

theorem Kz_herm {q : ℕ} (B : NormalForm n q (Qubits n × Bool) W E) (z : Qubits n) :
    (Kz B z).conjTranspose = Kz B z := by
  unfold Kz
  have := Matrix.conjTranspose_kronecker (B.proj z) (1 : Matrix E E ℂ)
  rw [Matrix.conjTranspose_one, (B.proj_herm z).eq] at this
  exact this

theorem Kz_idem {q : ℕ} (B : NormalForm n q (Qubits n × Bool) W E) (z : Qubits n) :
    Kz B z * Kz B z = Kz B z := by
  unfold Kz
  have := Matrix.mul_kronecker_mul (B.proj z) (B.proj z) (1 : Matrix E E ℂ) (1 : Matrix E E ℂ)
  rw [one_mul, B.proj_idem z] at this
  exact this.symm

theorem Kz_sum {q : ℕ} (B : NormalForm n q (Qubits n × Bool) W E) : ∑ z, Kz B z = 1 := by
  ext ⟨a, e⟩ ⟨a', e'⟩
  have h := congrFun (congrFun B.proj_sum a) a'
  rw [Matrix.sum_apply] at h
  rw [Matrix.sum_apply]
  simp only [Kz, Matrix.kronecker, Matrix.kroneckerMap_apply]
  rw [← Finset.sum_mul, h]
  by_cases he : e = e' <;> by_cases ha : a = a' <;> simp [Matrix.one_apply, he, ha]

theorem score_bound {q : ℕ} (B : NormalForm n q (Qubits n × Bool) W E) :
    B.score ≤ 3 - 2 / (2 : ℝ) ^ n + 2 * lam B.finalFn
        + 2 * (1 - 1 / (2 : ℝ) ^ n) * lam B.finalFn ^ 2
        - 2 * (1 - 1 / (2 : ℝ) ^ n) *
          ∑ z, nsq (bOpAdj z (bOp z (B.branchFn z)) - B.branchFn z) := by
  have hN : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hN' : 0 ≤ 1 - 1 / (2 : ℝ) ^ n := by
    rw [sub_nonneg, div_le_one (by positivity)]; exact hN
  have hbr : ∀ z, B.branchFn z = pw (Kz B z) B.finalFn := fun z => rfl
  have hper : ∀ z, nsq (bOp z (B.branchFn z) + bOpAdj z (B.branchFn z)) ≤
      2 * (1 - 1 / (2 : ℝ) ^ n) * (nsq (B.branchFn z) + nsq (bOp z (bOp z (B.branchFn z)))
        - nsq (bOpAdj z (bOp z (B.branchFn z)) - B.branchFn z)) + nsq (B.branchFn z)
        + 2 * R (B.branchFn z) (bOp z (bOp z (B.branchFn z))) := by
    intro z
    have := perz z (B.branchFn z)
    simp only [B_apply, B'_apply] at this
    exact this
  have S1 : ∑ z, nsq (B.branchFn z) = 1 := by
    simp only [hbr]
    rw [nsq_proj_sum (Kz B) (Kz_herm B) (Kz_idem B) (Kz_sum B)]
    exact nsq_state B (Fin.last q)
  have hlam : lam B.finalFn ^ 2 = ∑ z, nsq (bOp z (bOp z B.finalFn)) := by
    unfold lam
    rw [Real.sq_sqrt (Finset.sum_nonneg fun z _ => nsq_nonneg _)]
  have S2 : ∑ z, nsq (bOp z (bOp z (B.branchFn z))) ≤ lam B.finalFn ^ 2 := by
    rw [hlam]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [hbr, bb_pw]
    exact nsq_proj_le (Kz B) (Kz_herm B) (Kz_idem B) (Kz_sum B) _ z
  have S4 : ∑ z, R (B.branchFn z) (bOp z (bOp z (B.branchFn z))) ≤ lam B.finalFn :=
    cs_sum (fun z => B.branchFn z) (fun z => bOp z (bOp z (B.branchFn z))) (lam B.finalFn)
      (Real.sqrt_nonneg _) S1 S2
  rw [(H314_score26 B).2]
  have hsum := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hper z
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  rw [S1] at hsum
  have h2 := mul_le_mul_of_nonneg_left S2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hN')
  have e2 : 2 / (2 : ℝ) ^ n = 2 * (1 / (2 : ℝ) ^ n) := by ring
  rw [e2]
  generalize 1 / (2 : ℝ) ^ n = c at *
  nlinarith [hsum, h2, S4]

end FF
end H314

open H314 in
theorem solution {n q : ℕ} {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
    (B : NormalForm n q (Qubits n × Bool) W E) :
    B.score ≤ 3 - 2 / (2 : ℝ) ^ n + 2 * lam B.finalFn
        + 2 * (1 - 1 / (2 : ℝ) ^ n) * lam B.finalFn ^ 2
        - 2 * (1 - 1 / (2 : ℝ) ^ n) *
          ∑ z, nsq (bOpAdj z (bOp z (B.branchFn z)) - B.branchFn z) :=
  score_bound B
