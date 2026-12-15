-- Prove2me | solution 1 for TightQLB.eq_26
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:42:32.032646+00:00
-- url     : https://prove2.me/submissions/02972c37-4bca-4a8c-925c-f5f552c08978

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

open H314 in
theorem solution {n q : ℕ} {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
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
