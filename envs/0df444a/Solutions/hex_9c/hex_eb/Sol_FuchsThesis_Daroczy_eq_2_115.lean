-- Prove2me | solution 1 for FuchsThesis.Daroczy.eq_2_115
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:24:56.189122+00:00
-- url     : https://prove2.me/submissions/72e64676-2eda-480b-9b9f-aca9fc48e0b8

import Definitions.hex_3e.hex_9e.Def_FuchsThesis_Daroczy_IsDist
import Definitions.hex_55.hex_ed.Def_FuchsThesis_Daroczy_IsSymmetric
import Definitions.hex_ae.hex_b7.Def_FuchsThesis_Daroczy_SatisfiesRecursion
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
namespace WCD
open FuchsThesis.Daroczy

variable {α : ℝ} {H : (n : ℕ) → (Fin n → ℝ) → ℝ}

noncomputable def h (H : (n : ℕ) → (Fin n → ℝ) → ℝ) (p : ℝ) : ℝ := H 2 ![p, 1 - p]

theorem two (a b : ℝ) (hab : a + b = 1) : H 2 ![a, b] = h H a := by
  have : b = 1 - a := by linarith
  rw [this]; rfl

theorem isd2 (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsDist ![p, 1-p] := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · exact h0
    · exact sub_nonneg.2 h1
  · rw [Fin.sum_univ_two]; show p + (1-p) = 1; ring

theorem h_symm (hs : IsSymmetric H) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : h H (1-p) = h H p := by
  have e : ![p, 1-p] ∘ (Equiv.swap (0:Fin 2) 1) = ![1-p, 1-(1-p)] := by
    funext i
    fin_cases i
    · rfl
    · show p = 1 - (1-p); ring
  unfold h
  rw [← e]
  exact hs 2 _ _ (isd2 p h0 h1)

theorem H1_zero (hr : SatisfiesRecursion α H) : H 1 ![1] = 0 := by
  have d : IsDist ![(0:ℝ), 1] := by
    refine ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]⟩
  have r := hr 0 ![0, 1] d (by norm_num)
  have c : (Fin.cons (![(0:ℝ), 1] 0 + ![(0:ℝ), 1] 1) (fun i : Fin 0 => ![(0:ℝ), 1] i.succ.succ) : Fin 1 → ℝ) = ![1] := by
    funext i
    have : i = 0 := Fin.fin_one_eq_zero i
    subst this
    show (0:ℝ) + 1 = 1
    ring
  rw [c] at r
  have e : H 2 ![![(0:ℝ), 1] 0 / (![(0:ℝ), 1] 0 + ![(0:ℝ), 1] 1), ![(0:ℝ), 1] 1 / (![(0:ℝ), 1] 0 + ![(0:ℝ), 1] 1)] = H 2 ![0, 1] := by
    congr 1
    funext i
    fin_cases i <;> simp
  rw [e] at r
  have s : ![(0:ℝ), 1] 0 + ![(0:ℝ), 1] 1 = 1 := by simp
  rw [s, Real.one_rpow, one_mul] at r
  linarith

/-- Group the first two of three or four entries. -/
theorem group (hr : SatisfiesRecursion α H) (m : ℕ) (a b : ℝ) (t : Fin m → ℝ) (hd : IsDist (Fin.cons a (Fin.cons b t) : Fin (m+2) → ℝ)) (hab : 0 < a + b) :
    H (m+2) (Fin.cons a (Fin.cons b t)) = H (m+1) (Fin.cons (a+b) t) + (a+b)^α * H 2 ![a/(a+b), b/(a+b)] := by
  have r := hr m (Fin.cons a (Fin.cons b t)) hd (by simpa using hab)
  simpa using r

theorem h_one (hs : IsSymmetric H) (hr : SatisfiesRecursion α H) (a0 : 0 < α) : h H 1 = 0 := by
  have d1 : IsDist (Fin.cons (1/2:ℝ) (Fin.cons (1/2) ![0]) : Fin 3 → ℝ) := by
    refine ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
  have d2 : IsDist (Fin.cons (1/2:ℝ) (Fin.cons 0 ![1/2]) : Fin 3 → ℝ) := by
    refine ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
  have g1 := group hr 1 (1/2) (1/2) ![0] d1 (by norm_num)
  have g2 := group hr 1 (1/2) 0 ![1/2] d2 (by norm_num)
  have eq : H 3 (Fin.cons (1/2:ℝ) (Fin.cons 0 ![1/2])) = H 3 (Fin.cons (1/2:ℝ) (Fin.cons (1/2) ![0])) := by
    have e : (Fin.cons (1/2:ℝ) (Fin.cons (1/2) ![0]) : Fin 3 → ℝ) ∘ (Equiv.swap (1:Fin 3) 2) = Fin.cons (1/2:ℝ) (Fin.cons 0 ![1/2]) := by
      funext i; fin_cases i <;> rfl
    rw [← e]
    exact hs 3 _ _ d1
  rw [g1, g2] at eq
  have a1 : H (1+1) (Fin.cons (1/2+0:ℝ) ![1/2]) = h H (1/2) := by
    have : (Fin.cons (1/2+0:ℝ) ![1/2] : Fin 2 → ℝ) = ![1/2, 1/2] := by
      funext i; fin_cases i
      · show (1/2:ℝ) + 0 = 1/2; ring
      · rfl
    rw [this]; exact two _ _ (by norm_num)
  have a2 : H (1+1) (Fin.cons (1/2+1/2:ℝ) ![0]) = h H 1 := by
    have : (Fin.cons (1/2+1/2:ℝ) ![0] : Fin 2 → ℝ) = ![1, 0] := by
      funext i; fin_cases i
      · show (1/2:ℝ) + 1/2 = 1; ring
      · rfl
    rw [this]; exact two _ _ (by norm_num)
  have b1 : H 2 ![(1/2:ℝ)/(1/2+0), 0/(1/2+0)] = h H 1 := by
    have : ![(1/2:ℝ)/(1/2+0), 0/(1/2+0)] = ![1, 0] := by
      funext i; fin_cases i <;> norm_num
    rw [this]; exact two _ _ (by norm_num)
  have b2 : H 2 ![(1/2:ℝ)/(1/2+1/2), (1/2)/(1/2+1/2)] = h H (1/2) := by
    have : ![(1/2:ℝ)/(1/2+1/2), (1/2)/(1/2+1/2)] = ![1/2, 1/2] := by
      funext i; fin_cases i <;> norm_num
    rw [this]; exact two _ _ (by norm_num)
  rw [a1, a2, b1, b2] at eq
  have c1 : ((1/2:ℝ)+1/2)^α = 1 := by rw [show (1/2:ℝ)+1/2 = 1 by ring, Real.one_rpow]
  have c2 : ((1/2:ℝ)+0) = 1/2 := by ring
  rw [c1, c2, one_mul] at eq
  have lt : (1/2:ℝ)^α < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) a0
  have : ((1/2:ℝ)^α - 1) * h H 1 = 0 := by linarith
  rcases mul_eq_zero.1 this with c | c
  · linarith
  · exact c

theorem h_zero (hs : IsSymmetric H) (hr : SatisfiesRecursion α H) (a0 : 0 < α) : h H 0 = 0 := by
  have := h_symm hs 1 zero_le_one le_rfl
  rw [sub_self] at this
  rw [this]; exact h_one hs hr a0

/-- The four-point product distribution grouped by the first factor. -/
theorem four (hs : IsSymmetric H) (hr : SatisfiesRecursion α H) (p q : ℝ) (p0 : 0 < p) (p1 : p < 1) (q0 : 0 ≤ q) (q1 : q ≤ 1) :
    H 4 (Fin.cons (p*q) (Fin.cons (p*(1-q)) ![(1-p)*q, (1-p)*(1-q)])) = h H p + (p^α + (1-p)^α) * h H q := by
  have q1' : 0 ≤ 1 - q := by linarith
  have p1' : 0 < 1 - p := by linarith
  have d : IsDist (Fin.cons (p*q) (Fin.cons (p*(1-q)) ![(1-p)*q, (1-p)*(1-q)]) : Fin 4 → ℝ) := by
    constructor
    · intro i
      fin_cases i
      · exact mul_nonneg p0.le q0
      · exact mul_nonneg p0.le q1'
      · exact mul_nonneg p1'.le q0
      · exact mul_nonneg p1'.le q1'
    · simp [Fin.sum_univ_four]; ring
  have s1 : p*q + p*(1-q) = p := by ring
  have s2 : (1-p)*q + (1-p)*(1-q) = 1-p := by ring
  have g := group hr 2 (p*q) (p*(1-q)) ![(1-p)*q, (1-p)*(1-q)] d (by rw [s1]; exact p0)
  have f1 : H 2 ![p*q/(p*q + p*(1-q)), p*(1-q)/(p*q + p*(1-q))] = h H q := by
    rw [s1, mul_div_cancel_left₀ _ p0.ne', mul_div_cancel_left₀ _ p0.ne']; exact two _ _ (by ring)
  rw [f1] at g
  rw [g, s1]
  have d3 : IsDist (Fin.cons ((1-p)*q) (Fin.cons ((1-p)*(1-q)) ![p]) : Fin 3 → ℝ) := by
    constructor
    · intro i
      fin_cases i
      · exact mul_nonneg p1'.le q0
      · exact mul_nonneg p1'.le q1'
      · exact p0.le
    · simp [Fin.sum_univ_three]; ring
  have rot : H (2+1) (Fin.cons p ![(1-p)*q, (1-p)*(1-q)]) = H 3 (Fin.cons ((1-p)*q) (Fin.cons ((1-p)*(1-q)) ![p])) := by
    have e : (Fin.cons ((1-p)*q) (Fin.cons ((1-p)*(1-q)) ![p]) : Fin 3 → ℝ) ∘ (finRotate 3).symm = Fin.cons p ![(1-p)*q, (1-p)*(1-q)] := by
      funext i; fin_cases i <;> rfl
    rw [← e]
    exact hs 3 _ _ d3
  have g3 := group hr 1 ((1-p)*q) ((1-p)*(1-q)) ![p] d3 (by rw [s2]; exact p1')
  have f2 : H 2 ![(1-p)*q/((1-p)*q + (1-p)*(1-q)), (1-p)*(1-q)/((1-p)*q + (1-p)*(1-q))] = h H q := by
    rw [s2, mul_div_cancel_left₀ _ p1'.ne', mul_div_cancel_left₀ _ p1'.ne']; exact two _ _ (by ring)
  have f3 : H (1+1) (Fin.cons ((1-p)*q + (1-p)*(1-q)) ![p]) = h H p := by
    have : (Fin.cons ((1-p)*q + (1-p)*(1-q)) ![p] : Fin 2 → ℝ) = ![1-p, p] := by
      funext i; fin_cases i
      · exact s2
      · rfl
    rw [this]
    refine (two _ _ (by ring)).trans ?_
    exact h_symm hs p p0.le p1.le
  rw [f2, f3, s2] at g3
  rw [rot, g3]; ring

theorem e122 (hs : IsSymmetric H) (hr : SatisfiesRecursion α H) (a0 : 0 < α) (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    h H p + (p^α + (1-p)^α) * h H q = h H q + (q^α + (1-q)^α) * h H p := by
  have z0 := h_zero hs hr a0
  have z1 := h_one hs hr a0
  have edge : ∀ x y : ℝ, (x = 0 ∨ x = 1) → h H x + (x^α + (1-x)^α) * h H y = h H y + (y^α + (1-y)^α) * h H x := by
    intro x y hx
    rcases hx with c | c <;> subst c <;> simp [z0, z1, Real.zero_rpow a0.ne']
  rcases hp0.eq_or_lt with c | pp
  · exact edge p q (Or.inl c.symm)
  rcases hp1.eq_or_lt with c | pp1
  · exact edge p q (Or.inr c)
  rcases hq0.eq_or_lt with c | qq
  · exact (edge q p (Or.inl c.symm)).symm
  rcases hq1.eq_or_lt with c | qq1
  · exact (edge q p (Or.inr c)).symm
  rw [← four hs hr p q pp pp1 hq0 hq1, ← four hs hr q p qq qq1 hp0 hp1]
  have d : IsDist (Fin.cons (p*q) (Fin.cons (p*(1-q)) ![(1-p)*q, (1-p)*(1-q)]) : Fin 4 → ℝ) := by
    constructor
    · intro i
      have a : 0 ≤ 1 - p := by linarith
      have b : 0 ≤ 1 - q := by linarith
      fin_cases i
      · exact mul_nonneg hp0 hq0
      · exact mul_nonneg hp0 b
      · exact mul_nonneg a hq0
      · exact mul_nonneg a b
    · simp [Fin.sum_univ_four]; ring
  have e : (Fin.cons (p*q) (Fin.cons (p*(1-q)) ![(1-p)*q, (1-p)*(1-q)]) : Fin 4 → ℝ) ∘ (Equiv.swap (1:Fin 4) 2)
      = Fin.cons (q*p) (Fin.cons (q*(1-p)) ![(1-q)*p, (1-q)*(1-p)]) := by
    funext i
    fin_cases i
    · show p*q = q*p; ring
    · show (1-p)*q = q*(1-p); ring
    · show p*(1-q) = (1-q)*p; ring
    · show (1-p)*(1-q) = (1-q)*(1-p); ring
  rw [← e]
  exact (hs 4 _ _ d).symm

noncomputable def K (α : ℝ) (H : (n : ℕ) → (Fin n → ℝ) → ℝ) : ℝ := H 2 ![1/2, 1 - 1/2] * ((2:ℝ)^(1-α) - 1)⁻¹

theorem e124 (hs : IsSymmetric H) (hr : SatisfiesRecursion α H) (a0 : 0 < α) (a1 : α ≠ 1) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    h H p = K α H * (p^α + (1-p)^α - 1) := by
  have e := e122 hs hr a0 p (1/2) hp0 hp1 (by norm_num) (by norm_num)
  have two : (1/2:ℝ)^α + (1 - 1/2)^α = (2:ℝ)^(1-α) := by
    rw [show (1:ℝ) - 1/2 = 1/2 by ring, Real.rpow_sub two_pos, Real.rpow_one, one_div, Real.inv_rpow two_pos.le]
    ring
  rw [two] at e
  have ne : (2:ℝ)^(1-α) - 1 ≠ 0 := by
    intro c
    have : (2:ℝ)^(1-α) = (2:ℝ)^(0:ℝ) := by rw [Real.rpow_zero]; linarith
    have := (Real.rpow_right_inj two_pos (by norm_num)).1 this
    exact a1 (by linarith)
  have k : K α H * ((2:ℝ)^(1-α) - 1) = h H (1/2) := by
    unfold K h
    rw [inv_mul_cancel_right₀ ne]
  refine mul_right_cancel₀ ne ?_
  rw [mul_right_comm, k]
  linarith

theorem e130 (hs : IsSymmetric H) (hr : SatisfiesRecursion α H) (a0 : 0 < α) (a1 : α ≠ 1) :
    ∀ (n : ℕ) (p : Fin n → ℝ), IsDist p → H n p = K α H * (∑ i, p i ^ α - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp
    match n, p, hp with
    | 0, p, hp =>
      have := hp.2
      simp at this
    | 1, p, hp =>
      have e : p = ![1] := by
        funext i
        have : i = 0 := Fin.fin_one_eq_zero i
        subst this
        have := hp.2
        simpa using this
      rw [e, H1_zero hr]
      simp
    | 2, p, hp =>
      have s := hp.2
      rw [Fin.sum_univ_two] at s
      have e : p = ![p 0, 1 - p 0] := by
        funext i; fin_cases i
        · rfl
        · show p 1 = 1 - p 0; linarith
      have le : p 0 ≤ 1 := by have := hp.1 1; linarith
      have v := e124 hs hr a0 a1 (p 0) (hp.1 0) le
      have l : H 2 p = h H (p 0) := by
        unfold h; rw [← e]
      rw [l, v, Fin.sum_univ_two, show p 1 = 1 - p 0 by linarith]
    | m+3, p, hp =>
      -- bring a positive entry to the front
      have pos : ∃ i, 0 < p i := by
        by_contra c
        push Not at c
        have : ∑ i, p i ≤ 0 := Finset.sum_nonpos (fun i _ => c i)
        rw [hp.2] at this; linarith
      obtain ⟨i0, hi0⟩ := pos
      set σ : Equiv.Perm (Fin (m+3)) := Equiv.swap 0 i0 with hσ
      set q : Fin (m+3) → ℝ := p ∘ σ with hq
      have qd : IsDist q := ⟨fun i => hp.1 _, by rw [← hp.2]; exact Equiv.sum_comp σ p⟩
      have q0 : 0 < q 0 := by
        show 0 < p (σ 0)
        rw [hσ, Equiv.swap_apply_left]; exact hi0
      have Hq : H (m+3) p = H (m+3) q := (hs _ σ p hp).symm
      have Sq : ∑ i, p i ^ α = ∑ i, q i ^ α := (Equiv.sum_comp σ (fun i => p i ^ α)).symm
      rw [Hq, Sq]
      have s01 : 0 < q 0 + q 1 := by have := qd.1 1; linarith
      have r := hr (m+1) q qd s01
      set s := q 0 + q 1 with hsd
      set rest : Fin (m+1) → ℝ := fun i => q i.succ.succ with hrest
      have sum3 : ∑ i, q i = s + ∑ i, rest i := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]; rfl
      have sum3a : ∑ i, q i ^ α = q 0 ^ α + q 1 ^ α + ∑ i, rest i ^ α := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]; rfl
      have cd : IsDist (Fin.cons s rest : Fin (m+2) → ℝ) := by
        constructor
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp only [Fin.cons_zero]; exact s01.le
          · simp only [Fin.cons_succ]; exact qd.1 _
        · rw [Fin.sum_cons, ← sum3, qd.2]
      have a := ih (m+2) (by omega) _ cd
      have s1 : q 0 / s ≤ 1 := by
        rw [div_le_one s01]; have := qd.1 1; linarith
      have two' : H 2 ![q 0 / s, q 1 / s] = h H (q 0 / s) := by
        refine two _ _ ?_
        rw [← add_div, ← hsd, div_self s01.ne']
      have v := e124 hs hr a0 a1 (q 0 / s) (div_nonneg (qd.1 0) s01.le) s1
      have comp : 1 - q 0 / s = q 1 / s := by
        rw [eq_div_iff s01.ne', sub_mul, one_mul, div_mul_cancel₀ _ s01.ne', hsd]; ring
      rw [comp, Real.div_rpow (qd.1 0) s01.le, Real.div_rpow (qd.1 1) s01.le] at v
      have sa : s ^ α ≠ 0 := (Real.rpow_pos_of_pos s01 _).ne'
      rw [r, a, two', v, Fin.sum_univ_succ, sum3a]
      simp only [Fin.cons_zero, Fin.cons_succ]
      field_simp
      ring

end WCD
end

namespace FuchsThesis.Daroczy

/-- Fuchs, *Distinguishability and Accessible Information in Quantum Theory*,
arXiv:quant-ph/9601020v1, eq. (2.115), p.32 (PDF p.41), in the proof of Theorem 2.7: for a
symmetric `H_α` satisfying (2.111), with `s_i = p₁ + ⋯ + p_i` and `f(x) = H_α(x, 1 − x)`
(2.114),
`H_α(p₁, …, pₙ) = ∑_{i=2}^{n} s_i^α f(p_i / s_i)` for every `(p₁, …, pₙ) ∈ Γₙ`.

**Formalization Note.** Indices are 0-based: the source's `i = 2, …, n` is `i : Fin n` with
`1 ≤ i`, and `s_i` is `∑_{j ≤ i} p j`. A term with `s_i = 0` (all of `p₁, …, p_i` zero) is
undefined in the source; in Lean it is `0 ^ α * f(0 / 0) = 0` since `α > 0`, whatever `f(0)` is.
`α > 0, α ≠ 1` is the standing assumption of §2.4.1 ("an arbitrary positive parameter α ≠ 1"). -/
theorem _root_.solution (α : ℝ) (hα : 0 < α) (hα1 : α ≠ 1) (H : (n : ℕ) → (Fin n → ℝ) → ℝ)
    (hsym : IsSymmetric H) (hrec : SatisfiesRecursion α H)
    (n : ℕ) (p : Fin n → ℝ) (hp : IsDist p) :
    H n p = ∑ i ∈ Finset.univ.filter (fun i : Fin n => 1 ≤ (i : ℕ)),
      (∑ j ∈ Finset.Iic i, p j) ^ α *
        H 2 ![p i / ∑ j ∈ Finset.Iic i, p j, 1 - p i / ∑ j ∈ Finset.Iic i, p j]  := by
  classical
  have v := WCD.e130 hsym hrec hα hα1 n p hp
  set K := WCD.K α H with hK
  have term : ∀ i : Fin n, (∑ j ∈ Finset.Iic i, p j) ^ α * H 2 ![p i / ∑ j ∈ Finset.Iic i, p j, 1 - p i / ∑ j ∈ Finset.Iic i, p j]
      = K * (p i ^ α + (∑ j ∈ Finset.Iio i, p j) ^ α - (∑ j ∈ Finset.Iic i, p j) ^ α) := by
    intro i
    set S := ∑ j ∈ Finset.Iic i, p j with hS
    set T := ∑ j ∈ Finset.Iio i, p j with hT
    have ST : S = p i + T := by
      rw [hS, hT, ← Finset.Iio_insert, Finset.sum_insert (by simp)]
    have T0 : 0 ≤ T := Finset.sum_nonneg (fun j _ => hp.1 j)
    have S0 : 0 ≤ S := by rw [ST]; exact add_nonneg (hp.1 i) T0
    rcases S0.eq_or_lt with c | c
    · have a : p i = 0 := by have := hp.1 i; linarith
      have b : T = 0 := by have := hp.1 i; linarith
      rw [← c, a, b, Real.zero_rpow hα.ne', zero_mul, add_zero, sub_zero, mul_zero]
    have le : p i / S ≤ 1 := by rw [div_le_one c]; linarith
    have e := WCD.e124 hsym hrec hα hα1 (p i / S) (div_nonneg (hp.1 i) c.le) le
    unfold WCD.h at e
    have comp : 1 - p i / S = T / S := by
      rw [eq_div_iff c.ne', sub_mul, one_mul, div_mul_cancel₀ _ c.ne', ST]; ring
    rw [e, comp, Real.div_rpow (hp.1 i) c.le, Real.div_rpow T0 c.le, ← hK]
    have sa : S ^ α ≠ 0 := (Real.rpow_pos_of_pos c _).ne'
    field_simp
  rw [Finset.sum_congr rfl (fun i _ => term i), v, ← Finset.mul_sum]
  congr 1
  -- telescoping over the indices
  have all : ∑ i ∈ Finset.univ.filter (fun i : Fin n => 1 ≤ (i : ℕ)), (p i ^ α + (∑ j ∈ Finset.Iio i, p j) ^ α - (∑ j ∈ Finset.Iic i, p j) ^ α)
      = ∑ i : Fin n, (p i ^ α + (∑ j ∈ Finset.Iio i, p j) ^ α - (∑ j ∈ Finset.Iic i, p j) ^ α) := by
    refine Finset.sum_filter_of_ne (fun i _ ne => ?_)
    by_contra c
    apply ne
    have i0 : (i:ℕ) = 0 := by omega
    have a : Finset.Iio i = ∅ := by
      ext j; simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false, Fin.lt_def]; omega
    have b : Finset.Iic i = {i} := by
      ext j; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
    rw [a, b, Finset.sum_empty, Finset.sum_singleton, Real.zero_rpow hα.ne', add_zero, sub_self]
  rw [all]
  -- partial sums as a function of a natural number
  set g : ℕ → ℝ := fun k => (∑ j ∈ Finset.univ.filter (fun j : Fin n => (j:ℕ) < k), p j) ^ α with hg
  have gi : ∀ i : Fin n, (∑ j ∈ Finset.Iio i, p j) ^ α = g i := by
    intro i
    have : Finset.Iio i = Finset.univ.filter (fun j : Fin n => (j:ℕ) < (i:ℕ)) := by
      ext j; rw [Finset.mem_Iio, Finset.mem_filter]; exact (and_iff_right (Finset.mem_univ j)).symm
    rw [this]
  have gs : ∀ i : Fin n, (∑ j ∈ Finset.Iic i, p j) ^ α = g (i+1) := by
    intro i
    have : Finset.Iic i = Finset.univ.filter (fun j : Fin n => (j:ℕ) < (i:ℕ)+1) := by
      ext j; rw [Finset.mem_Iic, Finset.mem_filter, and_iff_right (Finset.mem_univ j), Nat.lt_succ_iff]; rfl
    rw [this]
  have tele : ∑ i : Fin n, (g i - g (i+1)) = g 0 - g n := by
    rw [Fin.sum_univ_eq_sum_range (fun k => g k - g (k+1))]
    exact Finset.sum_range_sub' g n
  have g0 : g 0 = 0 := by
    simp only [hg, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, Real.zero_rpow hα.ne']
  have gn : g n = 1 := by
    have : Finset.univ.filter (fun j : Fin n => (j:ℕ) < n) = Finset.univ := by
      exact Finset.filter_true_of_mem (fun j _ => j.2)
    simp only [hg, this, hp.2, Real.one_rpow]
  have : ∀ i : Fin n, p i ^ α + (∑ j ∈ Finset.Iio i, p j) ^ α - (∑ j ∈ Finset.Iic i, p j) ^ α = p i ^ α + (g i - g (i+1)) := by
    intro i; rw [gi, gs]; ring
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, tele, g0, gn]
  ring


end FuchsThesis.Daroczy

