-- Prove2me | solution 1 for ReversiblePinsDegreeOneCriterion
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-19T00:31:01.142738+00:00
-- url     : https://prove2.me/submissions/15f5d51b-4599-4491-84f6-b75157f98e3b

import Definitions.hex_ce.hex_ae.Def_ReversiblePinsDegreeOneIff
import Mathlib.Tactic.Ring

noncomputable section
namespace ReversiblePins
open MvPolynomial

variable {V : Type}

private theorem two_eq_zero : (2 : Poly V) = 0 := by
  calc
    (2 : Poly V) = C (2 : K) :=
      (MvPolynomial.C_eq_coe_nat (σ := V) (R := K) 2).symm
    _ = C 0 := congrArg C (show (2 : K) = 0 by decide)
    _ = 0 := by simp

theorem reversible_edge_identity (u v : V) :
    implication u v + implication v u = (X u : Poly V) + X v := by
  simp only [implication]
  ring_nf
  simp [two_eq_zero]

theorem opposite_pins_identity (u : V) :
    positivePin u + negativePin u = (1 : Poly V) := by
  simp only [positivePin, negativePin]
  ring_nf
  simp [two_eq_zero]

theorem self_loop_identity (u : V) :
    implication u u = booleanSlot u := by
  simp only [implication, booleanSlot]
  ring

theorem one_way_cross_term (u v : V) :
    implication u v = X u + X u * X v := by
  simp only [implication]
  ring
/-- The polynomial represented by a choice of directed-edge source coefficients. -/
def edgeCombination [Fintype V] (E : Finset (V × V))
    (ce : V × V → K) : Poly V :=
  ∑ e ∈ E, C (ce e) * implication e.1 e.2

private theorem reversible_step_representation [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) {u v : V} (h : ReversibleStep E u v) :
    ∃ ce : V × V → K, edgeCombination E ce = (X u : Poly V) + X v := by
  classical
  by_cases huv : u = v
  · subst v
    refine ⟨fun _ => 0, ?_⟩
    simp [edgeCombination]
    ring_nf
    simp [two_eq_zero]
  · let ce : V × V → K := fun e =>
      if e = (u, v) then 1 else if e = (v, u) then 1 else 0
    refine ⟨ce, ?_⟩
    have hp : (u, v) ∈ E := h.1
    have hq : (v, u) ∈ E := h.2
    have hne : (u, v) ≠ (v, u) := by
      intro he
      exact huv (Prod.mk.inj he).1
    have hs :
        (∑ e ∈ E, C (ce e) * implication e.1 e.2) =
          C (ce (u, v)) * implication u v +
            C (ce (v, u)) * implication v u := by
      apply Finset.sum_eq_add (u, v) (v, u) hne
      · intro e he hneab
        rcases hneab with ⟨h1, h2⟩
        simp [ce, h1, h2]
      · intro hnot
        exact (hnot hp).elim
      · intro hnot
        exact (hnot hq).elim
    change (∑ e ∈ E, C (ce e) * implication e.1 e.2) = _
    rw [hs]
    simp [ce, reversible_edge_identity]

private theorem reversible_connected_representation [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) {u v : V} (h : ReversibleConnected E u v) :
    ∃ ce : V × V → K, edgeCombination E ce = (X u : Poly V) + X v := by
  induction h with
  | rel _ _ hstep =>
      exact reversible_step_representation E hstep
  | refl x =>
      refine ⟨fun _ => 0, ?_⟩
      simp [edgeCombination]
      ring_nf
      simp [two_eq_zero]
  | symm _ _ _ ih =>
      rcases ih with ⟨ce, hce⟩
      refine ⟨ce, ?_⟩
      rw [hce]
      rw [add_comm]
  | trans x y z _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨ce1, hce1⟩
      rcases ih₂ with ⟨ce2, hce2⟩
      refine ⟨fun e => ce1 e + ce2 e, ?_⟩
      calc
        edgeCombination E (fun e => ce1 e + ce2 e) =
            edgeCombination E ce1 + edgeCombination E ce2 := by
          simp [edgeCombination, map_add, add_mul, Finset.sum_add_distrib]
        _ = (X x : Poly V) + X z := by
          rw [hce1, hce2]
          ring_nf
          simp [two_eq_zero]

theorem pins_connected_certificate [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (Pos Neg : Finset V)
    (h : OppositePinsReversiblyConnected E Pos Neg) :
    DegreeOneIPS E Pos Neg := by
  rcases h with ⟨p, hp, n, hn, hconn⟩
  obtain ⟨ce, hce⟩ := reversible_connected_representation E hconn
  refine ⟨ce, (fun u => if p = u then 1 else 0),
    (fun u => if n = u then 1 else 0), (fun _ => 0), ?_⟩
  change edgeCombination E ce +
      (∑ u ∈ Pos, C (if p = u then 1 else 0) * positivePin u) +
      (∑ u ∈ Neg, C (if n = u then 1 else 0) * negativePin u) +
      (∑ u ∈ (Finset.univ : Finset V), C 0 * booleanSlot u) = 1
  have hpos :
      (∑ u ∈ Pos, C (if p = u then 1 else 0) * positivePin u) =
        positivePin p := by
    simp [Finset.sum_ite_eq, hp]
  have hneg :
      (∑ u ∈ Neg, C (if n = u then 1 else 0) * negativePin u) =
        negativePin n := by
    simp [Finset.sum_ite_eq, hn]
  rw [hpos, hneg]
  simp only [Finset.sum_const_zero, MvPolynomial.C_0, zero_mul, add_zero]
  rw [hce]
  simp [positivePin, negativePin]
  ring_nf
  simp [two_eq_zero]

private theorem X_as_monomial (u : V) :
    (X u : Poly V) = MvPolynomial.monomial (Finsupp.single u 1) 1 := by
  rw [← MvPolynomial.X_pow_eq_monomial (e := 1)]
  simp

private theorem C_mul_X_monomial (a : K) (u : V) :
    C a * (X u : Poly V) = MvPolynomial.monomial (Finsupp.single u 1) a := by
  rw [X_as_monomial]
  simpa using (MvPolynomial.C_mul_monomial
    (a := a) (a' := 1) (s := Finsupp.single u 1))

private theorem coeff_native_implication [DecidableEq V] (m : V →₀ ℕ)
    (a : K) (u v : V) :
    MvPolynomial.coeff m (C a * implication u v) =
      (if Finsupp.single u 1 = m then a else 0) +
        (if Finsupp.single u 1 + Finsupp.single v 1 = m then a else 0) := by
  have hcross :
      C a * ((X u : Poly V) * X v) =
        MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1) a := by
    calc
      C a * ((X u : Poly V) * X v) =
          (C a * X u) * X v := by ring
      _ = MvPolynomial.monomial (Finsupp.single u 1) a *
          MvPolynomial.monomial (Finsupp.single v 1) 1 := by
        rw [C_mul_X_monomial, X_as_monomial]
      _ = MvPolynomial.monomial
          (Finsupp.single u 1 + Finsupp.single v 1) (a * 1) := by
        rw [MvPolynomial.monomial_mul]
      _ = MvPolynomial.monomial
          (Finsupp.single u 1 + Finsupp.single v 1) a := by simp
  have hexp :
      C a * implication u v =
        MvPolynomial.monomial (Finsupp.single u 1) a +
          MvPolynomial.monomial
            (Finsupp.single u 1 + Finsupp.single v 1) a := by
    rw [implication]
    calc
      C a * (X u * (1 + X v)) =
          C a * X u + C a * X u * X v := by ring
      _ = C a * X u + C a * ((X u : Poly V) * X v) := by
        congr 1
        ring
      _ = MvPolynomial.monomial (Finsupp.single u 1) a +
          MvPolynomial.monomial
            (Finsupp.single u 1 + Finsupp.single v 1) a := by
        rw [C_mul_X_monomial, hcross]
  rw [hexp, MvPolynomial.coeff_add,
    MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]

private theorem coeff_native_positive [DecidableEq V] (m : V →₀ ℕ)
    (a : K) (u : V) :
    MvPolynomial.coeff m (C a * positivePin u) =
      (if 0 = m then a else 0) +
        (if Finsupp.single u 1 = m then a else 0) := by
  have hconst : (C a : Poly V) = MvPolynomial.monomial 0 a := rfl
  have hexp :
      C a * positivePin u =
        MvPolynomial.monomial 0 a +
          MvPolynomial.monomial (Finsupp.single u 1) a := by
    rw [positivePin]
    calc
      C a * (1 + X u) = C a + C a * X u := by ring
      _ = MvPolynomial.monomial 0 a +
          MvPolynomial.monomial (Finsupp.single u 1) a := by
        rw [C_mul_X_monomial, hconst]
  rw [hexp, MvPolynomial.coeff_add,
    MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]

private theorem coeff_native_negative [DecidableEq V] (m : V →₀ ℕ)
    (a : K) (u : V) :
    MvPolynomial.coeff m (C a * negativePin u) =
      if Finsupp.single u 1 = m then a else 0 := by
  rw [negativePin, C_mul_X_monomial, MvPolynomial.coeff_monomial]

private theorem coeff_native_boolean [DecidableEq V] (m : V →₀ ℕ)
    (a : K) (u : V) :
    MvPolynomial.coeff m (C a * booleanSlot u) =
      (if Finsupp.single u 2 = m then a else 0) +
        (if Finsupp.single u 1 = m then a else 0) := by
  have hsq :
      C a * ((X u : Poly V) ^ 2) =
        MvPolynomial.monomial (Finsupp.single u 2) a := by
    rw [show (X u : Poly V) ^ 2 =
      MvPolynomial.monomial (Finsupp.single u 2) 1 by
        rw [← MvPolynomial.X_pow_eq_monomial (e := 2)]]
    simpa using (MvPolynomial.C_mul_monomial
      (a := a) (a' := 1) (s := Finsupp.single u 2))
  have hexp :
      C a * booleanSlot u =
        MvPolynomial.monomial (Finsupp.single u 2) a +
          MvPolynomial.monomial (Finsupp.single u 1) a := by
    rw [booleanSlot]
    calc
      C a * (X u ^ 2 + X u) = C a * X u ^ 2 + C a * X u := by ring
      _ = MvPolynomial.monomial (Finsupp.single u 2) a +
          MvPolynomial.monomial (Finsupp.single u 1) a := by
        rw [hsq, C_mul_X_monomial]
  rw [hexp, MvPolynomial.coeff_add,
    MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]

private theorem coefficient_equation [DecidableEq V] [Fintype V]
    (E : Finset (V × V)) (Pos Neg : Finset V)
    (ce : V × V → K) (cp cn cb : V → K)
    (h :
      (∑ e ∈ E, C (ce e) * implication e.1 e.2) +
      (∑ u ∈ Pos, C (cp u) * positivePin u) +
      (∑ u ∈ Neg, C (cn u) * negativePin u) +
      (∑ u ∈ (Finset.univ : Finset V), C (cb u) * booleanSlot u) = 1)
    (m : V →₀ ℕ) :
    Finset.sum E (fun e =>
      (if Finsupp.single e.1 1 = m then ce e else 0) +
      (if Finsupp.single e.1 1 + Finsupp.single e.2 1 = m then ce e else 0)) +
    Finset.sum Pos (fun u =>
      (if 0 = m then cp u else 0) +
      (if Finsupp.single u 1 = m then cp u else 0)) +
    Finset.sum Neg (fun u =>
      if Finsupp.single u 1 = m then cn u else 0) +
    Finset.sum Finset.univ (fun u =>
      (if Finsupp.single u 2 = m then cb u else 0) +
      (if Finsupp.single u 1 = m then cb u else 0)) =
      (if 0 = m then 1 else 0) := by
  have hc := congrArg (MvPolynomial.coeff m) h
  simpa only [MvPolynomial.coeff_add, MvPolynomial.coeff_sum,
    coeff_native_implication, coeff_native_positive, coeff_native_negative,
    coeff_native_boolean, MvPolynomial.coeff_one] using hc
private theorem single_add_single_eq_single_two [DecidableEq V] {a b u : V} :
    Finsupp.single a 1 + Finsupp.single b 1 = Finsupp.single u 2 ↔
      a = u ∧ b = u := by
  constructor
  · intro h
    have hu : (if a = u then 1 else 0) + (if b = u then 1 else 0) = 2 := by
      have hh := congrArg (fun f : V →₀ ℕ => f u) h
      simpa [Finsupp.single_apply, eq_comm] using hh
    by_cases ha : a = u
    · by_cases hb : b = u
      · exact ⟨ha, hb⟩
      · simp [ha, hb] at hu
    · by_cases hb : b = u
      · simp [ha, hb] at hu
      · simp [ha, hb] at hu
  · rintro ⟨ha, hb⟩
    subst a
    subst b
    ext x
    by_cases hx : x = u <;> simp [hx]

private theorem single_ne_cross [DecidableEq V] {a u v : V} (huv : u ≠ v) :
    Finsupp.single a 1 ≠ Finsupp.single u 1 + Finsupp.single v 1 := by
  intro h
  have hv : (if a = v then 1 else 0) = 1 := by
    have hh := congrArg (fun f : V →₀ ℕ => f v) h
    simpa [Finsupp.single_apply, huv, eq_comm] using hh
  have ha : a = v := by
    by_contra hne
    simp [hne] at hv
  have hu : (if a = u then 1 else 0) =
      1 + (if u = v then 1 else 0) := by
    have hh := congrArg (fun f : V →₀ ℕ => f u) h
    simpa [Finsupp.single_apply, eq_comm] using hh
  simp [ha, huv, eq_comm] at hu

private theorem single_two_ne_cross [DecidableEq V] {a u v : V} (huv : u ≠ v) :
    Finsupp.single a 2 ≠ Finsupp.single u 1 + Finsupp.single v 1 := by
  intro h
  have hh := congrArg (fun f : V →₀ ℕ => f u) h
  by_cases hau : a = u
  · simp [Finsupp.single_apply, hau, huv, eq_comm] at hh
  · simp [Finsupp.single_apply, hau, huv, eq_comm] at hh

private theorem single_add_single_ne_single [DecidableEq V] {a b u : V} :
    Finsupp.single a 1 + Finsupp.single b 1 ≠ Finsupp.single u 1 := by
  intro h
  by_cases hau : a = u
  · have hbu : b ≠ u := by
      have hh := congrArg (fun f : V →₀ ℕ => f u) h
      simpa [Finsupp.single_apply, hau] using hh
    have hh := congrArg (fun f : V →₀ ℕ => f b) h
    simp [Finsupp.single_apply, hau, hbu, eq_comm] at hh
  · have hh := congrArg (fun f : V →₀ ℕ => f a) h
    simp [Finsupp.single_apply, hau, eq_comm] at hh

private theorem single_two_ne_single_one [DecidableEq V] {a u : V} :
    Finsupp.single a 2 ≠ Finsupp.single u 1 := by
  intro h
  by_cases hau : a = u
  · subst a
    have hh := congrArg (fun f : V →₀ ℕ => f u) h
    simp [Finsupp.single_apply] at hh
  · have hh := congrArg (fun f : V →₀ ℕ => f a) h
    simp [Finsupp.single_apply, hau, eq_comm] at hh

private theorem single_add_single_ne_zero [DecidableEq V] {a b : V} :
    Finsupp.single a 1 + Finsupp.single b 1 ≠ 0 := by
  intro h
  have hh := congrArg (fun f : V →₀ ℕ => f a) h
  simp [Finsupp.single_apply] at hh

private theorem single_cross_ne_zero [DecidableEq V] {u v : V} (huv : u ≠ v) :
    Finsupp.single u 1 + Finsupp.single v 1 ≠ 0 := by
  intro h
  have hh := congrArg (fun f : V →₀ ℕ => f u) h
  simp [Finsupp.single_apply, huv, eq_comm] at hh

private theorem single_add_single_eq_cross [DecidableEq V] {a b u v : V} (huv : u ≠ v) :
    Finsupp.single a 1 + Finsupp.single b 1 =
      Finsupp.single u 1 + Finsupp.single v 1 ↔
      (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  constructor
  · intro h
    have hu : (if a = u then 1 else 0) + (if b = u then 1 else 0) = 1 := by
      have hh := congrArg (fun f : V →₀ ℕ => f u) h
      simpa [huv, Finsupp.single_apply, eq_comm] using hh
    have hv : (if a = v then 1 else 0) + (if b = v then 1 else 0) = 1 := by
      have hh := congrArg (fun f : V →₀ ℕ => f v) h
      simpa [huv, Finsupp.single_apply, eq_comm] using hh
    by_cases hau : a = u
    · by_cases hbv : b = v
      · exact Or.inl ⟨hau, hbv⟩
      · have hav : a ≠ v := by simpa [hau] using huv
        simp [hav, hbv] at hv
    · have hbu : b = u := by
        by_contra hbu
        simp [hau, hbu] at hu
      by_cases hav : a = v
      · exact Or.inr ⟨hav, hbu⟩
      · have hbv : b ≠ v := by simpa [hbu] using huv
        simp [hav, hbv] at hv
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · subst a
      subst b
      simp [add_comm]
    · subst a
      subst b
      simp [add_comm]

private theorem sum_cross_edges [DecidableEq V]
    (E : Finset (V × V)) (ce : V × V → K) {u v : V} (huv : u ≠ v) :
    Finset.sum E (fun e =>
      if e.1 = u ∧ e.2 = v ∨ e.1 = v ∧ e.2 = u then ce e else 0) =
      (if (u, v) ∈ E then ce (u, v) else 0) +
        (if (v, u) ∈ E then ce (v, u) else 0) := by
  classical
  let g : V × V → K := fun e =>
    if e ∈ E then
      if e.1 = u ∧ e.2 = v ∨ e.1 = v ∧ e.2 = u then ce e else 0
    else 0
  have hsum :
      Finset.sum E (fun e =>
        if e.1 = u ∧ e.2 = v ∨ e.1 = v ∧ e.2 = u then ce e else 0) =
      Finset.sum E g := by
    apply Finset.sum_congr rfl
    intro e he
    simp [g, he]
  have hne : (u, v) ≠ (v, u) := by
    intro h
    exact huv (Prod.mk.inj h).1
  have hsingle := Finset.sum_eq_add (u, v) (v, u) hne
    (s := E) (f := g)
    (by
      intro e he hpair
      rcases hpair with ⟨h1, h2⟩
      simp only [g, if_pos he]
      by_cases hc : e.1 = u ∧ e.2 = v ∨ e.1 = v ∧ e.2 = u
      · rcases hc with ⟨hu, hv⟩ | ⟨hv, hu⟩
        · exact (h1 (Prod.ext hu hv)).elim
        · exact (h2 (Prod.ext hv hu)).elim
      · simp [hc])
    (by intro hnot; simp [g, hnot])
    (by intro hnot; simp [g, hnot])
  rw [hsum]
  simpa [g, hne] using hsingle

theorem cross_coefficient_equation [DecidableEq V] [Fintype V]
    (E : Finset (V × V)) (Pos Neg : Finset V)
    (ce : V × V → K) (cp cn cb : V → K)
    (h :
      (∑ e ∈ E, C (ce e) * implication e.1 e.2) +
      (∑ u ∈ Pos, C (cp u) * positivePin u) +
      (∑ u ∈ Neg, C (cn u) * negativePin u) +
      (∑ u ∈ (Finset.univ : Finset V), C (cb u) * booleanSlot u) = 1)
    {u v : V} (huv : u ≠ v) :
    (if (u, v) ∈ E then ce (u, v) else 0) +
      (if (v, u) ∈ E then ce (v, u) else 0) = 0 := by
  have hc := coefficient_equation E Pos Neg ce cp cn cb h
    (Finsupp.single u 1 + Finsupp.single v 1)
  have hzero : (0 : V →₀ ℕ) ≠ Finsupp.single u 1 + Finsupp.single v 1 := by
    intro hz
    exact (single_cross_ne_zero huv) hz.symm
  simp [single_ne_cross (u := u) (v := v) huv,
    single_two_ne_cross (u := u) (v := v) huv,
    single_add_single_eq_cross (u := u) (v := v) huv,
    hzero] at hc
  rw [sum_cross_edges E ce huv] at hc
  simpa using hc

theorem constant_coefficient_equation [DecidableEq V] [Fintype V]
    (E : Finset (V × V)) (Pos Neg : Finset V)
    (ce : V × V → K) (cp cn cb : V → K)
    (h :
      (∑ e ∈ E, C (ce e) * implication e.1 e.2) +
      (∑ u ∈ Pos, C (cp u) * positivePin u) +
      (∑ u ∈ Neg, C (cn u) * negativePin u) +
      (∑ u ∈ (Finset.univ : Finset V), C (cb u) * booleanSlot u) = 1) :
    (∑ u ∈ Pos, cp u) = 1 := by
  have hc := coefficient_equation E Pos Neg ce cp cn cb h (0 : V →₀ ℕ)
  simp [Finsupp.single_eq_zero, single_add_single_ne_zero,
    eq_comm, Finset.sum_const_zero] at hc
  simpa using hc

theorem linear_coefficient_equation [DecidableEq V] [Fintype V]
    (E : Finset (V × V)) (Pos Neg : Finset V)
    (ce : V × V → K) (cp cn cb : V → K)
    (h :
      (∑ e ∈ E, C (ce e) * implication e.1 e.2) +
      (∑ u ∈ Pos, C (cp u) * positivePin u) +
      (∑ u ∈ Neg, C (cn u) * negativePin u) +
      (∑ u ∈ (Finset.univ : Finset V), C (cb u) * booleanSlot u) = 1)
    (u : V) :
    (∑ e ∈ E, if e.1 = u then ce e else 0) +
      (if u ∈ Pos then cp u else 0) +
      (if u ∈ Neg then cn u else 0) + cb u = 0 := by
  have hl := coefficient_equation E Pos Neg ce cp cn cb h (Finsupp.single u 1)
  have hcross :
      Finset.sum E (fun e =>
        if Finsupp.single u 1 =
          Finsupp.single e.1 1 + Finsupp.single e.2 1 then ce e else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    have hne : Finsupp.single u 1 ≠
        Finsupp.single e.1 1 + Finsupp.single e.2 1 :=
      (single_add_single_ne_single (a := e.1) (b := e.2) (u := u)).symm
    simp [hne]
  simp [single_two_ne_single_one, Finsupp.single_eq_single_iff,
    Finsupp.single_eq_zero, eq_comm, Finset.sum_ite_eq] at hl
  rw [Finset.sum_add_distrib] at hl
  rw [hcross] at hl
  simpa [eq_comm] using hl

theorem degreeOne_implies_opposite [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (Pos Neg : Finset V)
    (hcert : DegreeOneIPS E Pos Neg) :
    OppositePinsReversiblyConnected E Pos Neg := by
  classical
  by_contra hno
  rcases hcert with ⟨ce, cp, cn, cb, hpoly⟩
  let hasPositive : V → Prop :=
    fun u => ∃ p ∈ Pos, ReversibleConnected E p u
  let assignment : V → K := fun u => if hasPositive u then 1 else 0
  have htransport {u v : V} (hconn : ReversibleConnected E u v) :
      hasPositive u ↔ hasPositive v := by
    constructor
    · rintro ⟨p, hp, hpu⟩
      exact ⟨p, hp, Relation.EqvGen.trans p u v hpu hconn⟩
    · rintro ⟨p, hp, hpv⟩
      exact ⟨p, hp, Relation.EqvGen.trans p v u hpv hconn.symm⟩
  have hassign_eq {u v : V} (hconn : ReversibleConnected E u v) :
      assignment u = assignment v := by
    by_cases hu : hasPositive u
    · have hv : hasPositive v := (htransport hconn).mp hu
      simp [assignment, hu, hv]
    · have hv : ¬ hasPositive v := by
        intro hv
        exact hu ((htransport hconn).mpr hv)
      simp [assignment, hu, hv]
  have hbit_cases (u : V) : assignment u = 0 ∨ assignment u = 1 := by
    by_cases hp : hasPositive u <;> simp [assignment, hp]
  have htwo : (1 : K) + 1 = 0 := by decide
  have heval_imp (u v : V) (hbit : assignment u = assignment v) :
      MvPolynomial.eval assignment (implication u v) = 0 := by
    simp only [implication, map_mul, MvPolynomial.eval_X, map_add, map_one]
    rw [← hbit]
    rcases hbit_cases u with hzero | hone
    · simp [hzero]
    · rw [hone]
      simp [htwo]
  have heval_bool (u : V) :
      MvPolynomial.eval assignment (booleanSlot u) = 0 := by
    simp only [booleanSlot, map_add, map_pow, MvPolynomial.eval_X]
    rcases hbit_cases u with hzero | hone
    · simp [hzero]
    · rw [hone]
      simp [htwo]
  have hpos_bit {u : V} (hu : u ∈ Pos) : assignment u = 1 := by
    have hp : hasPositive u := ⟨u, hu, Relation.EqvGen.refl u⟩
    simp [assignment, hp]
  have hneg_bit {u : V} (hu : u ∈ Neg) : assignment u = 0 := by
    have hp : ¬ hasPositive u := by
      rintro ⟨p, hp, hpu⟩
      exact hno ⟨p, hp, u, hu, hpu⟩
    simp [assignment, hp]
  have heval_positive {u : V} (hu : u ∈ Pos) :
      MvPolynomial.eval assignment (positivePin u) = 0 := by
    simp only [positivePin, map_add, map_one, MvPolynomial.eval_X]
    rw [hpos_bit hu]
    simp [htwo]
  have heval_negative {u : V} (hu : u ∈ Neg) :
      MvPolynomial.eval assignment (negativePin u) = 0 := by
    simp only [negativePin, MvPolynomial.eval_X]
    rw [hneg_bit hu]
  have hedge_term (e : V × V) (he : e ∈ E) :
      MvPolynomial.eval assignment (C (ce e) * implication e.1 e.2) = 0 := by
    simp only [map_mul, MvPolynomial.eval_C]
    by_cases loop : e.1 = e.2
    · rw [heval_imp e.1 e.2 (congrArg assignment loop)]
      simp
    · by_cases hrev : (e.2, e.1) ∈ E
      · have hconn : ReversibleConnected E e.1 e.2 :=
          Relation.EqvGen.rel e.1 e.2 ⟨he, hrev⟩
        rw [heval_imp e.1 e.2 (hassign_eq hconn)]
        simp
      · have hcoef := cross_coefficient_equation E Pos Neg ce cp cn cb hpoly loop
        have hz : ce e = 0 := by
          simpa [he, hrev] using hcoef
        simp [hz]
  have heval_edge_sum :
      (∑ e ∈ E, MvPolynomial.eval assignment
        (C (ce e) * implication e.1 e.2)) = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    exact hedge_term e he
  have heval_pos_sum :
      (∑ u ∈ Pos, MvPolynomial.eval assignment
        (C (cp u) * positivePin u)) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    rw [map_mul, MvPolynomial.eval_C, heval_positive hu, mul_zero]
  have heval_neg_sum :
      (∑ u ∈ Neg, MvPolynomial.eval assignment
        (C (cn u) * negativePin u)) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    rw [map_mul, MvPolynomial.eval_C, heval_negative hu, mul_zero]
  have heval_bool_sum :
      (∑ u ∈ (Finset.univ : Finset V), MvPolynomial.eval assignment
        (C (cb u) * booleanSlot u)) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    rw [map_mul, MvPolynomial.eval_C, heval_bool u, mul_zero]
  have heval_zero :
      MvPolynomial.eval assignment
        ((∑ e ∈ E, C (ce e) * implication e.1 e.2) +
        (∑ u ∈ Pos, C (cp u) * positivePin u) +
        (∑ u ∈ Neg, C (cn u) * negativePin u) +
        (∑ u ∈ (Finset.univ : Finset V), C (cb u) * booleanSlot u)) = 0 := by
    simp only [map_add, map_sum]
    rw [heval_edge_sum, heval_pos_sum, heval_neg_sum, heval_bool_sum]
    simp
  have heval_one := congrArg (MvPolynomial.eval assignment) hpoly
  rw [heval_zero] at heval_one
  norm_num at heval_one

theorem square_coefficient_equation [DecidableEq V] [Fintype V]
    (E : Finset (V × V)) (Pos Neg : Finset V)
    (ce : V × V → K) (cp cn cb : V → K)
    (h :
      (∑ e ∈ E, C (ce e) * implication e.1 e.2) +
      (∑ u ∈ Pos, C (cp u) * positivePin u) +
      (∑ u ∈ Neg, C (cn u) * negativePin u) +
      (∑ u ∈ (Finset.univ : Finset V), C (cb u) * booleanSlot u) = 1)
    (u : V) :
    (if (u, u) ∈ E then ce (u, u) else 0) + cb u = 0 := by
  have hsq := coefficient_equation E Pos Neg ce cp cn cb h (Finsupp.single u 2)
  have hsum :
      Finset.sum E (fun e =>
        if e.1 = u ∧ e.2 = u then ce e else 0) =
        if (u, u) ∈ E then ce (u, u) else 0 := by
    by_cases hu : (u, u) ∈ E
    · calc
        Finset.sum E (fun e =>
            if e.1 = u ∧ e.2 = u then ce e else 0) =
            (if (u, u).1 = u ∧ (u, u).2 = u then ce (u, u) else 0) :=
          Finset.sum_eq_single_of_mem (u, u) hu (by
            intro e he hne
            by_cases hc : e.1 = u ∧ e.2 = u
            · have heq : e = (u, u) := Prod.ext hc.1 hc.2
              exact (hne heq).elim
            · simp [hc])
        _ = ce (u, u) := by simp
        _ = if (u, u) ∈ E then ce (u, u) else 0 := by simp [hu]
    · rw [Finset.sum_eq_zero]
      · simp [hu]
      · intro e he
        by_cases hc : e.1 = u ∧ e.2 = u
        · have heq : e = (u, u) := Prod.ext hc.1 hc.2
          subst e
          exact (hu he).elim
        · simp [hc]
  simp [single_add_single_eq_single_two, Finsupp.single_eq_single_iff] at hsq
  have hzero : (0 : V →₀ ℕ) ≠ Finsupp.single u 2 := by
    intro hz
    have hnz : Finsupp.single u 2 ≠ (0 : V →₀ ℕ) :=
      Finsupp.single_ne_zero.mpr (by decide : (2 : ℕ) ≠ 0)
    exact hnz hz.symm
  simp [hzero] at hsq
  rw [hsum] at hsq
  simpa using hsq

theorem reversible_pins_degree_one_iff [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (Pos Neg : Finset V) :
    GlobalCriterion E Pos Neg := by
  constructor
  · exact degreeOne_implies_opposite E Pos Neg
  · exact pins_connected_certificate E Pos Neg

theorem ReversiblePinsDegreeOneCriterion [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (Pos Neg : Finset V) :
    DegreeOneIPS E Pos Neg ↔ OppositePinsReversiblyConnected E Pos Neg :=
  reversible_pins_degree_one_iff E Pos Neg

def GlobalCriterionStatement : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (Pos Neg : Finset V),
    GlobalCriterion E Pos Neg

theorem globalCriterionStatementProof : GlobalCriterionStatement := by
  intro V _ _ E Pos Neg
  exact reversible_pins_degree_one_iff E Pos Neg

def NativeIdentityStatement : Prop :=
    (∀ {V : Type} (u v : V),
      implication u v + implication v u = (X u : Poly V) + X v) ∧
    (∀ {V : Type} (u : V), positivePin u + negativePin u = (1 : Poly V)) ∧
    (∀ {V : Type} (u : V), implication u u = booleanSlot u) ∧
    (∀ {V : Type} (u v : V), implication u v = X u + X u * X v)

theorem nativeIdentityProof : NativeIdentityStatement := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V u v
    exact reversible_edge_identity u v
  · intro V u
    exact opposite_pins_identity u
  · intro V u
    exact self_loop_identity u
  · intro V u v
    exact one_way_cross_term u v

end ReversiblePins

theorem solution : ReversiblePins.GlobalCriterionStatement :=
  ReversiblePins.globalCriterionStatementProof
