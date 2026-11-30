-- Prove2me | solution 1 for FuchsThesis.Helstrom.eq_3_11
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:15:30.419586+00:00
-- url     : https://prove2.me/submissions/c82d6717-bf21-4fb3-bb8d-47ac14f8e2c0

import Definitions.hex_4e.hex_f6.Def_FuchsThesis_Helstrom_bayesError
import Definitions.hex_46.hex_23.Def_FuchsThesis_Helstrom_binaryError
import Definitions.hex_f9.hex_35.Def_FuchsVdGraaf_IsPOVM
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

open scoped ComplexOrder
namespace FuchsThesis.Helstrom

/-- Fuchs, *Distinguishability and Accessible Information in Quantum Theory*,
arXiv:quant-ph/9601020v1, eq. (3.11), p.44 (PDF p.53): for density operators `ρ̂₀, ρ̂₁` and priors
`π₀, π₁`,
`min_{Ê_b} ∑_b min{π₀tr(ρ̂₀Ê_b), π₁tr(ρ̂₁Ê_b)} = min_{Ê₀,Ê₁} (π₀ tr(ρ̂₀Ê₁) + π₁ tr(ρ̂₁Ê₀))`,
the left minimum over all POVMs and the right one over binary-valued POVMs `{Ê₀, Ê₁}`.

**Formalization Note.** "`min A = min B`" is stated as: there is a value `v` that is the least
element (`IsLeast`) both of the set of values `bayesError π₀ π₁ ρ₀ ρ₁ E` over every POVM
`E : Fin m → Matrix n n ℂ` with any `m`, and of the set of values `binaryError π₀ π₁ ρ₀ ρ₁ E` over
every two-outcome POVM `E : Fin 2 → Matrix n n ℂ`. So both minima exist and coincide. -/
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] (π0 π1 : ℝ) (hπ0 : 0 ≤ π0)
    (hπ1 : 0 ≤ π1) (hπ : π0 + π1 = 1) (ρ0 ρ1 : Matrix n n ℂ)
    (h0 : WildeQIT.IsDensityOperator ρ0) (h1 : WildeQIT.IsDensityOperator ρ1) :
    ∃ v : ℝ,
      IsLeast {w : ℝ | ∃ (m : ℕ) (E : Fin m → Matrix n n ℂ),
        FuchsVdGraaf.IsPOVM E ∧ w = bayesError π0 π1 ρ0 ρ1 E} v ∧
      IsLeast {w : ℝ | ∃ E : Fin 2 → Matrix n n ℂ,
        FuchsVdGraaf.IsPOVM E ∧ w = binaryError π0 π1 ρ0 ρ1 E} v  := by
  classical
  set D : Matrix n n ℂ := (π0 : ℂ) • ρ0 - (π1 : ℂ) • ρ1 with hD
  have herm : D.IsHermitian := by
    have a : ∀ (c : ℝ) (M : Matrix n n ℂ), M.IsHermitian → ((c:ℂ) • M).IsHermitian := by
      intro c M hM
      show ((c:ℂ) • M).conjTranspose = _
      rw [Matrix.conjTranspose_smul, hM.eq, Complex.star_def, Complex.conj_ofReal]
    exact (a π0 ρ0 h0.1.1).sub (a π1 ρ1 h1.1.1)
  set v : n → (n → ℂ) := fun i => ⇑(herm.eigenvectorBasis i) with hv
  set lam := herm.eigenvalues with hlam
  set U : Matrix n n ℂ := (herm.eigenvectorUnitary : Matrix n n ℂ) with hU
  have uu : U * star U = 1 := Unitary.coe_mul_star_self _
  have uu' : star U * U = 1 := Unitary.coe_star_mul_self _
  have sp : D = U * Matrix.diagonal (fun i => (lam i : ℂ)) * star U := by
    conv_lhs => rw [herm.spectral_theorem]
    rfl
  -- trace of D against any operator, in the eigenbasis
  have trD : ∀ E : Matrix n n ℂ, (D * E).trace = ∑ i, (lam i : ℂ) * (star U * E * U) i i := by
    intro E
    have e : (D * E).trace = (Matrix.diagonal (fun i => (lam i : ℂ)) * (star U * E * U)).trace := by
      conv_lhs => rw [sp]
      have a : U * Matrix.diagonal (fun i => (lam i : ℂ)) * star U * E = U * (Matrix.diagonal (fun i => (lam i : ℂ)) * (star U * E)) := by
        simp only [Matrix.mul_assoc]
      rw [a, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [e]
    unfold Matrix.trace Matrix.diag
    exact Finset.sum_congr rfl (fun i _ => Matrix.diagonal_mul _ _ _ _)
  have bnd : ∀ E : Matrix n n ℂ, E.PosSemidef → (1 - E).PosSemidef → ∑ i, min (lam i) 0 ≤ (D * E).trace.re := by
    intro E hE hE1
    rw [trD, Complex.re_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [Complex.re_ofReal_mul]
    set x := (star U * E * U) i i with hx
    have q0 : 0 ≤ x.re := by
      open scoped ComplexOrder in
      have h : (star U * E * U).PosSemidef := by
        rw [Matrix.star_eq_conjTranspose]; exact hE.conjTranspose_mul_mul_same U
      open scoped ComplexOrder in
      have := (Complex.le_def.1 (h.diag_nonneg (i := i))).1
      simpa using this
    have q1 : x.re ≤ 1 := by
      open scoped ComplexOrder in
      have h : (star U * (1 - E) * U).PosSemidef := by
        rw [Matrix.star_eq_conjTranspose]; exact hE1.conjTranspose_mul_mul_same U
      have e : star U * (1 - E) * U = 1 - star U * E * U := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, uu']
      rw [e] at h
      open scoped ComplexOrder in
      have := (Complex.le_def.1 (h.diag_nonneg (i := i))).1
      rw [Matrix.sub_apply, Matrix.one_apply_eq, ← hx, Complex.sub_re, Complex.one_re, Complex.zero_re] at this
      linarith
    rcases le_total (lam i) 0 with c | c
    · rw [min_eq_left c]
      have := mul_le_mul_of_nonpos_left q1 c
      linarith
    · rw [min_eq_right c]; exact mul_nonneg c q0
  set S : ℝ := ∑ i, min (lam i) 0 with hS
  set Q : Matrix n n ℂ := U * Matrix.diagonal (fun i => if lam i < 0 then (1:ℂ) else 0) * star U with hQ
  have inner : star U * Q * U = Matrix.diagonal (fun i => if lam i < 0 then (1:ℂ) else 0) := by
    rw [hQ]
    simp only [Matrix.mul_assoc]
    rw [uu', Matrix.mul_one, ← Matrix.mul_assoc, uu', Matrix.one_mul]
  have trQ : (D * Q).trace.re = S := by
    rw [trD, Complex.re_sum, hS]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [inner, Matrix.diagonal_apply_eq, Complex.re_ofReal_mul]
    split_ifs with c
    · rw [Complex.one_re, mul_one, min_eq_left c.le]
    · rw [Complex.zero_re, mul_zero, min_eq_right (not_lt.1 c)]
  have diagpsd : ∀ d : n → ℝ, (∀ i, 0 ≤ d i) → (U * Matrix.diagonal (fun i => (d i : ℂ)) * star U).PosSemidef := by
    intro d hd
    open scoped ComplexOrder in
    have h : (Matrix.diagonal (fun i => (d i : ℂ))).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.2 (fun i => by exact_mod_cast hd i)
    rw [Matrix.star_eq_conjTranspose]
    open scoped ComplexOrder in
    exact h.mul_mul_conjTranspose_same U
  have Qpsd : Q.PosSemidef := by
    have e : Q = U * Matrix.diagonal (fun i => (((if lam i < 0 then (1:ℝ) else 0) : ℝ) : ℂ)) * star U := by
      rw [hQ]; congr 2; congr 1; funext i; split_ifs <;> simp
    rw [e]; exact diagpsd _ (fun i => by split_ifs <;> norm_num)
  have Qpsd' : (1 - Q).PosSemidef := by
    have e : 1 - Q = U * Matrix.diagonal (fun i => (((if lam i < 0 then (0:ℝ) else 1) : ℝ) : ℂ)) * star U := by
      have d : Matrix.diagonal (fun i => (((if lam i < 0 then (0:ℝ) else 1) : ℝ) : ℂ))
          = 1 - Matrix.diagonal (fun i => if lam i < 0 then (1:ℂ) else 0) := by
        rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
        congr 1; funext i; split_ifs <;> simp
      rw [d, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, uu, hQ]
    rw [e]; exact diagpsd _ (fun i => by split_ifs <;> norm_num)
  -- both error functionals in terms of D
  have od : ∀ (ρ M : Matrix n n ℂ), FuchsVdGraaf.outcomeDist ρ (fun _ : Fin 1 => M) 0 = (ρ * M).trace.re := fun _ _ => rfl
  have odg : ∀ {m : ℕ} (ρ : Matrix n n ℂ) (E : Fin m → Matrix n n ℂ) (b), FuchsVdGraaf.outcomeDist ρ E b = (ρ * E b).trace.re := fun _ _ _ => rfl
  have diffD : ∀ E : Matrix n n ℂ, π0 * (ρ0 * E).trace.re = π1 * (ρ1 * E).trace.re + (D * E).trace.re := by
    intro E
    rw [hD, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      Complex.sub_re, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    ring
  have total1 : ∀ {m : ℕ} (E : Fin m → Matrix n n ℂ), ∑ b, E b = 1 → ∑ b, (ρ1 * E b).trace.re = 1 := by
    intro m E hE
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, hE, Matrix.mul_one, h1.2, Complex.one_re]
  have bayes : ∀ {m : ℕ} (E : Fin m → Matrix n n ℂ), ∑ b, E b = 1 →
      FuchsThesis.Helstrom.bayesError π0 π1 ρ0 ρ1 E = π1 + ∑ b, min ((D * E b).trace.re) 0 := by
    intro m E hE
    unfold FuchsThesis.Helstrom.bayesError
    have t : ∀ b, min (π0 * FuchsVdGraaf.outcomeDist ρ0 E b) (π1 * FuchsVdGraaf.outcomeDist ρ1 E b)
        = π1 * (ρ1 * E b).trace.re + min ((D * E b).trace.re) 0 := by
      intro b
      rw [odg, odg, diffD, ← min_add_add_left, add_zero]
    rw [Finset.sum_congr rfl (fun b _ => t b), Finset.sum_add_distrib, ← Finset.mul_sum, total1 E hE, mul_one]
  have lower : ∀ {m : ℕ} (E : Fin m → Matrix n n ℂ), FuchsVdGraaf.IsPOVM E → π1 + S ≤ FuchsThesis.Helstrom.bayesError π0 π1 ρ0 ρ1 E := by
    intro m E hE
    rw [bayes E hE.2]
    set T := Finset.univ.filter (fun b => (D * E b).trace.re < 0) with hT
    have e : ∑ b, min ((D * E b).trace.re) 0 = (D * ∑ b ∈ T, E b).trace.re := by
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, hT, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      split_ifs with c
      · exact min_eq_left c.le
      · exact min_eq_right (not_lt.1 c)
    rw [e]
    have p1 : (∑ b ∈ T, E b).PosSemidef := by
      open scoped ComplexOrder in
      exact Matrix.posSemidef_sum _ (fun b _ => hE.1 b)
    have p2 : (1 - ∑ b ∈ T, E b).PosSemidef := by
      have : 1 - ∑ b ∈ T, E b = ∑ b ∈ Finset.univ.filter (fun b => b ∉ T), E b := by
        rw [← hE.2, sub_eq_iff_eq_add, add_comm]
        have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun b => b ∈ T) E
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter] at this
        exact this.symm
      rw [this]
      open scoped ComplexOrder in
      exact Matrix.posSemidef_sum _ (fun b _ => hE.1 b)
    have := bnd _ p1 p2
    linarith
  set E2 : Fin 2 → Matrix n n ℂ := ![1 - Q, Q] with hE2
  have povm2 : FuchsVdGraaf.IsPOVM E2 := by
    refine ⟨fun x => ?_, ?_⟩
    · fin_cases x
      · exact Qpsd'
      · exact Qpsd
    · rw [Fin.sum_univ_two]; show 1 - Q + Q = 1; rw [sub_add_cancel]
  have bin : ∀ E : Fin 2 → Matrix n n ℂ, ∑ b, E b = 1 → FuchsThesis.Helstrom.binaryError π0 π1 ρ0 ρ1 E = π1 + (D * E 1).trace.re := by
    intro E hE
    unfold FuchsThesis.Helstrom.binaryError
    rw [odg, odg, diffD]
    have := total1 E hE
    rw [Fin.sum_univ_two] at this
    have h0' : π1 * (ρ1 * E 0).trace.re = π1 - π1 * (ρ1 * E 1).trace.re := by
      have : (ρ1 * E 0).trace.re = 1 - (ρ1 * E 1).trace.re := by linarith
      rw [this]; ring
    rw [h0']; ring
  have ach2 : FuchsThesis.Helstrom.binaryError π0 π1 ρ0 ρ1 E2 = π1 + S := by
    rw [bin E2 povm2.2]
    show π1 + (D * Q).trace.re = _
    rw [trQ]
  have achB : FuchsThesis.Helstrom.bayesError π0 π1 ρ0 ρ1 E2 = π1 + S := by
    refine le_antisymm ?_ (lower E2 povm2)
    rw [bayes E2 povm2.2, Fin.sum_univ_two]
    have a : min ((D * E2 0).trace.re) 0 ≤ 0 := min_le_right _ _
    have b : min ((D * E2 1).trace.re) 0 ≤ S := by
      refine (min_le_left _ _).trans (le_of_eq ?_)
      show (D * Q).trace.re = S
      exact trQ
    linarith
  refine ⟨π1 + S, ⟨⟨2, E2, povm2, achB.symm⟩, ?_⟩, ⟨⟨E2, povm2, ach2.symm⟩, ?_⟩⟩
  · rintro w ⟨m, E, hE, rfl⟩
    exact lower E hE
  · rintro w ⟨E, hE, rfl⟩
    rw [bin E hE.2]
    have p2 : (1 - E 1).PosSemidef := by
      have : 1 - E 1 = E 0 := by
        rw [← hE.2, Fin.sum_univ_two, add_sub_cancel_right]
      rw [this]; exact hE.1 0
    have := bnd _ (hE.1 1) p2
    linarith


end FuchsThesis.Helstrom

