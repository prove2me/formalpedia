-- Prove2me | solution 1 for GlobalTheory.HolArc.exists_line
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:48:46.515784+00:00
-- url     : https://prove2.me/submissions/3e45dd33-ec25-470e-ac77-b44c4e2edcff

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Separation.Basic

set_option autoImplicit false

open scoped Topology

theorem solution (m : ℕ) (q : MvPolynomial (Fin m) ℂ) (hq : q ≠ 0) (b₀ : Fin m → ℂ) :
    ∃ (v : Fin m → ℂ) (ρ : ℝ), 0 < ρ ∧
      ∀ u ∈ Metric.ball (0 : ℂ) ρ, u ≠ 0 → MvPolynomial.eval (b₀ + u • v) q ≠ 0 := by
  classical
  obtain ⟨b, hb⟩ : ∃ b : Fin m → ℂ, MvPolynomial.eval b q ≠ 0 := by
    by_contra h
    apply hq
    apply MvPolynomial.funext
    intro b
    rw [map_zero]
    exact not_not.mp (fun hb => h ⟨b, hb⟩)
  let v : Fin m → ℂ := b - b₀
  let p : Polynomial ℂ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i => Polynomial.C (b₀ i) + Polynomial.X * Polynomial.C (v i)) q
  have hp_eval (u : ℂ) : p.eval u = MvPolynomial.eval (b₀ + u • v) q := by
    change (Polynomial.evalRingHom u) (MvPolynomial.eval₂Hom _ _ q) = _
    rw [MvPolynomial.map_eval₂Hom]
    have hc : (Polynomial.evalRingHom u).comp Polynomial.C = RingHom.id ℂ := by
      ext z
      simp
    rw [hc]
    change MvPolynomial.eval (fun i => Polynomial.eval u
      (Polynomial.C (b₀ i) + Polynomial.X * Polynomial.C (v i))) q = _
    apply congrArg (fun s : Fin m → ℂ => MvPolynomial.eval s q)
    funext i
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  have hline : b₀ + (1 : ℂ) • v = b := by
    ext i
    simp [v, sub_eq_add_neg]
  have hp : p ≠ 0 := by
    intro hp0
    apply hb
    have he := hp_eval 1
    rw [hline, hp0, Polynomial.eval_zero] at he
    exact he.symm
  have hf : Set.Finite ({u : ℂ | p.IsRoot u} \ {0}) :=
    (Polynomial.finite_setOfPred_isRoot hp).sdiff
  have hn : ({u : ℂ | p.IsRoot u} \ {0})ᶜ ∈ 𝓝 (0 : ℂ) :=
    hf.isClosed.compl_mem_nhds (by simp)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨v, ρ, hρ, ?_⟩
  intro u hu hu0 hz
  apply hball hu
  refine ⟨?_, ?_⟩
  · change p.eval u = 0
    rw [hp_eval]
    exact hz
  · simpa using hu0

#print axioms solution
