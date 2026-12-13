-- Prove2me | solution 1 for KLP2012.Bridges.erlangExponentialJets
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:30:00.024889+00:00
-- url     : https://prove2.me/submissions/8c764580-6dbe-4264-a033-5951cab8a3c5

import Mathlib
open Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (A B C a b p : ℝ)
    (h : ∀ x>0,W x=A*Real.exp (a*x)+B*Real.exp (b*x)+C*Real.exp (p*x))
    (x : ℝ) (hx : 0<x) :
    deriv W x=A*a*Real.exp (a*x)+B*b*Real.exp (b*x)+C*p*Real.exp (p*x) ∧
    iteratedDeriv 2 W x=A*a^2*Real.exp (a*x)+B*b^2*Real.exp (b*x)+C*p^2*Real.exp (p*x) := by
  have e1 (A a x : ℝ) : HasDerivAt (fun y=>A*Real.exp (a*y)) (A*a*Real.exp (a*x)) x := by
    have H := (((hasDerivAt_id x).const_mul a).exp).const_mul A
    simpa only [id_eq,mul_one,mul_assoc,mul_comm,mul_left_comm] using H
  have ee (A B C y : ℝ) :
      HasDerivAt (fun z=>A*Real.exp (a*z)+B*Real.exp (b*z)+C*Real.exp (p*z))
        (A*a*Real.exp (a*y)+B*b*Real.exp (b*y)+C*p*Real.exp (p*y)) y :=
    ((e1 A a y).add (e1 B b y)).add (e1 C p y)
  have hS (y : ℝ) (hy : 0<y) :
      deriv W y=A*a*Real.exp (a*y)+B*b*Real.exp (b*y)+C*p*Real.exp (p*y) := by
    exact ((ee A B C y).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      exact h z hz)).deriv
  refine ⟨hS x hx,?_⟩
  have H := (ee (A*a) (B*b) (C*p) x).congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact hS y hy)
  have HH := H.deriv
  simp only [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_zero]
  rw [HH]
  ring
