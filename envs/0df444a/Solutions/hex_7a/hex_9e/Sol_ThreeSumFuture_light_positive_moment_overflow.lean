-- Prove2me | solution 1 for ThreeSumFuture.light_positive_moment_overflow
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T04:15:25.250149+00:00
-- url     : https://prove2.me/submissions/0b36f91e-3cb5-4b77-9ff2-9613270c8187

import Definitions.hex_c0.hex_46.Def_Submission_ThreeSum_LightMomentZeroDetector
import Theorems.hex_d3.hex_51.Thm_Light_Meets_of_body
import Theorems.hex_37.hex_65.Thm_Light_Ends_iteLast
import Theorems.hex_b6.hex_8e.Thm_Light_Ends_set
import Theorems.hex_ca.hex_24.Thm_ThreeSum_LightMomentZeroDetector_atoms_moment
import Theorems.hex_cd.hex_54.Thm_ThreeSum_LightMomentZeroDetector_atoms_abs
import Theorems.hex_2e.hex_a2.Thm_ThreeSum_LightMomentZeroDetector_atoms_safe
import Theorems.hex_85.hex_2d.Thm_ThreeSum_LightFixedArithmetic_Circuit_compile_safe
import Theorems.hex_71.hex_27.Thm_ThreeSum_LightFixedArithmetic_Circuit_compile_val
import Theorems.hex_82.hex_33.Thm_ThreeSum_LightFixedArithmetic_Circuit_coefficient_pos
import Theorems.hex_71.hex_be.Thm_ThreeSum_LightFixedArithmetic_Circuit_bound_polynomial
import Theorems.hex_20.hex_88.Thm_ThreeSum_LightMomentDeterminant_eval_leading
import Theorems.hex_f3.hex_d0.Thm_ThreeSumFuture_hankel_support_threshold

open ThreeSum Light LightFixedArithmetic LightMomentDeterminant
open scoped BigOperators

set_option maxHeartbeats 300000

theorem solution (H : ℕ) :
    ∃ (prog : Program) (steps degree : ℕ) (coeff : ℤ), 1 ≤ coeff ∧
      ∀ (A : Finset ℤ) (w : ℤ → ℤ), (∀ s ∈ A, 0 < w s) →
      ∀ (base depth : ℕ) (mem : ℕ → ℤ) (lim : Limits) (U : ℤ), 0 ≤ U →
      base + (2*H+1) ≤ lim.space → (lim.space : ℤ) ≤ lim.word →
      max 1 (coeff*(U+1)^degree) ≤ lim.word →
      (∀ k ≤ 2*H, |mem (base+k)| ≤ U) →
      (∀ k ≤ 2*H, mem (base+k) = ∑ s ∈ A, w s * s^k) →
      Meets lim prog 0 depth [base, 0] mem steps
        (fun r out => r = (if H < A.card then 1 else 0 : ℤ) ∧ out = mem) := by
  classical
  let circ := leading (H+1)
  let test := circ.compile (LightMomentZeroDetector.atoms H)
  let body : Stmt := .ite (.eq test (k 0)) (.set 0 (k 0)) (.set 0 (k 1))
  refine ⟨[body], test.cost+20, circ.degree, circ.coefficient, circ.coefficient_pos, ?_⟩
  intro A w hw base depth mem lim U hU hspace hsw hword habs hmem
  let σ : State := ⟨frame [base,0], mem⟩
  have hsafe : test.Safe lim σ := circ.compile_safe _ σ hU
    (LightMomentZeroDetector.atoms_safe H base 0 mem hspace hsw)
    (LightMomentZeroDetector.atoms_abs H base 0 mem U hU (by simpa using hU) habs)
    ((circ.bound_polynomial hU).trans ((le_max_right _ _).trans hword))
  let M : Matrix (Fin (H+1)) (Fin (H+1)) ℤ := fun i j => ∑ s ∈ A, w s * s^(i.val+j.val)
  have hmatrix : test.val σ = M.det := by
    rw [show test = (leading (H+1)).compile (LightMomentZeroDetector.atoms H) from rfl,
      Circuit.compile_val, eval_leading]
    congr 1
    ext i j
    change (LightMomentZeroDetector.atoms H (i.val+j.val+1)).val ⟨frame [base,0],mem⟩ = _
    have hidx : i.val+j.val ≤ 2*H := by have := i.isLt; have := j.isLt; omega
    rw [LightMomentZeroDetector.atoms_moment H base _ 0 mem hidx]
    exact hmem _ hidx
  have hiff : test.val σ ≠ 0 ↔ H < A.card := by
    rw [hmatrix]
    exact (ThreeSumFuture.hankel_support_threshold A w hw 0 (H+1)).1
  have hwone : 1 ≤ lim.word := (le_max_left _ _).trans hword
  apply Meets.of_body (show ([body] : Program)[0]? = some body from rfl)
  change Ends lim [body] depth (.ite (.eq test (k 0)) (.set 0 (k 0)) (.set 0 (k 1))) σ _ _
  refine Ends.iteLast ?_ ?_ ⟨hsafe,by change (0 : ℤ) ≤ lim.word; omega⟩
    (by simp [Cond.cost, Expr.cost] <;> omega)
  · intro h
    change test.val σ = 0 at h
    have hsmall : ¬ H < A.card := fun ht => (hiff.mpr ht) h
    apply Ends.set (by change (0 : ℤ) ≤ lim.word; omega) (by simp [Cond.cost, Expr.cost] <;> omega)
    simp [hsmall, σ, Expr.val]
  · intro h
    change test.val σ ≠ 0 at h
    have hlarge := hiff.mp h
    apply Ends.set (by change (1 : ℤ) ≤ lim.word; omega) (by simp [Cond.cost, Expr.cost] <;> omega)
    simp [hlarge, σ, Expr.val]
