-- Prove2me | solution 1 for GevreyGibbsSep.lemma_B_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:01:08.706019+00:00
-- url     : https://prove2.me/submissions/b4c60119-03f2-4a93-a348-3aac10139c6f

import Mathlib
import Definitions.hex_86.hex_5b.Def_GevreyGibbsSep_Torus
import Definitions.hex_73.hex_b6.Def_GevreyGibbsSep_toTorus
import Definitions.hex_e8.hex_f2.Def_GevreyGibbsSep_partitionFn
import Definitions.hex_4c.hex_5f.Def_GevreyGibbsSep_SamplingAlg
import Definitions.hex_12.hex_e1.Def_GevreyGibbsSep_runAnswers
import Definitions.hex_92.hex_10.Def_GevreyGibbsSep_nullAnswer

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace GevreyGibbsSep.LB1

theorem toTorus_torusRep {d : ℕ} (q : Torus d) : toTorus (torusRep q) = q := by
  funext i
  simp only [toTorus, torusRep]
  exact AddCircle.coe_equivIco

theorem iterPartial_congr {d : ℕ} (l : List (Fin d)) {f g : (Fin d → ℝ) → ℝ} {y : Fin d → ℝ}
    (h : f =ᶠ[nhds y] g) : iterPartial l f =ᶠ[nhds y] iterPartial l g := by
  induction l with
  | nil => simpa [iterPartial] using h
  | cons i l ih =>
    have h2 := ih.fderiv (𝕜 := ℝ)
    filter_upwards [h2] with x hx
    simp only [iterPartial, hx]

theorem iterPartial_const {d : ℕ} (l : List (Fin d)) (c : ℝ) (y : Fin d → ℝ) :
    iterPartial l (fun _ => c) y = if l = [] then c else 0 := by
  induction l generalizing y with
  | nil => simp [iterPartial]
  | cons i l ih =>
    simp only [iterPartial, reduceCtorEq, if_false]
    have : iterPartial l (fun _ : Fin d → ℝ => c) = fun _ => (if l = [] then c else 0) := by
      funext z; exact ih z
    rw [this]; simp

theorem oracle_flat {d : ℕ} (k : ℕ∞) (V : (Fin d → ℝ) → ℝ)
    (Ω : Set (Torus d)) (κ : ℝ) (hΩ : IsClosed Ω) (hκ : 0 < κ)
    (hflat : ∀ x : Fin d → ℝ, toTorus x ∉ Ω → Real.exp (- V x) / partitionFn V = κ)
    (q : Torus d) (hq : q ∉ Ω) : oracle k V q = nullAnswer d κ := by
  have hcont : Continuous (toTorus (d := d)) := by
    unfold toTorus; fun_prop
  have hopen : IsOpen {y : Fin d → ℝ | toTorus y ∉ Ω} := hΩ.isOpen_compl.preimage hcont
  have hmem : torusRep q ∈ {y : Fin d → ℝ | toTorus y ∉ Ω} := by
    simp only [Set.mem_setOf_eq, toTorus_torusRep]; exact hq
  have hev : (fun y => - V y - Real.log (partitionFn V)) =ᶠ[nhds (torusRep q)]
      (fun _ => Real.log κ) := by
    filter_upwards [hopen.mem_nhds hmem] with y hy
    have h1 := hflat y hy
    have hZ : partitionFn V ≠ 0 := by
      intro h0; rw [h0, div_zero] at h1; linarith
    rw [← h1, Real.log_div (Real.exp_pos _).ne' hZ, Real.log_exp]
  funext j idx
  simp only [oracle, nullAnswer]
  have hk : ((j : ℕ) : ℕ∞) ≤ k ∨ ¬ ((j : ℕ) : ℕ∞) ≤ k := em _
  rw [(iterPartial_congr (List.ofFn idx) hev).eq_of_nhds, iterPartial_const]
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj; simp
  · have hne : List.ofFn idx ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    simp [hne, hj.ne']

theorem run_null {d : ℕ} (A : SamplingAlg d) (k : ℕ∞) (V : (Fin d → ℝ) → ℝ)
    (Ω : Set (Torus d)) (κ : ℝ) (hΩ : IsClosed Ω) (hκ : 0 < κ)
    (hflat : ∀ x : Fin d → ℝ, toTorus x ∉ Ω → Real.exp (- V x) / partitionFn V = κ)
    (ω : A.Ω) (n : ℕ) (hn : ∀ m < n, A.Q m ω (fun _ => nullAnswer d κ) ∉ Ω) :
    runAnswers A k V ω n = fun _ => nullAnswer d κ := by
  induction n with
  | zero => funext i; exact i.elim0
  | succ n ih =>
    have ih' := ih (fun m hm => hn m (by omega))
    rw [runAnswers, ih', oracle_flat k V Ω κ hΩ hκ hflat _ (hn n (by omega))]
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp
    · simp

end GevreyGibbsSep.LB1

open GevreyGibbsSep in
theorem solution {d : ℕ} (A : SamplingAlg d) (k : ℕ∞) (V : (Fin d → ℝ) → ℝ)
    (Ω : Set (Torus d)) (κ : ℝ) (hΩ : IsClosed Ω) (hκ : 0 < κ)
    (hflat : ∀ x : Fin d → ℝ, toTorus x ∉ Ω → Real.exp (- V x) / partitionFn V = κ)
    (ω : A.Ω) (n : ℕ) (hn : ∀ m < n, A.Q m ω (fun _ => nullAnswer d κ) ∉ Ω) :
    A.Q n ω (runAnswers A k V ω n) = A.Q n ω (fun _ => nullAnswer d κ) ∧
    A.Ψ n ω (runAnswers A k V ω n) = A.Ψ n ω (fun _ => nullAnswer d κ) := by
  rw [GevreyGibbsSep.LB1.run_null A k V Ω κ hΩ hκ hflat ω n hn]
  exact ⟨rfl, rfl⟩
