-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.gatedLowerHingeGeometry
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T21:53:59.684262+00:00
-- url     : https://prove2.me/submissions/cac4958c-3512-47f2-9538-10b6a7621628

import Theorems.hex_fd.hex_c1.Thm_Kyprianou_Ch09_McKean_strictPassageRunningInfimumGeometry
import Mathlib.Analysis.SpecialFunctions.Exp
import Theorems.hex_5f.hex_53.Thm_Kyprianou_Ch09_McKean_splitRunningInfimumAtPotentialStop

open Filter Set
open scoped NNReal Topology
set_option autoImplicit false

/-- The actual lower running-infimum payoff dominates its restarted
version at every prior time. It is exactly the restarted payoff at
every time no later than the barrier strategy. -/
private theorem privateLowerHingeRestart (f : ℝ≥0 → ℝ) (z : ℝ) (t : ℝ≥0) (T : WithTop ℝ≥0)
    (hT : 0 < T) (ht : (t : WithTop ℝ≥0) ≤ T)
    (hf : ∀ u, ContinuousWithinAt f (Ici u) u)
    (hB : BddBelow (f '' {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ T})) :
    let I := sInf (f '' {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ T})
    let I' := f t + sInf ((fun u : ℝ≥0 => f (t+u) - f t) ''
      {u : ℝ≥0 | (u : WithTop ℝ≥0) ≤ T - (t : WithTop ℝ≥0)})
    let τ := sInf {r : WithTop ℝ≥0 | ∃ u : ℝ≥0, 0 < u ∧ f u < z ∧ r = (u : WithTop ℝ≥0)}
    let g := fun a : ℝ => max (Real.exp z - Real.exp a) 0
    g I' ≤ g I ∧ ((t : WithTop ℝ≥0) ≤ τ → g I' = g I) := by
  intro I I' τ g
  obtain ⟨hInf,_,hTruncated⟩ :=
    Kyprianou.Ch09.McKean.splitRunningInfimumAtPotentialStop f t T ht hB
  have hPrior := (Kyprianou.Ch09.McKean.strictPassageRunningInfimumGeometry
    f z T hT hf hB).2.2.2
  have hTr (y : ℝ) : g y = g (min z y) := by
    by_cases hy : y ≤ z
    · rw [min_eq_right hy]
    · have hz : z ≤ y := (lt_of_not_ge hy).le
      rw [min_eq_left hz]
      change max (Real.exp z - Real.exp y) 0 = max (Real.exp z - Real.exp z) 0
      rw [max_eq_right (sub_nonpos.mpr (Real.exp_le_exp.mpr hz)), sub_self, max_self]
  refine ⟨max_le_max (sub_le_sub_left (Real.exp_le_exp.mpr hInf) _) le_rfl, ?_⟩
  intro hτ
  have hBefore (s : ℝ≥0) (hs : s < t) : z ≤ f s :=
    hPrior s ((WithTop.coe_lt_coe.mpr hs).trans_le hτ)
  have hEq : min z I = min z I' := hTruncated z hBefore
  calc
    g I' = g (min z I') := hTr I'
    _ = g (min z I) := congrArg g hEq.symm
    _ = g I := (hTr I).symm

/-- Before first strict lower crossing, the original infimum hinge is
the residual hinge if a possible stop survives the horizon. If the
horizon expires first, the original hinge is zero (apart from a
finite stop/horizon equality). -/
theorem solution (f : ℝ≥0 → ℝ) (z : ℝ) (S T : WithTop ℝ≥0)
    (hT : 0 < T) (hf : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hBelow : BddBelow (f '' {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ T})) :
    let t := S.untopD (0 : ℝ≥0)
    let I := sInf (f '' {u : ℝ≥0 | (u : WithTop ℝ≥0) ≤ T})
    let I' := f t + sInf ((fun u : ℝ≥0 => f (t+u)-f t) ''
      {u : ℝ≥0 | (u : WithTop ℝ≥0) ≤ T-(t : WithTop ℝ≥0)})
    let τ := sInf {r : WithTop ℝ≥0 | ∃ u : ℝ≥0, 0 < u ∧ f u < z ∧ r = (u : WithTop ℝ≥0)}
    let g := fun y : ℝ => max (Real.exp z-Real.exp y) 0
    let V := if S < T then g I' else 0
    V ≤ g I ∧ (S ≤ τ → (S = ⊤ ∨ S ≠ T) → V = g I) := by
  intro t I I' τ g V
  by_cases hS : S < T
  · have hFin : S ≠ ⊤ := ne_of_lt (hS.trans_le le_top)
    have heq : (t : WithTop ℝ≥0) = S := by
      dsimp only [t]
      lift S to ℝ≥0 using hFin with u
      rw [WithTop.untopD_coe]
    have ht : (t : WithTop ℝ≥0) ≤ T := by rw [heq]; exact hS.le
    obtain ⟨hUp,hEq⟩ := privateLowerHingeRestart f z t T hT ht hf hBelow
    refine ⟨?_,fun h _ => ?_⟩
    · simpa only [V, if_pos hS] using hUp
    · simpa only [V, if_pos hS] using hEq (show (t : WithTop ℝ≥0) ≤ τ by rw [heq]; exact h)
  · refine ⟨?_,?_⟩
    · simpa only [V, if_neg hS] using (le_max_right (Real.exp z-Real.exp I) (0 : ℝ))
    · intro hPre hNoTie
      have hGeom := (Kyprianou.Ch09.McKean.strictPassageRunningInfimumGeometry f z T hT hf hBelow).2.1
      have hz : z ≤ I := by
        by_contra! hInf
        obtain ⟨hFin,hτT⟩ := hGeom hInf
        rcases hNoTie with hTop | hNe
        · exact hFin (top_le_iff.mp (hTop ▸ hPre))
        · exact hNe (le_antisymm (hPre.trans hτT) (le_of_not_gt hS))
      change (if S < T then g I' else 0) = max (Real.exp z-Real.exp I) 0
      rw [if_neg hS, max_eq_right (sub_nonpos.mpr (Real.exp_le_exp.mpr hz))]
