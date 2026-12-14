-- Prove2me | solution 1 for NoLowDegTest.lemma_5_6
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T05:53:20.960714+00:00
-- url     : https://prove2.me/submissions/e5d2034e-689a-4cbd-88f0-430c02f666e2

import Mathlib
import Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller

set_option autoImplicit false

open Matrix ComplexOrder

open NoLowDegTest

theorem solution {m q : ℕ} [Fact q.Prime] (d : ℕ) (A : Set (Fin m → ZMod q))
    (x : Fin m → ZMod q) :
    x ∈ clD m q d A ↔ evalE m q d x ∈ Submodule.span (ZMod q) (evalE m q d '' A) := by
  have hker : vanIdeal m q d A =
      (Submodule.span (ZMod q) (evalE m q d '' A)).dualCoannihilator := by
    ext f
    simp only [vanIdeal, LinearMap.mem_ker, Submodule.mem_dualCoannihilator]
    constructor
    · intro h φ hφ
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
      · rintro _ ⟨a, ha, rfl⟩
        have := congrFun (congrArg (fun g => (g : A → ZMod q)) h) ⟨a, ha⟩
        simpa [punc] using this
      · simp
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro c x _ hx; simp [hx]
    · intro h
      funext a
      exact h _ (Submodule.subset_span ⟨a, a.2, rfl⟩)
  have hdd := Subspace.dualCoannihilator_dualAnnihilator_eq
    (W := Submodule.span (ZMod q) (evalE m q d '' A))
  conv_rhs => rw [← hdd]
  rw [Submodule.mem_dualAnnihilator, clD, Set.mem_ofPred_eq, hker]
  rfl

