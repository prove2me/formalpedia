-- Prove2me | solution 1 for FoundationsML.ModelSelection.monomial_feature_linear_functions_dense_compact
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:09:42.304742+00:00
-- url     : https://prove2.me/submissions/7929af18-77a4-4314-ab16-6308e1775c1b

import Mathlib

open Set

theorem solution (d : ℕ) (K : Set (Fin d → ℝ)) (hK : IsCompact K) (f : (Fin d → ℝ) → ℝ)
    (hf : ContinuousOn f K) (ε : ℝ) (hε : 0 < ε) :
    ∃ (S : Finset (Fin d →₀ ℕ)) (w : (Fin d →₀ ℕ) → ℝ),
      ∀ x ∈ K, |f x - ∑ s ∈ S, w s * ∏ i, x i ^ s i| < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let c : Fin d → C(K, ℝ) := fun i => ⟨fun x => (x : Fin d → ℝ) i, (continuous_apply i).comp continuous_subtype_val⟩
  let A : Subalgebra ℝ C(K, ℝ) := (MvPolynomial.aeval c).range
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hne : (x : Fin d → ℝ) ≠ y := Subtype.coe_ne_coe.mpr hxy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨c i, ⟨c i, (AlgHom.mem_range _).mpr ⟨MvPolynomial.X i, by simp⟩, rfl⟩, hi⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints A hsep
    (K.domRestrict f) hf.domRestrict ε hε
  obtain ⟨p, hp⟩ := (AlgHom.mem_range _).mp g.2
  have heval : ∀ (q : MvPolynomial (Fin d) ℝ) (x : K),
      (MvPolynomial.aeval c q) x = MvPolynomial.eval (x : Fin d → ℝ) q := by
    intro q x
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, c]
  refine ⟨p.support, fun s => p.coeff s, fun x hx => ?_⟩
  have h1 := hg ⟨x, hx⟩
  rw [← hp, heval, MvPolynomial.eval_eq', Real.norm_eq_abs] at h1
  rw [abs_sub_comm]
  exact h1
