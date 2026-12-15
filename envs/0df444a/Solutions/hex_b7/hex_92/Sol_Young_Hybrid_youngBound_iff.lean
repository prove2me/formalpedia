-- Prove2me | solution 1 for Young.Hybrid.youngBound_iff
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:44:57.061808+00:00
-- url     : https://prove2.me/submissions/799eabc3-74fb-45f2-aba3-0c8bd0fb1450

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_26.hex_37.Thm_Young_Hybrid_continuous_lamK
import Theorems.hex_e4.hex_3a.Thm_Young_Hybrid_dyadic_subset
import Mathlib

/-!
# Duality for Young's quadratic form

`Δ(Q, k, T, N)` is also the norm of the dual form (Young's (1.4)):
`∑_{(a,b)} |∑_{q,χ,θ} ∫ β_{q,χ,θ}(t) λ_{χθ,t}(a,b) dt|² ≤ Δ ∑_{q,χ,θ} ∫ |β_{q,χ,θ}|²`.
We take `β` continuous in `t`, which is enough for both directions
(`dualBound_of_youngBound`, `youngBound_of_dualBound`).
-/

open Finset MeasureTheory

namespace Young.Hybrid



section fam

variable {Qs : Finset ℕ} {k : ℕ}















theorem integral_fam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure ℝ}
    (f : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ → E)
    (hf : ∀ q χ θ, Integrable (f q χ θ) μ) :
    ∫ t, fam Qs k (fun q χ θ ↦ f q χ θ t) ∂μ = fam Qs k (fun q χ θ ↦ ∫ t, f q χ θ t ∂μ) := by
  classical
  unfold fam
  rw [integral_finsetSum _ fun q _ ↦ integrable_finsetSum _ fun χ _ ↦
    integrable_finsetSum _ fun θ _ ↦ hf q χ θ]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [integral_finsetSum _ fun χ _ ↦ integrable_finsetSum _ fun θ _ ↦ hf q χ θ]
  refine sum_congr rfl fun χ _ ↦ ?_
  rw [integral_finsetSum _ fun θ _ ↦ hf q χ θ]



end fam

theorem integrableOn_dyadic' {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f)
    (T : ℝ) : IntegrableOn f (dyadic T) :=
  hf.integrableOn_Icc.mono_set (dyadic_subset T)









variable {k : ℕ}



theorem continuous_primalSum (N : ℝ) (α : ℕ × ℕ → ℂ) {Λ : Kern k}
    (hΛ : ∀ q χ θ x, Continuous fun t ↦ Λ q χ θ t x) (q : ℕ) (χ : DirichletCharacter ℂ q)
    (θ : DirichletCharacter ℂ k) : Continuous (primalSum N α Λ q χ θ) := by
  unfold primalSum
  exact continuous_finsetSum _ fun x _ ↦ continuous_const.mul (hΛ q χ θ x)







theorem youngSum_eq_genSum (Θ : ThetaSel) (Q : ℝ) (k : ℕ) (T N : ℝ) (α : ℕ × ℕ → ℂ) :
    youngSum Θ Q k T N α = genSum (moduli Q k) k T N (lamK Θ k) α := by
  unfold genSum
  rw [← integral_fam (μ := volume.restrict (dyadic T))
    (fun q χ θ t ↦ ‖primalSum N α (lamK Θ k) q χ θ t‖ ^ 2)
    fun q χ θ ↦ integrableOn_dyadic'
      (show Continuous fun t ↦ ‖primalSum N α (lamK Θ k) q χ θ t‖ ^ 2 from
        (continuous_primalSum N α (continuous_lamK Θ k) q χ θ).norm.pow 2) T]
  rfl



















variable {Qs : Finset ℕ} {T N D : ℝ} {Λ : Kern k}





end Young.Hybrid



open Finset MeasureTheory
open Young
open Young.Hybrid
variable {k : ℕ}

theorem solution {Θ : ThetaSel} {Q : ℝ} {T N D : ℝ} :
    YoungBound Θ Q k T N D ↔ GenBound (moduli Q k) k T N (lamK Θ k) D := by
  unfold YoungBound GenBound
  simp only [youngSum_eq_genSum]
