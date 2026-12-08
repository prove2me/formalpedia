-- Prove2me | solution 1 for FactoredSpaceModels.strong_completeness_of_isOpen
-- status  : ACCEPTED   (prove)
-- author  : @holgerdell
-- created : 2026-12-08T15:15:58.508084+00:00
-- url     : https://prove2.me/submissions/0d2eb656-8fc0-4b84-8913-1f84ea456502

import Theorems.hex_59.hex_37.Thm_FactoredSpaceModels_local_to_global
import Theorems.hex_da.hex_06.Thm_FactoredSpaceModels_soundness_completeness

open FactoredSpaceModels

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {Ω : FactoredSpaceModels.FactoredSpace I}
variable [∀ i, Fintype (Ω.Factor i)]

theorem solution {α β γ : Type*}
    (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ)
    (h : ∃ S : Set (FactorizingDistribution (Ω := Ω)), S.Nonempty ∧ IsOpen S ∧
      ∀ P ∈ S, CondIndep P.pmf X Y Z) : StructIndep X Y Z := by
  obtain ⟨S, ⟨Q, hQ⟩, hS, hCI⟩ := h
  obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp hS
  have hOpen : IsOpen (WithLp.ofLp ⁻¹' U : Set (WithLp 2 (Ω → ℝ))) :=
    hU.preimage (PiLp.continuous_ofLp _ _)
  have hCenter : WithLp.toLp 2 Q.coordinates ∈ WithLp.ofLp ⁻¹' U := hQ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hOpen _ hCenter
  apply (soundness_completeness X Y Z).mpr
  intro P hP
  apply local_to_global X Y Z Q ε hε _ ⟨P, hP⟩
  intro R hR
  apply hCI R
  have hMem : WithLp.toLp 2 R.coordinates ∈ Metric.ball (WithLp.toLp 2 Q.coordinates) ε :=
    Metric.mem_ball.mpr (by rw [dist_comm]; exact hR)
  exact hball hMem
