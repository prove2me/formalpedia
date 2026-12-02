-- Prove2me | solution 1 for DeGiorgi.dirichletProblem_wellPosed_of_divergenceData
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:10:55.808191+00:00
-- url     : https://prove2.me/submissions/a1afa2b0-2706-4348-bd73-123db1ee428c

import Definitions.hex_67.hex_64.Def_DeGiorgi_WeakFormulation_CoefficientOperator
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Operator.Extend
import Definitions.hex_03.hex_a7.Def_DeGiorgi_WeakFormulation_ExistenceTheory
import Theorems.hex_7f.hex_8d.Thm_P2M_DeGiorgi_dirichletProblem_exists_of_divergenceData__4bd64eb41f47
import Theorems.hex_07.hex_4f.Thm_DeGiorgi_dirichletProblem_unique_of_divergenceData

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E}
    (hd : 2 ≤ d)
    (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (A : EllipticCoeff d Ω)
    {u₀ : E → ℝ} (hu₀ : MemW1p 2 u₀ Ω)
    {F : E → E} (hF : MemLp F 2 (volume.restrict Ω)) :
    ∃ u : E → ℝ,
      IsDirichletWeakSolutionOfDivergenceData A u₀ F u ∧
      ∀ v : E → ℝ, IsDirichletWeakSolutionOfDivergenceData A u₀ F v →
        u =ᵐ[volume.restrict Ω] v := by
  obtain ⟨u, hu⟩ := dirichletProblem_exists_of_divergenceData' hd hΩ hΩ_bdd A hu₀ hF
  refine ⟨u, hu, ?_⟩
  intro v hv
  exact dirichletProblem_unique_of_divergenceData hd hΩ hΩ_bdd A hu₀ hF hu hv
end DeGiorgi
