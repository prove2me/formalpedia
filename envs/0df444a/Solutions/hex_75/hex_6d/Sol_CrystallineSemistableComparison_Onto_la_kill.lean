-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.la_kill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:54:41.486559+00:00
-- url     : https://prove2.me/submissions/05184231-9654-4299-89d7-2024529e3c12

import Mathlib
import Definitions.hex_8e.hex_3b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_SumCoordBasisDual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution {K V U W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (g : U →ₗ[K] W) (Θ : Module.Dual K V) (h : ∀ C u, f C = g u → Θ C = 0) : ∃ φ : Module.Dual K W, φ ∘ₗ f = Θ ∧ φ ∘ₗ g = 0 := by
  let F : (V × U) →ₗ[K] W := f.coprod (-g)
  let Θ' : Module.Dual K (V × U) := Θ ∘ₗ LinearMap.fst K V U
  have hmem : Θ' ∈ (LinearMap.ker F).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    rintro ⟨C, u⟩ hx
    rw [LinearMap.mem_ker] at hx
    have hx' : f C + -g u = 0 := by simpa [F] using hx
    have hfg : f C = g u := by
      rw [← sub_eq_add_neg] at hx'
      exact sub_eq_zero.mp hx'
    simpa [Θ'] using h C u hfg
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hmem
  obtain ⟨φ, hφ⟩ := hmem
  refine ⟨φ, ?_, ?_⟩
  · ext C
    have := congrArg (fun ψ : Module.Dual K (V × U) => ψ (C, 0)) hφ
    simpa [F, Θ', LinearMap.dualMap_apply] using this
  · ext u
    have := congrArg (fun ψ : Module.Dual K (V × U) => ψ (0, u)) hφ
    simpa [F, Θ', LinearMap.dualMap_apply] using this
end CrystallineSemistableComparison.Onto
