-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Box.eval_adm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:54:20.938703+00:00
-- url     : https://prove2.me/submissions/231531bd-40a4-4e12-9f08-d2137cea322d

import Mathlib
import Definitions.hex_93.hex_b2.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinA
import Definitions.hex_17.hex_fa.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Box
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl.Dense
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {ψ : AddChar (AF F) ℂ}
theorem solution (z : κ → AF F) : (LinearMap.proj z : ((κ → AF F) → ℂ) →ₗ[ℂ] ℂ) ∈ (adeleClass F).adm κ := by
  exact fun g _ =>
  ⟨g (fn z) • (BoundedContinuousFunction.evalCLM ℂ (nf z) ∘L SchwartzMap.toBoundedContinuousFunctionCLM ℂ _ ℂ),
    fun _ => mul_comm _ _⟩
