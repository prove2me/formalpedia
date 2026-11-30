-- Prove2me | solution 1 for Formalism.IndefR.AutomorphicEvaluation.place_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:27:14.273468+00:00
-- url     : https://prove2.me/submissions/a67d86e8-c1c8-4e0a-adb5-23f1dd68841e

import Definitions.hex_e9.hex_8d.Def_Formalism_LocalToGlobal_IndefiniteReal_AutomorphicEvaluation
import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Definitions.hex_51.hex_d3.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfVec
import Theorems.hex_5e.hex_d6.Thm_Formalism_IndefR_SchurOrthogonalityAlt_sm_stable
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.SchurOrthogonalityAlt
open scoped TensorProduct ContDiff InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.AutomorphicEvaluation
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
variable (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
variable {θ}
open Classical
namespace Formalism.IndefR.AutomorphicEvaluation
theorem _root_.solution {M : DSModel V S} (hS : SobOrbitDense M) {T : MMap M} (hT : EqCont θ M T) (τ : D.what₂.Tau)
    (v : M.Vec) (hv : (v τ : M.H τ) ≠ 0) (h0 : T v = 0) (w : M.sm τ) : T (Function.update v τ w) = 0 := by
  funext x
  obtain ⟨ℓ, hℓ, e⟩ := hT.cont τ v x
  have horb : ∀ g : Gt V τ, ℓ (M.rep τ (gm g) (v τ : M.H τ)) = 0 := by
    intro g
    have hm : M.rep τ (gm g) (v τ : M.H τ) ∈ M.sm τ := sm_stable M τ g (v τ).2
    have e1 := e ⟨M.rep τ (gm g) (v τ : M.H τ), hm⟩
    rw [hT.equiv τ (gm g) (gm_mem g) v ⟨M.rep τ (gm g) (v τ : M.H τ), hm⟩ rfl, h0] at e1
    exact e1
  have := hS τ (v τ : M.H τ) (v τ).2 hv ℓ hℓ horb (w : M.H τ) w.2
  rw [← e w, this]
  rfl
end Formalism.IndefR.AutomorphicEvaluation
