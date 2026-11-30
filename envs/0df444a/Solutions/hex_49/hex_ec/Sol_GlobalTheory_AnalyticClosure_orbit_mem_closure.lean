-- Prove2me | solution 1 for GlobalTheory.AnalyticClosure.orbit_mem_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:39:34.992619+00:00
-- url     : https://prove2.me/submissions/c371a910-df1b-4aca-a2a0-3f43049b1348

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_7b.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_HeckeCharacterParameters
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_ad.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfFactorialBound
import Definitions.hex_5d.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSubrepClosureAnalyticVectors
import Theorems.hex_f0.hex_f5.Thm_GlobalTheory_AnalyticClosure_inner_orbit_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.MatrixMinorProducts MeasureTheory
open Formalism.MainNotions.SchurIrreducible (IrrU IrrGK IsHCMod)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.AnalyticClosure
open GlobalTheory.FockTensor
variable {p q : ℕ} {T : GrpData p q}
namespace GlobalTheory.AnalyticClosure
theorem _root_.solution (πU : URep T) {V : Type} [AddCommGroup V] [Module ℂ V]
    (A : Module.End ℂ V) (E : V →ₗ[ℂ] πU.H) {Y : Mat p q} (hY : Y ∈ upq p q)
    (hd : ∀ x, HasDerivAt (fun t : ℝ => πU.π (T.expt (t • Y)) (E x)) (E (A x)) 0)
    (hb : ∀ y, ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧
      ∀ k : ℕ, ‖E ((A ^ k) y)‖ ≤ C * ρ ^ k * (k.factorial : ℝ))
    (t : ℝ) (x : πU.H) (hx : x ∈ (LinearMap.range E).topologicalClosure) :
    πU.π (T.expt (t • Y)) x ∈ (LinearMap.range E).topologicalClosure := by
  have h0 : ∀ y, πU.π (T.expt (t • Y)) (E y) ∈ (LinearMap.range E).topologicalClosure := by
    intro y
    obtain ⟨C, ρ, hC, hρ, h⟩ := hb y
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro w hw
    refine inner_orbit_eq_zero πU A E hY hd y hC hρ h w (fun v => ?_) t
    exact (Submodule.mem_orthogonal' _ _).1 hw _ (LinearMap.mem_range_self _ v)
  have hcl : IsClosed ((πU.π (T.expt (t • Y))) ⁻¹'
      ((LinearMap.range E).topologicalClosure : Set πU.H)) :=
    (Submodule.isClosed_topologicalClosure _).preimage (ContinuousLinearMap.continuous _)
  have hsub : ((LinearMap.range E : Submodule ℂ πU.H) : Set πU.H) ⊆
      (πU.π (T.expt (t • Y))) ⁻¹' ((LinearMap.range E).topologicalClosure : Set πU.H) := by
    rintro _ ⟨y, rfl⟩
    exact h0 y
  exact closure_minimal hsub hcl hx
end GlobalTheory.AnalyticClosure
