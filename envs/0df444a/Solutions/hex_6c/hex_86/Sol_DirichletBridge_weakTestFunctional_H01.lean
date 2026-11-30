-- Prove2me | solution 1 for DirichletBridge.weakTestFunctional_H01
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:28:58.818228+00:00
-- url     : https://prove2.me/submissions/6d1049d6-f6e5-4c50-9899-e2f6deeca7d2

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_9a.hex_3a.Thm_DirichletBridge_weakTestFunctional_coreJet

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (i : Fin 2)
    (φ : SmoothCore Set.univ) (u : H01 Ω) :
    weakTestFunctional i φ (u : JetL2) = 0 := by
  have hcore : (coreJet Ω).range ≤ (weakTestFunctional i φ).ker := by
    rintro x ⟨w, rfl⟩
    exact weakTestFunctional_coreJet Ω i φ w
  exact (coreJet Ω).range.topologicalClosure_minimal hcore
    (weakTestFunctional i φ).isClosed_ker u.property
end DirichletBridge
