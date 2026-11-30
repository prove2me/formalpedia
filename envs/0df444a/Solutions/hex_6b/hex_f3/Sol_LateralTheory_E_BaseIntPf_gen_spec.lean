-- Prove2me | solution 1 for LateralTheory.E.BaseIntPf.gen_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:33:58.027651+00:00
-- url     : https://prove2.me/submissions/ec658aac-2e85-4dd8-9617-9c7f0cb20a9d

import Definitions.hex_ed.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_AlgebraicIntegralClosure
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqClosedPointOfNotMemRange
import Definitions.hex_77.hex_26.Def_Development_EtaleCohomology_EtaleSheaves_BaseIntPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Topology
open LateralTheory LateralTheory.E LateralTheory.E.BaseIntPf
namespace LateralTheory.E.BaseIntPf
theorem _root_.solution {Z S : Scheme.{0}} [IrreducibleSpace Z] [IrreducibleSpace S] (c : Z ⟶ S) [IsDominant c] (x : S) :
    c.base (genericPoint Z) ⤳ x := by
  rw [specializes_iff_mem_closure]
  have h1 : Set.range c.base ⊆ closure {c.base (genericPoint Z)} := by
    rintro _ ⟨z, rfl⟩
    exact specializes_iff_mem_closure.mp (((genericPoint_spec Z).specializes (Set.mem_univ z)).map c.continuous)
  have h2 := closure_minimal h1 isClosed_closure
  rw [c.denseRange.closure_range] at h2
  exact h2 (Set.mem_univ x)
end LateralTheory.E.BaseIntPf
