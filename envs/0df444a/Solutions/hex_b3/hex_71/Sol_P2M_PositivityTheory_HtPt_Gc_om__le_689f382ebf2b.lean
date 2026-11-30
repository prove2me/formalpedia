-- Prove2me | solution 1 for P2M_PositivityTheory_HtPt_Gc_om__le_689f382ebf2b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:03:09.788335+00:00
-- url     : https://prove2.me/submissions/fef9c770-e5ce-4862-b3bd-bac2649e7973

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_71.hex_9d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GcIncl
import Definitions.hex_de.hex_bf.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GcDescend
import Definitions.hex_e1.hex_b0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GcBase
import Definitions.hex_ed.hex_ec.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GcChart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gc
variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {p R N : ℕ}
  {Ω : Type} [AddCommGroup Ω] [Module K Ω] [Module A Ω] [IsScalarTower A K Ω]
  (D : HTChart A K c p R N Ω)
namespace PositivityTheory.HtPt.Gc
theorem _root_.solution : D.om' ≤ D.om := by
  refine sup_le (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨x, rfl⟩
    exact D.h_mem x
  · rintro _ ⟨x, hx, rfl⟩
    exact D.om.smul_mem _ hx
end PositivityTheory.HtPt.Gc
