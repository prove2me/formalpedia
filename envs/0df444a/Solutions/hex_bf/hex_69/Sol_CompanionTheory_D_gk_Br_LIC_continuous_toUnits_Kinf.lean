-- Prove2me | solution 1 for CompanionTheory.D.gk.Br.LIC.continuous_toUnits_Kinf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:56:58.119465+00:00
-- url     : https://prove2.me/submissions/28a67129-8486-46e5-8e8d-d2422e20638f

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_6b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompactSpaceMaximalCompactUnitaryInfinite
import Definitions.hex_ce.hex_21.Def_Development_WeilBound_HeckeVectors_SmoothVectors_ContinuousUnits_LocInCompT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix
open GlobalTheory.CuspRep
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.Br CompanionTheory.D.gk.Br.LIC
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
omit [NumberField E]
namespace CompanionTheory.D.gk.Br.LIC
theorem _root_.solution : Continuous fun k : Kinf E a => (Unitary.toUnits k : GL (Fin a) (Cinf E)) :=
  Units.continuous_iff.2 ⟨continuous_subtype_val, continuous_subtype_val.star⟩
end CompanionTheory.D.gk.Br.LIC
