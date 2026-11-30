-- Prove2me | solution 1 for P2M_GlobalTheory_BesselMove_mul_mem__49174b7e6baf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:20:56.269642+00:00
-- url     : https://prove2.me/submissions/aeaacde1-0aa0-4006-8d0c-e46561702020

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmoothMapsClosure
import Definitions.hex_8f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UnitaryGroupMatGroupUnimodular
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_aa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TorusNormaliserBessel
import Theorems.hex_c7.hex_96.Thm_PI_UnitaryGroupMassFormula_CapelliEig_unitary_Hecke_group


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.BesselMove
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace GlobalTheory.BesselMove
theorem _root_.solution {g h : MM k r} (hg : g ∈ GG k r) (hh : h ∈ GG k r) : g * h ∈ GG k r :=
  (PI.UnitaryGroupMassFormula.CapelliEig.unitary_Hecke_group k r g hg).2.2 h hh
end GlobalTheory.BesselMove
