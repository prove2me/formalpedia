-- Prove2me | solution 1 for GlobalTheory.GramExp.tau_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:09:00.463228+00:00
-- url     : https://prove2.me/submissions/6324f887-958e-44db-b4b1-070f21f3fdb0

import Mathlib
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NCoords
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_e5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetImageBall
import Theorems.hex_21.hex_ed.Thm_GlobalTheory_GramExp_xu_cont
import Theorems.hex_36.hex_32.Thm_GlobalTheory_GramExp_coOf_cont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SnMass
open scoped ENNReal
open GlobalTheory GlobalTheory.GramExp
namespace GlobalTheory.GramExp
theorem _root_.solution {a : ℕ} (d : Fin a → ℂ) : Continuous (tau d) :=
  coOf_cont.comp (((xu_cont d).matrix_conjTranspose.matrix_mul continuous_const).matrix_mul (xu_cont d))
end GlobalTheory.GramExp
