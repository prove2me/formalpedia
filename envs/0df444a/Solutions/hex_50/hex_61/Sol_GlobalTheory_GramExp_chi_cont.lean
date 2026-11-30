-- Prove2me | solution 1 for GlobalTheory.GramExp.chi_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:11:24.624493+00:00
-- url     : https://prove2.me/submissions/74545a67-f159-4ada-8658-f4c39ce680da

import Mathlib
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NCoords
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_e5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetImageBall
import Theorems.hex_c8.hex_7f.Thm_GlobalTheory_GramExp_exp_cont
import Theorems.hex_db.hex_0d.Thm_GlobalTheory_GramExp_Ym_cont
import Theorems.hex_21.hex_ed.Thm_GlobalTheory_GramExp_xu_cont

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
theorem _root_.solution {a : ℕ} (d : Fin a → ℂ) (m : ℕ) : Continuous (chi d m) := by
  have : Continuous fun p : MP a m × HCo a => NormedSpace.exp (Ym d m p.1) * E0 a m * xu d p.2 :=
    ((exp_cont.comp ((Ym_cont d m).comp continuous_fst)).matrix_mul continuous_const).matrix_mul
      ((xu_cont d).comp continuous_snd)
  exact this
end GlobalTheory.GramExp
