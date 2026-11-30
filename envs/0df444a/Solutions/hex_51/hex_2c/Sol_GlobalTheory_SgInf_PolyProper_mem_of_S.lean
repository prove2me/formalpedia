-- Prove2me | solution 1 for GlobalTheory.SgInf.PolyProper.mem_of_S
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:36:59.188392+00:00
-- url     : https://prove2.me/submissions/5042d075-2ec2-40af-a855-33eda4b83edc

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_86.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelRegionNormBoundStatement
import Definitions.hex_32.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsometryOpNormBoundedByTwoFramesStatement
import Definitions.hex_32.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselZhatInvAndRegularIffStatement
import Definitions.hex_0d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelUnitaryGroupOpNormPropertiesStatement
import Definitions.hex_8a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRegularDoubleCosetPolynomialProperness
import Theorems.hex_60.hex_ca.Thm_GlobalTheory_SgInf_PolyProper_mul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.PolyProper
variable {k r : ℕ}
namespace GlobalTheory.SgInf.PolyProper
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} {s : Mat k r} (hs : s ∈ Sset k r z) : s ∈ GG k r := by
  obtain ⟨h, hh, m, hm, rfl⟩ := hs
  exact mul_mem hh.1 hm.1
end GlobalTheory.SgInf.PolyProper
