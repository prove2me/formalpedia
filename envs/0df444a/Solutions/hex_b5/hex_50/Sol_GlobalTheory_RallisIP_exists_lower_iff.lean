-- Prove2me | solution 1 for GlobalTheory.RallisIP.exists_lower_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:14:15.085606+00:00
-- url     : https://prove2.me/submissions/a16e2392-d7e8-4fee-b0bf-766803337856

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_03.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfAutomorphicEmbedding
import Definitions.hex_52.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EisValueAtIffEisPoleLE
import Definitions.hex_20.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfIsotropicSignature
import Definitions.hex_30.hex_4b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SphericalZero
import Definitions.hex_7e.hex_7d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LowerLiftsZeroOfWittIdxEqZero
import Theorems.hex_fd.hex_e0.Thm_GlobalTheory_RallisIP_wittIdx_eq_wittIndex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Eis GlobalTheory.Cusp
open GlobalTheory.Mem.Th (InfF CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RallisIP
variable {D : D7} {A B : HSp D}
namespace GlobalTheory.RallisIP
theorem _root_.solution {i : ℕ} : (∃ B' : HSp D, IsWittLower B B' i ∧ B'.SigOK) ↔ i ≤ Formalism.MainNotions.SchurIrreducible.wittIdx B := by
  rw [wittIdx_eq_wittIndex]; exact exists_isWittLower_iff
end GlobalTheory.RallisIP
