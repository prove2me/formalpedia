-- Prove2me | solution 1 for GlobalTheory.Dec.PsiEig.LocAn.eword
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:27:22.762266+00:00
-- url     : https://prove2.me/submissions/61f97ff8-6b61-4174-b236-4899e6d7651c

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_bd.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhiCentreEigenfunctionDiscreteSeriesStatement
import Definitions.hex_38.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiRestrictionHolomorphicNearOneStatement
import Definitions.hex_55.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesRealAnalyticStatement
import Definitions.hex_b4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesCentreEigenfunctionsDiscreteSeries
import Theorems.hex_d6.hex_7c.Thm_GlobalTheory_Dec_PsiEig_LocAn_rd
import Theorems.hex_2e.hex_8a.Thm_GlobalTheory_Dec_PsiEig_LocAn_add
import Theorems.hex_74.hex_de.Thm_GlobalTheory_Dec_PsiEig_LocAn_const_mul
import Theorems.hex_0c.hex_4f.Thm_Formalism_REAL_complex_parts_mem_lie_algebra_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.PsiEig
variable {n : ℕ}
local notation "Mt" => Matrix (Fin n) (Fin n) ℂ
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.Dec.PsiEig
namespace LocAn
theorem _root_.solution {ε : Fin n → Bool} {f : Mt → ℂ} (h : LocAn ε f) (w : List (Fin n × Fin n)) :
    LocAn ε (Eword ε w f) := by
  induction w with
  | nil => exact h
  | cons p w ih =>
    have c := Formalism.REAL.complex_parts_mem_lie_algebra_holds n ε (Matrix.single p.1 p.2 1)
    exact (ih.rd c.1).add ((ih.rd c.2.1).const_mul Complex.I)
end LocAn
end GlobalTheory.Dec.PsiEig
