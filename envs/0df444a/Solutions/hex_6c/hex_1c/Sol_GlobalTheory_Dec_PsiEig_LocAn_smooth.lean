-- Prove2me | solution 1 for GlobalTheory.Dec.PsiEig.LocAn.smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:17:18.118349+00:00
-- url     : https://prove2.me/submissions/4e5048af-5d2c-40c0-ab57-3b76d0dfb76c

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_bd.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhiCentreEigenfunctionDiscreteSeriesStatement
import Definitions.hex_38.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiRestrictionHolomorphicNearOneStatement
import Definitions.hex_55.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesRealAnalyticStatement
import Definitions.hex_b4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesCentreEigenfunctionsDiscreteSeries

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
theorem _root_.solution {ε : Fin n → Bool} {f : Mt → ℂ} (h : LocAn ε f) : SmoothOnG ε f := by
  intro g hg
  obtain ⟨F, hF, hev⟩ := h g hg
  obtain ⟨U, hU, hUo, hgU⟩ := mem_nhds_iff.1 (hF.eventually_analyticAt.and hev)
  exact ⟨U, F, hUo, hgU, fun z hz => (hU hz).1.contDiffAt.contDiffWithinAt, fun z hz hzJ => (hU hz).2 hzJ⟩
end LocAn
end GlobalTheory.Dec.PsiEig
