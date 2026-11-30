-- Prove2me | solution 1 for GlobalTheory.Dec.PsiEig.LocAn.const_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:09:53.573174+00:00
-- url     : https://prove2.me/submissions/108594eb-b67b-4d91-bcfe-ad9707f72fb5

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_bd.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhiCentreEigenfunctionDiscreteSeriesStatement
import Definitions.hex_38.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiRestrictionHolomorphicNearOneStatement
import Definitions.hex_55.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesRealAnalyticStatement
import Definitions.hex_b4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesCentreEigenfunctionsDiscreteSeries
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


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
theorem _root_.solution {ε : Fin n → Bool} {f : Mt → ℂ} (h : LocAn ε f) (c : ℂ) :
    LocAn ε (fun g => c * f g) := by
  intro g hg
  obtain ⟨F, hF, e⟩ := h g hg
  refine ⟨fun z => c * F z, analyticAt_const.mul hF, ?_⟩
  filter_upwards [e] with z h1 hz
  rw [h1 hz]
end LocAn
end GlobalTheory.Dec.PsiEig
