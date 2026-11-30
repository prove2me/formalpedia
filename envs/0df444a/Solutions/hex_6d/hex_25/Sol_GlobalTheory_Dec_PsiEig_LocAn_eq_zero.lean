-- Prove2me | solution 1 for GlobalTheory.Dec.PsiEig.LocAn.eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:33:17.59443+00:00
-- url     : https://prove2.me/submissions/13b8adf8-5571-475b-ba54-0842ce673bd5

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_bd.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhiCentreEigenfunctionDiscreteSeriesStatement
import Definitions.hex_38.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiRestrictionHolomorphicNearOneStatement
import Definitions.hex_55.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesRealAnalyticStatement
import Definitions.hex_b4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesCentreEigenfunctionsDiscreteSeries
import Theorems.hex_0e.hex_80.Thm_GlobalTheory_Dec_PsiEig_LocAn_propagate
import Theorems.hex_a6.hex_02.Thm_Formalism_REAL_genExp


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
theorem _root_.solution {ε : Fin n → Bool} {f : Mt → ℂ} (h : LocAn ε f)
    (h0 : ∀ᶠ z in 𝓝 (1 : Mt), inUJ ε z → f z = 0) {g : Mt} (hg : inUJ ε g) : f g = 0 := by
  obtain ⟨Z, X, hZ, hX, rfl⟩ := Formalism.REAL.genExp _ _ _ hg
  have h1 : ∀ᶠ z in 𝓝 ((1 : Mt) * NormedSpace.exp Z), inUJ ε z → f z = 0 := h.propagate hZ.1 h0
  rw [one_mul] at h1
  exact (h.propagate hX.1 h1).self_of_nhds hg
end LocAn
end GlobalTheory.Dec.PsiEig
