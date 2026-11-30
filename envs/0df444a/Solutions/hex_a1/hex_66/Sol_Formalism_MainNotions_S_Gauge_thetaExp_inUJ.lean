-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.thetaExp_inUJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T09:54:28.02605+00:00
-- url     : https://prove2.me/submissions/ae269c5e-8d0b-46b3-abaf-cc33fa06a6b6

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
import Theorems.hex_f5.hex_26.Thm_Formalism_MainNotions_S_Gauge_linT_apply
import Theorems.hex_97.hex_67.Thm_Formalism_MainNotions_S_Gauge_of_thetaExp
import Theorems.hex_c5.hex_28.Thm_Formalism_REAL_isClosedEmbeddingMatrix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal Kronecker Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}
namespace Formalism.MainNotions.S.Gauge
theorem _root_.solution (ε : Fin n → Bool) (t : EuclideanSpace ℝ (Fin (dimL ε))) :
    Formalism.REAL.inUJ ε (Matrix.of (thetaExp ε t)) := by
  obtain ⟨g, hg⟩ := exists_uMat ε ((obG ε).repr.symm t)
  have h := (Formalism.REAL.isClosedEmbeddingMatrix n ε).2
  have hm : (uMat g) ∈ Set.range (fun g : Formalism.REAL.UJ ε => ((g : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)) := ⟨g, rfl⟩
  rw [h, hg] at hm
  rw [of_thetaExp, linT_apply]
  exact hm
end Formalism.MainNotions.S.Gauge
