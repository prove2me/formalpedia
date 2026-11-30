-- Prove2me | solution 1 for GlobalTheory.SnMass.RootUniq.ptMat_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:35:46.199698+00:00
-- url     : https://prove2.me/submissions/79fd941c-0934-44d1-8ee4-0cfa1206961f

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_72.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCoset
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_76.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootMeasureIndependentOfChoices
import Theorems.hex_9a.hex_a6.Thm_GlobalTheory_SnMass_RootUniq_ptEntry_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp.RootMove
open scoped ENNReal
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.RootUniq
namespace GlobalTheory.SnMass.RootUniq
theorem _root_.solution {m : ℕ} {p p' : Point ℂ m} (h : ptMat p = ptMat p') : p = p' := by
  refine Subtype.ext (ptEntry_inj _ _ p.2.1 p'.2.1 (p.2.2.trans p'.2.2.symm) fun i j hi hj => ?_)
  rw [p.2.2] at hi hj
  exact congrFun (congrFun h ⟨i, hi⟩) ⟨j, hj⟩
end GlobalTheory.SnMass.RootUniq
