-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.ClassMeanPeriods.classMean_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:55:13.130647+00:00
-- url     : https://prove2.me/submissions/04f9b828-3aaf-41f0-b4ef-ada94b13de67

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_a0.hex_99.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ClassMeanPeriods
import Theorems.hex_21.hex_cb.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassMeanPeriods_exists_curveIdeal_delta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ClassMeanPeriods
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
open scoped nonZeroDivisors
namespace GlobalTheory.IndefiniteRowSideFullHecke.ClassMeanPeriods
theorem _root_.solution : ClassMean ↔ ∀ D : D7, ClassMeanAt D := by
  refine ⟨fun h D => ?_, fun h D _ _ _ _ => h D⟩
  obtain ⟨cc, δ, h1, h2⟩ := exists_curveIdeal_delta D
  exact h D cc δ h1 h2
end GlobalTheory.IndefiniteRowSideFullHecke.ClassMeanPeriods
