-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RS.ColN.countable_GL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T20:48:19.419762+00:00
-- url     : https://prove2.me/submissions/b3e6152f-aaeb-4a37-bb11-d0edfc63ced9

import Mathlib
import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_e1.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableInnerIBlkU
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RS GlobalTheory.CompanionTheory.RS.ColN
open PositivityTheory.AdelicQuotientData
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
namespace GlobalTheory.CompanionTheory.RS.ColN
theorem _root_.solution : Countable (GL (Fin k) E) := by
  haveI := GroundTheory.Global.countable_numberField E
  haveI : Countable (Matrix (Fin k) (Fin k) E) := inferInstanceAs (Countable (Fin k → Fin k → E))
  exact Function.Injective.countable (f := fun g : GL (Fin k) E => g.val) Units.val_injective
end GlobalTheory.CompanionTheory.RS.ColN
