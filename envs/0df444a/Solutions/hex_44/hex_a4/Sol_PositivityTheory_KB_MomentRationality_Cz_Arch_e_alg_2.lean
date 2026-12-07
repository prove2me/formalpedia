-- Prove2me | solution 2 for PositivityTheory.KB.MomentRationality.Cz.Arch.e_alg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:36:31.829791+00:00
-- url     : https://prove2.me/submissions/69871f70-f0c0-471e-a463-88130d56e118

import Definitions.hex_f7.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_ExistsFinsetCosets
import Definitions.hex_25.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_PhMemUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open NumberField NumberField.InfinitePlace Matrix UpperTheory.V.KT UpperTheory.V.KL GroundTheory.Automorphic
open scoped NumberField.AdeleRing
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Cz PositivityTheory.KB.MomentRationality.Cz.Arch
open PositivityTheory.KB.MomentRationality.RedGL
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
theorem solution {w : InfinitePlace L} (hw : w.IsComplex) (l : L) :
    Completion.ringEquivComplexOfIsComplex hw (algebraMap L w.Completion l) = w.embedding l := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
