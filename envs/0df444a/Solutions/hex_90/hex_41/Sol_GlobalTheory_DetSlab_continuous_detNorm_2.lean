-- Prove2me | solution 2 for GlobalTheory.DetSlab.continuous_detNorm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:35:19.996159+00:00
-- url     : https://prove2.me/submissions/5c66f8c4-ba9e-478f-8a2b-f7d0744d34e6

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_92.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamentalStatement
import Definitions.hex_9b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryLatticeStabilizerDetRoot
import Definitions.hex_e0.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeftQuotientCovolumeWithDensityDetNormSq
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_LatDom_continuous_detNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.DetSlab
variable (E : Type) [Field E] [NumberField E] (j : ℕ)
theorem solution :
    Continuous (fun x : InfinitePlace E → Fin j → Fin j → ℂ => detNorm E j x) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold InfinitePlace; try unfold detNorm; first | fun_prop | continuity | measurability | simp_all | aesop)
