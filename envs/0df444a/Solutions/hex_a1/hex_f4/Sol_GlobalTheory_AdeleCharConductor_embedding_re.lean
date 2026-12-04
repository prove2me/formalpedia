-- Prove2me | solution 1 for GlobalTheory.AdeleCharConductor.embedding_re
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:19:41.82748+00:00
-- url     : https://prove2.me/submissions/80f94b1c-4729-4a39-bea9-323fa7144737

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_77.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumPlacesEqTrace
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EventuallyFinEqOne
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_84.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicCharacterFrequenciesAndConductorProduct
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.AdeleCharConductor
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.AdeleCharConductor
theorem _root_.solution [IsTotallyReal F] (w : InfinitePlace F) (x : F) :
    (((w.embedding x).re : ℝ) : ℂ) = w.embedding x :=
  Complex.conj_eq_iff_re.1 (RingHom.congr_fun (InfinitePlace.isReal_iff.1 (IsTotallyReal.isReal w)) x)
end GlobalTheory.AdeleCharConductor
