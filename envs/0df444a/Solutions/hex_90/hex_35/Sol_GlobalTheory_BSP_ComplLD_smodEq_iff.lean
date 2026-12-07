-- Prove2me | solution 1 for GlobalTheory.BSP.ComplLD.smodEq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:46:57.409317+00:00
-- url     : https://prove2.me/submissions/e2ddc636-d269-452d-a0a3-2a5a1c7ceadc

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_13.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemPowOfMulMemPowBoundedTorsionStatement
import Definitions.hex_8d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdicCompletionRegularAndTorsionBounded

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.ComplLD
namespace GlobalTheory.BSP.ComplLD
theorem _root_.solution {Q : Type} [CommRing Q] (I : Ideal Q) (n : ℕ) (x y : Q) :
    x ≡ y [SMOD (I ^ n • ⊤ : Submodule Q Q)] ↔ x - y ∈ I ^ n := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
end GlobalTheory.BSP.ComplLD
