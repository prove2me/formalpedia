-- Prove2me | solution 1 for GlobalTheory.Amp.LemA.gramProj_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:35:13.283171+00:00
-- url     : https://prove2.me/submissions/64d113ac-fbc5-457a-b451-6f0bb1f72451

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_cd.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberMulTopMinorNormLeTwoPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.LemA
variable {k r : ℕ}
namespace GlobalTheory.Amp.LemA
theorem _root_.solution {n : ℕ} (P : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (v : Fin r → Fin n → ℂ) :
    gramProj P v = Real.sqrt ‖(Matrix.gram ℂ fun a => P.orthogonalProjectionOnto (WithLp.toLp 2 (v a))).det‖ := rfl
end GlobalTheory.Amp.LemA
