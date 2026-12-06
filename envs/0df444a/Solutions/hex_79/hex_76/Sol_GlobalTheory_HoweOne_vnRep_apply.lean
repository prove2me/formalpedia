-- Prove2me | solution 1 for GlobalTheory.HoweOne.vnRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:32:38.994868+00:00
-- url     : https://prove2.me/submissions/e06de7c9-6c73-47af-b7f6-c1322deca45e

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_5a.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SqRepTopVecOfUnitriangular
import Definitions.hex_ac.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockSubstitutionIdentitiesStatement
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeylDeterminantTwistTensorFiniteDimensionalStablStatement
import Definitions.hex_3c.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EquivariantHomMultiplicityFreeIrreducibleStatement
import Definitions.hex_33.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeylDeterminantTwistTensorUnitIndexIrreducibleUnStatement
import Definitions.hex_95.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HoweDualityUnitarySubstitutionSpanUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.KJInf GlobalTheory.GLDuality
open scoped Matrix Kronecker
open GlobalTheory GlobalTheory.HoweOne
open GlobalTheory.Branching
namespace GlobalTheory.HoweOne
theorem _root_.solution {a : ℕ} (lam : Unit → DomWeight a) (n : Unit → ℕ) (k : Matrix.unitaryGroup (Fin a) ℂ)
    (F : Vn lam n) : (vnRep lam n k F : PY Unit a) = lft (fun _ => (k : Matrix (Fin a) (Fin a) ℂ)ᵀ) F := rfl
end GlobalTheory.HoweOne
