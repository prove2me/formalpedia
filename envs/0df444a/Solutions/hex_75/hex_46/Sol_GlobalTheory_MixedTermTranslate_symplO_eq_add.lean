-- Prove2me | solution 1 for GlobalTheory.MixedTermTranslate.symplO_eq_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:05:10.400266+00:00
-- url     : https://prove2.me/submissions/f9d8a0ca-047d-4e2b-96fd-9dba38576e03

import Mathlib
import Definitions.hex_c8.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerAlong
import Definitions.hex_6f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedHeisenbergTermsPermutedRationalUnitary
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_74.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelTermHeisenbergIsotropicCharacter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition GlobalTheory.MixedTerm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MixedTermTranslate
local infixl:70 " ⬝ " => HMul.hMul
variable {D : D7}
namespace GlobalTheory.MixedTermTranslate
theorem _root_.solution (S T : HSp D) (x y : WO S T) : symplO S T x y = symplOH S T x y + symplOH S T x y := by
  unfold symplOH
  rw [← add_mul, ← map_add]
  norm_num
end GlobalTheory.MixedTermTranslate
