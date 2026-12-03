-- Prove2me | solution 1 for GlobalTheory.SepCech.isLimit_leftFunc_arrCone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T00:30:18.924979+00:00
-- url     : https://prove2.me/submissions/f1cae129-6185-4507-92a8-8cbccb231a99

import Mathlib
import Definitions.hex_07.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingCocone
import Definitions.hex_ef.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLimitFiniteSubextensionSpecArrowCone

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.SepCech
namespace GlobalTheory.SepCech
theorem _root_.solution (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    (hc : IsColimit (ringCocone K Ω)) :
    Nonempty (IsLimit (Arrow.leftFunc.mapCone (arrCone K Ω))) :=
  ⟨isLimitOfPreserves (Scheme.Spec ⋙ yoneda) hc.op⟩
end GlobalTheory.SepCech
