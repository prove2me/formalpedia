-- Prove2me | solution 1 for Formalism.MainNotions.MinorIntegralityTorus.det_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:41:17.879234+00:00
-- url     : https://prove2.me/submissions/b4add6eb-f081-407a-8fdf-fbc4bac40bab

import Definitions.hex_07.hex_3e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KTwoMinorIntegrality
import Definitions.hex_45.hex_48.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MinorIntegralityTorus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.MinorIntegralityTorus
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.MinorIntegralityTorus
theorem _root_.solution {E : Type*} [Field E] {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n E)
    (h : ∀ i j, IsIntegral ℤ (M i j)) : IsIntegral ℤ M.det := by
  let M' : Matrix n n (integralClosure ℤ E) := fun i j => ⟨M i j, h i j⟩
  have hM : (integralClosure ℤ E).val.toRingHom.mapMatrix M' = M := by
    ext i j
    rfl
  rw [← hM, ← RingHom.map_det]
  exact (M'.det).2
end Formalism.MainNotions.MinorIntegralityTorus
