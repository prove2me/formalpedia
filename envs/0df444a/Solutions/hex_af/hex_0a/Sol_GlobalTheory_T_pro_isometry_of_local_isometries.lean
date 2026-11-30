-- Prove2me | solution 1 for GlobalTheory.T.pro_isometry_of_local_isometries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:02:04.317793+00:00
-- url     : https://prove2.me/submissions/ea16bea4-aed2-4fd1-a99a-243b5d901dae

import Mathlib
import Definitions.hex_a8.hex_02.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProIsometryOfLocalIsometries
import Definitions.hex_f3.hex_c2.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_ProIsoAt
import Definitions.hex_4c.hex_00.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProIsometryOfLocalIsometriesStatement
import Theorems.hex_de.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_ProIso_nonempty_of_forall_prime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] (L L' : Type) [AddCommGroup L] [Module O L] [AddCommGroup L'] [Module O L'] (B : LinearMap.BilinForm ℤ L) (B' : LinearMap.BilinForm ℤ L'), (∀ p : ℕ, p.Prime → Nonempty (ProIsoAt p O B B')) → Nonempty (ProIso O B B') := by
  first | exact @GlobalTheory.CompanionTheory.Ar.ProIso.nonempty_of_forall_prime | exact GlobalTheory.CompanionTheory.Ar.ProIso.nonempty_of_forall_prime | (intros; apply GlobalTheory.CompanionTheory.Ar.ProIso.nonempty_of_forall_prime <;> assumption)
end _root_.GlobalTheory.T
