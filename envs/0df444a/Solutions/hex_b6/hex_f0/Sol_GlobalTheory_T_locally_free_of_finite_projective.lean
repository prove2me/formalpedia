-- Prove2me | solution 1 for GlobalTheory.T.locally_free_of_finite_projective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:58:40.520242+00:00
-- url     : https://prove2.me/submissions/401cfaf2-b74b-4db2-b53c-00537ac44711

import Mathlib
import Definitions.hex_e2.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeOfFiniteProjective
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_6d.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeOfFiniteProjectiveStatement
import Theorems.hex_64.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeProj_locFree_of_projective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω) {E : Type} [AddCommGroup E] [Module Ω E] (r : ℕ) (L : Submodule R E), Module.Finite R L → Module.Projective R L → Module.finrank Ω E = r → IsBaseChange Ω L.subtype → LocFree R r L.toAddSubgroup := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Num.LocFreeProj.locFree_of_projective | exact GlobalTheory.CompanionTheory.Ar.Num.LocFreeProj.locFree_of_projective | (intros; apply GlobalTheory.CompanionTheory.Ar.Num.LocFreeProj.locFree_of_projective <;> assumption)
end _root_.GlobalTheory.T
