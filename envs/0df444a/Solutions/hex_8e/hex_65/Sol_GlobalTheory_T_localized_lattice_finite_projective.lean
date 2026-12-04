-- Prove2me | solution 1 for GlobalTheory.T.localized_lattice_finite_projective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:50:48.008483+00:00
-- url     : https://prove2.me/submissions/09e18474-c5f2-45f9-923b-4717dffb7314

import Mathlib
import Definitions.hex_44.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizedLatticeFiniteProjective
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_4b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizedLatticeFiniteProjectiveStatement
import Theorems.hex_bd.hex_ec.Thm_GlobalTheory_localizedModule_finite_projective_of_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct GlobalTheory.PerfdLat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Type) [CommRing A] (f : A) (h : ℕ) (L : Submodule A (Fin h → A)), (∀ x : Fin h → A, f • x ∈ L) → Module.Finite (Localization.Away f) (LocalizedModule (Submonoid.powers f) L) ∧ Module.Projective (Localization.Away f) (LocalizedModule (Submonoid.powers f) L) := by
  first | exact @GlobalTheory.localizedModule_finite_projective_of_smul_mem | exact GlobalTheory.localizedModule_finite_projective_of_smul_mem | (intros; apply GlobalTheory.localizedModule_finite_projective_of_smul_mem <;> assumption)
end _root_.GlobalTheory.T
