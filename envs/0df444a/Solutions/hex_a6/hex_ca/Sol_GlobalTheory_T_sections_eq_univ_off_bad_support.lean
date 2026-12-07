-- Prove2me | solution 1 for GlobalTheory.T.sections_eq_univ_off_bad_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:49:22.235819+00:00
-- url     : https://prove2.me/submissions/04a83aca-9292-415d-bf53-5a60914fc2d5

import Mathlib
import Definitions.hex_c5.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionsEqUnivOffBadSupport
import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_61.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsetOfClosedFibre
import Definitions.hex_94.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesClosedSystem
import Definitions.hex_2f.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionsEqUnivOffBadSupportStatement
import Theorems.hex_86.hex_90.Thm_GlobalTheory_CompanionTheory_GE_PSupp_secs_eq_univ_of_disjoint_badSet
import Theorems.hex_33.hex_98.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_univ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X : Scheme.{0}} {P : X.Modules}, P.IsQuasicoherent → ∀ (S : Subobject P), (S : X.Modules).IsQuasicoherent → ∀ U : X.Opens, IsAffineOpen U → Disjoint (U : Set X) (GlobalTheory.CompanionTheory.GE.PSupp.badSet S) → secs S U = Set.univ := by
  first | exact @GlobalTheory.CompanionTheory.GE.PSupp.secs_eq_univ_of_disjoint_badSet | exact GlobalTheory.CompanionTheory.GE.PSupp.secs_eq_univ_of_disjoint_badSet | (intros; apply GlobalTheory.CompanionTheory.GE.PSupp.secs_eq_univ_of_disjoint_badSet <;> assumption)
end _root_.GlobalTheory.T
