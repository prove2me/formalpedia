-- Prove2me | solution 1 for GlobalTheory.T.exists_stalk_fraction_of_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:20:34.281133+00:00
-- url     : https://prove2.me/submissions/d317fbf5-9ec7-48be-901f-be7da250bf71

import Mathlib
import Definitions.hex_e7.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsStalkFractionOfGeneric
import Mathlib
import Definitions.hex_ef.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCptGen
import Definitions.hex_d6.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsStalkFractionOfGenericStatement
import Theorems.hex_75.hex_78.Thm_GlobalTheory_CompanionTheory_Ar_exists_frac_genMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X), IsCptGen ξ → ∀ (p : Cpt ξ) (a : Ω), ∃ b c : X.presheaf.stalk p.1, genMap ξ p c ≠ 0 ∧ a * genMap ξ p c = genMap ξ p b := by
  first | exact @GlobalTheory.CompanionTheory.Ar.exists_frac_genMap | exact GlobalTheory.CompanionTheory.Ar.exists_frac_genMap | (intros; apply GlobalTheory.CompanionTheory.Ar.exists_frac_genMap <;> assumption)
end _root_.GlobalTheory.T
