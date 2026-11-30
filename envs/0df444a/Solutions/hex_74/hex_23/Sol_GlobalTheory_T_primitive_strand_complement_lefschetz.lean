-- Prove2me | solution 1 for GlobalTheory.T.primitive_strand_complement_lefschetz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:57:31.747794+00:00
-- url     : https://prove2.me/submissions/7b75af4a-dc5f-4791-bdef-7f6b72984efe

import Mathlib
import Definitions.hex_3f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimitiveStrandComplementLefschetz
import Mathlib
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictHomApply
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_bc.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimitiveStrandComplementLefschetzStatement
import Theorems.hex_b8.hex_63.Thm_GlobalTheory_WeilDeligne_PrimDecomp_isCompl_strand_lowPart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.PrimDecomp GlobalTheory.LocLanglands
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (U : ℤ → Submodule ℂ V) (N : Module.End ℂ V) (m : ℕ), iSupIndep U → ⨆ i, U i = ⊤ → (∀ d, ∀ v ∈ U d, N v ∈ U (d + 2)) → (∀ i : ℕ, Set.BijOn (N ^ i) (U (-(i : ℤ))) (U i)) → (∀ k : ℤ, (m : ℤ) < k → U k = ⊥) → IsCompl (strand N (U (-(m : ℤ))) m) (lowPart U N m) := by
  first | exact @GlobalTheory.WeilDeligne.PrimDecomp.isCompl_strand_lowPart | exact GlobalTheory.WeilDeligne.PrimDecomp.isCompl_strand_lowPart | (intros; apply GlobalTheory.WeilDeligne.PrimDecomp.isCompl_strand_lowPart <;> assumption)
end _root_.GlobalTheory.T
