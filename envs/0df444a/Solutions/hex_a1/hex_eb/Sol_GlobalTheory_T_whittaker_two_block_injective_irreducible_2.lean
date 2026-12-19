-- Prove2me | solution 2 for GlobalTheory.T.whittaker_two_block_injective_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:33:18.740641+00:00
-- url     : https://prove2.me/submissions/f5453442-c8f9-461c-b7ee-e5149c86b2d8

import Mathlib
import Definitions.hex_fb.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTwoBlockInjectiveIrreducible
import Definitions.hex_47.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhitImgMono
import Definitions.hex_e3.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientEquivOfIrreducibleImageStatement
import Definitions.hex_a2.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSubquotientOfExtensionStatement
import Definitions.hex_86.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSubquotientEquivStatement
import Definitions.hex_e6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEquivPiExteriorTensorBlockLevi
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_a2.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTwoBlockInjectiveIrreducibleStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_a7.hex_94.Thm_GlobalTheory_CompanionTheory_BZNuPair_WhitSub_exists_irr_sub
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.CompanionTheory.BZNuPair
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ψ : AddChar k Circle), Continuous ψ → ∀ (d : Fin 2 → ℕ) (X : Type) [AddCommGroup X] [Module ℂ X]
    (J : Representation ℂ (Levi k fun a => Fin (d a)) X), IsSmooth J → HasFiniteLength J → Nontrivial (X ⧸ whitKer ψ d J) →
    ∃ (S : IrrRep (GL (Fin (d 0)) k)) (f : S.ρ.IntertwiningMap (whit2 ψ d J)), Function.Injective f := by
  first | exact @GlobalTheory.CompanionTheory.BZNuPair.WhitSub.exists_irr_sub | exact GlobalTheory.CompanionTheory.BZNuPair.WhitSub.exists_irr_sub | (intros; apply GlobalTheory.CompanionTheory.BZNuPair.WhitSub.exists_irr_sub <;> assumption)
end _root_.GlobalTheory.T
