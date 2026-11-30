-- Prove2me | solution 1 for GlobalTheory.KZ.PolAct.act_mem_pol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:46:22.461823+00:00
-- url     : https://prove2.me/submissions/4e885f73-e063-4be7-855e-107c805268bc

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_2e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixActionMemHomogeneousPolyFunctions
import Theorems.hex_19.hex_5a.Thm_GlobalTheory_KZ_PolAct_subst_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.PolAct
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
open scoped MatrixGroups TensorProduct
open Matrix
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
namespace GlobalTheory.KZ.PolAct
namespace _root_.GlobalTheory.KZ.PolAct
theorem _root_.solution {Ω : Type} [Field Ω] [Algebra ℚ Ω]
    {ε : Ω →+* ℂ} (X : _root_.GlobalTheory.KZ.Tower Ω ε) (l w : ℕ) [Fact l.Prime]
    (m : Matrix (Fin 2) (Fin 2) ℤ)
    (h : ∀ a ∈ X.A l, X.kmap l
      (X.sl (_root_.GlobalTheory.KZ.toGQ m)).toRingEquiv a ∈ X.A l) :
    ∀ b ∈ X.Pol l w,
      X.act l m b ∈
        X.Pol l w := by
  intro b hb
  exact _root_.GlobalTheory.KZ.PolAct.subst_mem (A := X.A l) (w := w) _ h _ hb
end _root_.GlobalTheory.KZ.PolAct
end GlobalTheory.KZ.PolAct
