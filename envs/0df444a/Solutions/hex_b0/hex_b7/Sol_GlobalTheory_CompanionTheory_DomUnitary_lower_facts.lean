-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DomUnitary.lower_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:34:33.117526+00:00
-- url     : https://prove2.me/submissions/d92f75ff-7b7c-4832-aad6-670e47d72db5

import Mathlib
import Definitions.hex_42.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantElementsGlValued
import Definitions.hex_c8.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantUnipotentContraction
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_CompanionTheory_DomUnitary_mem_J_iff
import Theorems.hex_49.hex_84.Thm_GlobalTheory_CompanionTheory_DomGLVal_mem_IwGL_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.DomGLVal
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DomUnitary
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ} {σ : L →+* L}
variable (D : CassData (GU σ n))
namespace GlobalTheory.CompanionTheory.DomUnitary
theorem _root_.solution (hJ : D.J = IwU σ n) (hNm : ∀ g : GU σ n, g ∈ D.Nm ↔ IsLowUniM (g : GL (Fin n) L))
    {x : GU σ n} (hx : x ∈ D.J ⊓ D.Nm) :
    IsLowUniM (x : GL (Fin n) L) ∧ IsLowUniM (x : GL (Fin n) L)⁻¹ ∧ Integ (x : GL (Fin n) L) ∧
      Integ (x : GL (Fin n) L)⁻¹ := by
  have h := (mem_IwGL_iff _).1 ((mem_J_iff D hJ x).1 hx.1)
  exact ⟨(hNm _).1 hx.2, (hNm _).1 (inv_mem hx.2), h.1, h.2⟩
end GlobalTheory.CompanionTheory.DomUnitary
