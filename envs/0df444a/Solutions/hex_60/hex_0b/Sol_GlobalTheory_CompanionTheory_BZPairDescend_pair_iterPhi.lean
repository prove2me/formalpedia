-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPairDescend.pair_iterPhi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:19:31.902046+00:00
-- url     : https://prove2.me/submissions/55924c9d-0b5f-44a3-8b77-9e2c9f56a4a8

import Mathlib
import Definitions.hex_be.hex_1c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_CuspLinesIrr
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_97.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingMirabolicSmooth
import Definitions.hex_85.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairIterPhiMir
import Theorems.hex_3e.hex_14.Thm_GlobalTheory_CompanionTheory_BZPairDescend_pair_iterPhi_mir
import Theorems.hex_bb.hex_52.Thm_GlobalTheory_CompanionTheory_BZCuspPair_detChar_zero
import Theorems.hex_58.hex_40.Thm_GlobalTheory_CompanionTheory_BZCuspPair_isSmooth_resM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZSeg GlobalTheory.BZMir Zc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPairDescend
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option maxHeartbeats 2000000
namespace GlobalTheory.CompanionTheory.BZPairDescend
theorem _root_.solution (ψ : AddChar k Circle) (hc : Continuous ψ) (h1 : ψ ≠ 1) (n j : ℕ) {V V' : Type} [AddCommGroup V]
    [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] (π : Representation ℂ (GL (Fin (n + 1 + j + 1)) k) V)
    (π' : Representation ℂ (GL (Fin (n + 1 + j + 1)) k) V') (hs : IsSmooth π) (hs' : IsSmooth π')
    (B : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ) (hB : ∀ g v v', B (π g v) (π' g v') = B v v') (hn : ∀ v, v ≠ 0 → ∃ v', B v v' ≠ 0) :
    ∃ B' : (iterPhi k ψ j (resM k π)).V →ₗ[ℂ] (iterPhi k ψ⁻¹ j (resM k π')).V →ₗ[ℂ] ℂ,
      (∀ (p : Mir k (n + 1)) w w', B' ((iterPhi k ψ j (resM k π)).ρ p w) ((iterPhi k ψ⁻¹ j (resM k π')).ρ p w') =
        ((detChar (Fin (n + 1 + 1)) (absPow k (j : ℂ)) (p : GL (Fin (n + 1 + 1)) k) : ℂˣ) : ℂ) * B' w w') ∧
      (∀ w, w ≠ 0 → ∃ w', B' w w' ≠ 0) := by
  have hB0 : ∀ (p : Mir k (n + 1 + j)) v v', B ((resM k π).ρ p v) ((resM k π').ρ p v') =
      ((detChar (Fin (n + 1 + j + 1)) (absPow k ((0 : ℕ) : ℂ)) (p : GL (Fin (n + 1 + j + 1)) k) : ℂˣ) : ℂ) * B v v' := by
    intro p v v'
    rw [GlobalTheory.CompanionTheory.BZCuspPair.detChar_zero, one_mul]
    exact hB (p : GL (Fin (n + 1 + j + 1)) k) v v'
  obtain ⟨B', h2, h3⟩ := pair_iterPhi_mir ψ hc h1 n j 0 (resM k π) (resM k π')
    (GlobalTheory.CompanionTheory.BZCuspPair.isSmooth_resM hs) (GlobalTheory.CompanionTheory.BZCuspPair.isSmooth_resM hs') B hB0 hn
  refine ⟨B', fun p w w' => ?_, h3⟩
  have := h2 p w w'
  rwa [Nat.zero_add] at this
end GlobalTheory.CompanionTheory.BZPairDescend
