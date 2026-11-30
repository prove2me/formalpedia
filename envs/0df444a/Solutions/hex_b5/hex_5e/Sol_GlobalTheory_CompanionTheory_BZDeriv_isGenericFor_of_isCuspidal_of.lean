-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZDeriv.isGenericFor_of_isCuspidal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:25:49.11054+00:00
-- url     : https://prove2.me/submissions/4052ec42-3a04-4b90-8e51-2af0bc57adca

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_f9.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionMirabolicTwistedKernel
import Definitions.hex_3c.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeZeroWhittakerKernel
import Definitions.hex_88.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalTwistedKernelTopStatement
import Definitions.hex_bc.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNontrivialDerivativeStatement
import Definitions.hex_77.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalIsGeneric
import Theorems.hex_b4.hex_be.Thm_GlobalTheory_CompanionTheory_BZDeriv_isSmooth_resM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZDeriv
namespace GlobalTheory.CompanionTheory.BZDeriv
theorem _root_.solution
    (hNZ : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
      (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 → ∀ (m : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
      (τ : Representation ℂ (Mir k m) V), IsSmooth τ → Nontrivial V →
      ∃ n ≤ m, Nontrivial (TwJacquet τ (derUnipM k m n) (derCharM k ψ m n)))
    (hRes : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
      (ψ : AddChar k Circle) (m n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (GL (Fin (m + 1)) k) V),
      twKer (resM k π).ρ (derUnipM k m n) (derCharM k ψ m n) = twKer π (derUnip k (m + 1) n) (derChar k ψ (m + 1) n))
    (hVan : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
      (ψ : AddChar k Circle) (N n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (GL (Fin N) k) V), IsCuspidal π → 1 ≤ n → n < N →
      twKer π (derUnip k N n) (derChar k ψ N n) = ⊤)
    (hW0 : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
      (ψ : AddChar k Circle) (N : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (GL (Fin N) k) V),
      twKer π (derUnip k N 0) (derChar k ψ N 0) = twKer π (unipB k (Fin N)) (whitChar ψ N)) :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
      (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 → ∀ (N : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (GL (Fin (N + 1)) k) V), IsCuspidal π → Nontrivial V → IsGenericFor ψ π := by
  intro k _ _ _ _ ψ hψc hψ1 N V _ _ π hπ hV
  have hV' : Nontrivial (resM k π).V := hV
  obtain ⟨n, hn, hnt⟩ := hNZ k ψ hψc hψ1 N (resM k π).V (resM k π).ρ (isSmooth_resM π hπ.1) hV'
  rw [Submodule.Quotient.nontrivial_iff, hRes k ψ N n V π] at hnt
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [hW0 k ψ (N + 1) V π] at hnt
    exact Submodule.Quotient.nontrivial_iff.2 hnt
  · exact absurd (hVan k ψ (N + 1) n V π hπ hpos (Nat.lt_succ_of_le hn)) hnt
end GlobalTheory.CompanionTheory.BZDeriv
