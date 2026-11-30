-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeibOrd.GLZero.miso_prodPGn_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:10:46.643566+00:00
-- url     : https://prove2.me/submissions/b76c0862-2b50-4f47-bcdd-aee6cfa9fa8f

import Mathlib
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_ee.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPreservesIsomorphism
import Definitions.hex_e9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiProductLeftRankZero
import Theorems.hex_8f.hex_22.Thm_GlobalTheory_CompanionTheory_LeibOrd_GLZero_nonempty_prodPG_zero
import Theorems.hex_41.hex_af.Thm_GlobalTheory_CompanionTheory_LeibOrd_GLZero_mtw_zero_rho
import Theorems.hex_4e.hex_92.Thm_GlobalTheory_CompanionTheory_LeibOrd_Chain_tw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.CompanionTheory.LeibOrd.GLZero
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.LeibOrd.GLZero
theorem _root_.solution {i : ℕ} (τ : MRep k i) (σ : GRep k 0) (hτ : IsSmooth τ.ρ) :
    MIso (prodPGn τ σ) (⟨τ.V ⊗[ℂ] σ.V, trT (G := Mir k (i + 0)) τ.ρ σ.V⟩ : MRep k (i + 0)) := by
  have h := nonempty_prodPG_zero (mtw τ (((0 : ℕ) : ℝ) / 2)).ρ (σ.tw (-((i + 1 : ℕ) : ℝ) / 2)).ρ
    (by rw [mtw_zero_rho]; exact hτ)
  have hh : trT (G := Mir k (i + 0)) (mtw τ (((0 : ℕ) : ℝ) / 2)).ρ σ.V = trT (G := Mir k (i + 0)) τ.ρ σ.V := by
    rw [mtw_zero_rho]
    rfl
  show Nonempty ((prodPG (mtw τ (((0 : ℕ) : ℝ) / 2)).ρ (σ.tw (-((i + 1 : ℕ) : ℝ) / 2)).ρ).Equiv
    (trT (G := Mir k (i + 0)) τ.ρ σ.V))
  rw [← hh]
  exact h
end GlobalTheory.CompanionTheory.LeibOrd.GLZero
