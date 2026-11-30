-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core.isFiltration_kerFil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:38:51.161161+00:00
-- url     : https://prove2.me/submissions/ef167790-59ca-4abd-ba4a-49b7cb6c9fcc

import Mathlib
import Definitions.hex_66.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigCoordApply
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantOrder
import Definitions.hex_c7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ValuationLatticeMatrixReduction
import Theorems.hex_9a.hex_93.Thm_GlobalTheory_Div_kerFil
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open scoped NNReal
open NumberField GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExG
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExG GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core
variable {C : Type} [Field C] {w : Valuation C ℝ≥0} {S W : Type} [AddCommGroup W] [Module C W]
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core
theorem _root_.solution (a : S → w.valuationSubring) (N : ℕ)
    (g : S → (Fin N → C) →ₗ[C] W) : IsFiltration a (kerFil a N g) where
  le := fun _ hx => hx.1
  stable := by
    rintro x ⟨hx, h0⟩
    refine ⟨fun i => ?_, fun s => ?_⟩
    · obtain ⟨f, hf⟩ := hx i
      exact ⟨Polynomial.X * f, fun s => by simp [unif, hf s]⟩
    · show g s ((a s : C) • x s) = 0
      rw [map_smul, h0 s, smul_zero]
  saturated := by
    rintro x hx c hc ⟨-, h0⟩
    refine ⟨hx, fun s => ?_⟩
    have hc' : (c : C) ≠ 0 := fun e => hc (Subtype.ext e)
    have h1 := h0 s
    rw [show (c • x) s = (c : C) • x s from rfl, map_smul] at h1
    exact (smul_eq_zero.1 h1).resolve_left hc'
end GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core
