-- Prove2me | solution 1 for GlobalTheory.SuperconnFibreDiff.superconn_fibre_differentiableAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:31:58.586141+00:00
-- url     : https://prove2.me/submissions/c55bdd08-da9c-4b70-8b18-9c59dcab0347

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOn
import Definitions.hex_81.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtSuperconnFibre
import Theorems.hex_fb.hex_8b.Thm_GlobalTheory_FlatSmooth_isOpen_cov
import Theorems.hex_9c.hex_74.Thm_GlobalTheory_TorsionForm_SuperconnSmooth_isOpen_cov
import Theorems.hex_0b.hex_ce.Thm_GlobalTheory_TorsionForm_SuperconnSmooth_superconn_contDiffOn
import Theorems.hex_6b.hex_42.Thm_GlobalTheory_mem_prodLpLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.mem_prodLpLattice



set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.SuperconnFibreDiff
namespace GlobalTheory.SuperconnFibreDiff
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g n : ℕ} {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} {h : Pt E g → ℝ}, IsPeriodMap B τ → ContDiffOn ℝ ∞ h (cov B g) → (∀ P ∈ cov B g, 0 < h P) → ∀ (β : Fin n → E) (u : ℝ) (f : (Fin g → ℂ) → Ext (n + n + g)), ContDiff ℝ ∞ f → ∀ (b : E), b ∈ B → ∀ (z : Fin g → ℂ), DifferentiableAt ℝ (superconn τ h β u fun P => f P.2) (b, z) := by
  intro E _ _ _ g n B τ h hτ hh hpos β u f hf b hb z
  have hU := GlobalTheory.TorsionForm.SuperconnSmooth.isOpen_cov (g := g) hτ
  have hs : ContDiffOn ℝ ∞ (fun P : Pt E g => f P.2) (cov B g) :=
    (hf.comp contDiff_snd).contDiffOn
  have hc := GlobalTheory.TorsionForm.SuperconnSmooth.superconn_contDiffOn E g n B τ h β u _ hτ hh hpos hs
  have hmem : ((b, z) : Pt E g) ∈ cov B g := by
    simp [cov, hb]
  exact (hc.contDiffAt (hU.mem_nhds hmem)).differentiableAt (by simp)
end GlobalTheory.SuperconnFibreDiff
