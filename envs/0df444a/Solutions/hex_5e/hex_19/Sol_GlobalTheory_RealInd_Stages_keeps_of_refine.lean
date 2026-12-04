-- Prove2me | solution 1 for GlobalTheory.RealInd.Stages.keeps_of_refine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:30:37.44006+00:00
-- url     : https://prove2.me/submissions/8e2e3015-fd4a-47c8-b94f-e98bc0c30cf1

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Definitions.hex_d0.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrOfNotMem
import Definitions.hex_3a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitTorusRefinedFlag
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
open GlobalTheory.RealInd.Stages Finset GlobalTheory.FlagMeas Formalism.REAL
open GlobalTheory GlobalTheory.RealInd GlobalTheory.RealInd.Stages
namespace GlobalTheory.RealInd.Stages
theorem _root_.solution {n a b : ℕ} {W : Flag n a} {W' : Flag n b} {β : Fin b → Fin a}
    {p : Fin (a + 1) → Fin (b + 1)} (hW' : Monotone W') (hp : ∀ i, W' (p i) = W i)
    (hl : W' (Fin.last b) = W (Fin.last a))
    (hβ : ∀ l i, β l = i ↔ p i.castSucc ≤ l.castSucc ∧ l.castSucc < p i.succ)
    {g : Matrix (Fin n) (Fin n) ℂ} {c : Fin a → ℂ}
    (hstep : ∀ i : Fin a, ∀ y ∈ W i.succ, g *ᵥ y - c i • y ∈ W i.castSucc)
    (hlast : ∀ y ∈ W (Fin.last a), g *ᵥ y ∈ W (Fin.last a)) :
    ∀ l, ∀ y ∈ W' l, g *ᵥ y ∈ W' l := by
  intro l
  induction l using Fin.lastCases with
  | last => rw [hl]; exact hlast
  | cast l =>
    intro y hy
    obtain ⟨h1, h2⟩ := (hβ l (β l)).1 rfl
    have hy' : y ∈ W (β l).succ := by
      rw [← hp]; exact hW' h2.le hy
    have hs : g *ᵥ y - c (β l) • y ∈ W' l.castSucc := hW' h1 ((hp _).symm ▸ hstep _ y hy')
    have := (W' _).add_mem hs ((W' _).smul_mem (c (β l)) hy)
    rwa [sub_add_cancel] at this
end GlobalTheory.RealInd.Stages
