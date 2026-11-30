-- Prove2me | solution 1 for GlobalTheory.integrableOn_fundamentalDomain_of_periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:14:09.82844+00:00
-- url     : https://prove2.me/submissions/bae5d1a6-f10b-4dab-9b8e-1fca139c7d10

import Mathlib
import Definitions.hex_70.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicContinuousIntegrableDomain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (g : ℕ) (Λ : Submodule ℤ (Fin g → ℂ)) [DiscreteTopology Λ] (F : (Fin g → ℂ) → ℝ)
      (Fd : Set (Fin g → ℂ)), Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤ → Continuous F →
      (∀ (l : Λ) z, F (z + l) = F z) → IsAddFundamentalDomain Λ Fd volume →
      IntegrableOn F Fd volume := by
  intro g Λ _ F Fd hspan hF hper hFd
  haveI : IsZLattice ℝ Λ := ⟨hspan⟩
  haveI : MeasurableVAdd Λ (Fin g → ℂ) :=
    (inferInstance : MeasurableVAdd Λ.toAddSubgroup (Fin g → ℂ))
  haveI : VAddInvariantMeasure Λ (Fin g → ℂ) volume :=
    (inferInstance : VAddInvariantMeasure Λ.toAddSubgroup (Fin g → ℂ) volume)
  let b := Module.Free.chooseBasis ℤ Λ
  have hP := ZLattice.isAddFundamentalDomain b (volume : Measure (Fin g → ℂ))
  have hinv : ∀ (l : Λ) (x : Fin g → ℂ), F (l +ᵥ x) = F x := by
    intro l x
    rw [Submodule.vadd_def, vadd_eq_add, add_comm]
    exact hper l x
  rw [hFd.integrableOn_iff hP hinv]
  have hbdd := ZSpan.fundamentalDomain_isBounded (b.ofZLatticeBasis ℝ)
  have hcpt : IsCompact (closure (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ))) :=
    hbdd.isCompact_closure
  exact (hF.continuousOn.integrableOn_compact hcpt).mono_set subset_closure
end GlobalTheory
