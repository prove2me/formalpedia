-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.PFl.Imm.block_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T04:04:24.84015+00:00
-- url     : https://prove2.me/submissions/1dbd7008-b287-48d3-9e4c-7bd301e6ae26

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_77.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UpVApply
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_aa.hex_45.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalResolutionOpenStatement
import Definitions.hex_b8.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalIntegrabilityStatement
import Definitions.hex_e5.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PMatStepColsEntryStatement
import Definitions.hex_2b.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJLowerUniSwapStatement
import Definitions.hex_03.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartNinth
import Definitions.hex_3a.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartImmersion
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
open GlobalTheory.CompanionTheory.Ar.PB.PFl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.PFl GlobalTheory.CompanionTheory.Ar.PB.PFl.Imm
open GlobalTheory.CompanionTheory.Ar.PB.WMan.Imm
variable {K : Type} {ι : K → Type} {Kk : Type} {ιk : Kk → Type}
namespace GlobalTheory.CompanionTheory.Ar.PB.PFl.Imm
theorem _root_.solution {κ : Kk → K} {v : (Σ k, ιk k) → (Σ k, ι k)} (hv : IsBlockMap κ v) (k₂ : Kk) :
    ∃ σ : ιk k₂ ≃ ι (κ k₂), ∀ m, v ⟨k₂, m⟩ = ⟨κ k₂, σ m⟩ := by
  have h1 : ∀ m, ∃ m', v ⟨k₂, m⟩ = ⟨κ k₂, m'⟩ := fun m => by
    rcases e : v ⟨k₂, m⟩ with ⟨a, m'⟩
    have ha : a = κ k₂ := by
      have := hv.2.2.1 ⟨k₂, m⟩
      rw [e] at this
      exact this
    subst ha
    exact ⟨m', rfl⟩
  choose σ hσ using h1
  have inj : Function.Injective σ := fun m₁ m₂ e => by
    have e1 : v ⟨k₂, m₁⟩ = v ⟨k₂, m₂⟩ := by rw [hσ, hσ, e]
    exact eq_of_heq (Sigma.mk.inj_iff.1 (hv.2.1 e1)).2
  have surj : Function.Surjective σ := fun m => by
    obtain ⟨⟨k', m'⟩, e⟩ := hv.2.2.2 ⟨κ k₂, m⟩ ⟨k₂, rfl⟩
    have hk : k' = k₂ := hv.1 (by
      have := hv.2.2.1 ⟨k', m'⟩
      rw [e] at this
      exact this.symm)
    subst hk
    refine ⟨m', ?_⟩
    rw [hσ] at e
    exact eq_of_heq (Sigma.mk.inj_iff.1 e).2
  exact ⟨Equiv.ofBijective σ ⟨inj, surj⟩, hσ⟩
end GlobalTheory.CompanionTheory.Ar.PB.PFl.Imm
