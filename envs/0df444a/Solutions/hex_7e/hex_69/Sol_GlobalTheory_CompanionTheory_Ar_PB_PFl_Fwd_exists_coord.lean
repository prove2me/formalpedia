-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.PFl.Fwd.exists_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:34:36.740226+00:00
-- url     : https://prove2.me/submissions/53650e30-956e-4c59-9b65-418e90097582

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_77.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UpVApply
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_d4.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockMapFrameRestrictionRegular
import Theorems.hex_e9.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_coord_ne
import Theorems.hex_9b.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_upV_apply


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.PFl GlobalTheory.CompanionTheory.Ar.PB.PFl.Fwd
open GlobalTheory.CompanionTheory.Ar.PB.CPts GlobalTheory.CompanionTheory.Ar.PB.ValRing
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
  {Kk : Type} [Fintype Kk] {ιk : Kk → Type} [∀ k, Fintype (ιk k)]
namespace GlobalTheory.CompanionTheory.Ar.PB.PFl.Fwd
theorem _root_.solution {κ : Kk → K} {v : (Σ k, ιk k) → Σ k, ι k} (hb : IsBlockMap κ v) {z : (Σ k, ιk k) → ℂ}
    (hz : z ∈ mcPts (mCoordIdeal (y ∘ v))) (k₁ : Kk) :
    ∃ c : ι (κ k₁), upV v z ⟨κ k₁, c⟩ ≠ 0 ∧ y ⟨κ k₁, c⟩ ≠ 0 := by
  obtain ⟨c₁, hc₁⟩ := hz.1 k₁
  have hy : (y ∘ v) ⟨k₁, c₁⟩ ≠ 0 := coord_ne hz hc₁
  have hex : ∃ c : ι (κ k₁), v ⟨k₁, c₁⟩ = ⟨κ k₁, c⟩ := by
    rcases hq : v ⟨k₁, c₁⟩ with ⟨kq, c⟩
    have h1 : kq = κ k₁ := by
      have h2 := hb.2.2.1 ⟨k₁, c₁⟩
      rw [hq] at h2
      exact h2
    subst h1
    exact ⟨c, rfl⟩
  obtain ⟨c, hc⟩ := hex
  refine ⟨c, ?_, ?_⟩
  · rw [← hc, upV_apply hb.2.1]
    exact hc₁
  · rw [← hc]
    exact hy
end GlobalTheory.CompanionTheory.Ar.PB.PFl.Fwd
