-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.PFl.Fwd.ratio_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:49:27.938615+00:00
-- url     : https://prove2.me/submissions/bf00d2f4-1524-4cb7-ab18-f89b62fdabeb

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_77.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UpVApply
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_d4.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockMapFrameRestrictionRegular
import Theorems.hex_2c.hex_5b.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_Fwd_exists_pre
import Theorems.hex_eb.hex_4d.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_isValueAt_ratio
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
theorem _root_.solution {κ : Kk → K} {v : (Σ k, ιk k) → Σ k, ι k} (hb : IsBlockMap κ v) {z : (Σ k, ιk k) → ℂ} {k₁ : Kk}
    {m c : ι (κ k₁)} (hy : y ⟨κ k₁, c⟩ ≠ 0) (hz : upV v z ⟨κ k₁, c⟩ ≠ 0) :
    IsValueAt (y ∘ v) (y ⟨κ k₁, m⟩ / y ⟨κ k₁, c⟩) z (upV v z ⟨κ k₁, m⟩ / upV v z ⟨κ k₁, c⟩) := by
  obtain ⟨im, hm⟩ := exists_pre hb k₁ m
  obtain ⟨ic, hc⟩ := exists_pre hb k₁ c
  rw [← hc] at hy hz ⊢
  rw [← hm]
  rw [upV_apply hb.2.1] at hz ⊢
  rw [upV_apply hb.2.1]
  exact isValueAt_ratio (y := y ∘ v) hy hz
end GlobalTheory.CompanionTheory.Ar.PB.PFl.Fwd
