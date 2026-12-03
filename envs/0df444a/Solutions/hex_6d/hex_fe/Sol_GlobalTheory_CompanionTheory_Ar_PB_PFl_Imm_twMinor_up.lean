-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.PFl.Imm.twMinor_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:02:55.637782+00:00
-- url     : https://prove2.me/submissions/3a72555b-3948-4fa0-b1bb-9826009e9ff9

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
import Theorems.hex_9b.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_upV_apply
import Theorems.hex_1e.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Imm_twMinor_eq
import Theorems.hex_4c.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Read_twMinor_eq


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
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
  {Kk : Type} [Fintype Kk] {ιk : Kk → Type} [∀ k, Fintype (ιk k)]
namespace GlobalTheory.CompanionTheory.Ar.PB.PFl.Imm
theorem _root_.solution (M : FlagModel y Ψ N j) (F : FrameData ι Ψ N M.Ω M.blk) (zb : (Σ k, baseIdx ι M.blk k) → ℂ)
    (i : Fin N) {κ : Kk → K} {v : (Σ k, ιk k) → (Σ k, ι k)} (hinj : Function.Injective v) {k₂ : Kk}
    (σ : ιk k₂ ≃ ι (κ k₂)) (hσ : ∀ m, v ⟨k₂, m⟩ = ⟨κ k₂, σ m⟩) (g : Matrix (Fin N) (Fin N) ℂ)
    (z : (Σ k, ιk k) → ℂ) (J : Finset (Fin N)) :
    twMinor M F zb i (κ k₂) g (upV v z) J = ∑ m, twC M F zb i (κ k₂) g J (σ m) * z ⟨k₂, m⟩ := by
  rw [twMinor_eq, ← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e : upV v z ⟨κ k₂, σ m⟩ = z ⟨k₂, m⟩ := by
    rw [← hσ m]
    exact upV_apply hinj z _
  rw [e]
  rfl
end GlobalTheory.CompanionTheory.Ar.PB.PFl.Imm
