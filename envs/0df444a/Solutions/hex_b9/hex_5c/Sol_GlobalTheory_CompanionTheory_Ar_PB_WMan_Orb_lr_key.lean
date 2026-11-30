-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WMan.Orb.lr_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:49:54.157132+00:00
-- url     : https://prove2.me/submissions/c98938e1-62d4-49b2-841a-04bc014d7893

import Mathlib
import Definitions.hex_35.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBaseChart
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_5b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsValueAtOfTorus
import Definitions.hex_82.hex_42.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartSeventh
import Theorems.hex_2a.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Orb_twMinor_scale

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WMan GlobalTheory.CompanionTheory.Ar.PB.WMan.Orb
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.WMan.Orb
theorem _root_.solution (M : FlagModel y Ψ N j) (F : FrameData ι Ψ N M.Ω M.blk) {zb zb' : (Σ k, baseIdx ι M.blk k) → ℂ}
    (hv : ∀ s, valAt M.x s zb' = valAt M.x s zb) (g : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) (k : K)
    {u u' : (Σ k, ι k) → ℂ} {t : ℂ} (ht : t ≠ 0) (hu : ∀ m : ι k, u' ⟨k, m⟩ = t * u ⟨k, m⟩) (J J' : Finset (Fin N)) :
    twMinor M F zb' i k g u' J / twMinor M F zb' i k g u' J' = twMinor M F zb i k g u J / twMinor M F zb i k g u J' := by
  rw [twMinor_scale M F hv i k g hu J, twMinor_scale M F hv i k g hu J']
  exact mul_div_mul_left _ _ ht
end GlobalTheory.CompanionTheory.Ar.PB.WMan.Orb
