-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FA.Flat.base_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:49:57.041132+00:00
-- url     : https://prove2.me/submissions/c405d0ae-8bd2-4826-a9ed-9dbff96a8df0

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_7f.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PartialFlagBlocks
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPotentialBlockDecomposition
import Definitions.hex_c6.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SamePotBlock
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_a2.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedC
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_94.hex_24.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EvalNeZeroOfNotMem
import Theorems.hex_45.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_Flat_blk_none_of_top
import Theorems.hex_3b.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_Flat_blockPot_top
import Theorems.hex_b1.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_Flat_val_local
import Theorems.hex_ef.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_Flat_exists_nhd_off_bdry
import Theorems.hex_16.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_Flat_holoOn_det
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FA GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FA GlobalTheory.CompanionTheory.Ar.PB.FA.Flat
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ]
  {y : (Σ k, ι k) → Φ} {Ψ : Type} {N j : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.FA.Flat
theorem _root_.solution {M : FlagModel y Ψ N j} {n : ℕ} (BM : BaseMetric M n) {p : Ψ × Fin N} (hN : (p.2 : ℕ) + 1 = N)
    {b₀ : BM.Rb.X} (hb₀ : b₀ ∉ bdry BM.s) :
    ∃ (l : Fin BM.q) (V : Set BM.Rb.X) (f : BM.Rb.X → ℂ), IsOpen V ∧ b₀ ∈ V ∧ V ⊆ BM.O l \ bdry BM.s ∧
      BM.Rb.A.HoloOn V f ∧ (∀ b ∈ V, f b ≠ 0) ∧ ∀ b ∈ V, ∀ z, SameOrbit z (BM.Rb.lift b b) →
        blockPot j p.2 (BM.G l p.1 b) 1 - Real.log ‖valAt M.x ((BM.F l).υ p) z‖ = Real.log ‖f b‖ := by
  obtain ⟨l, hl⟩ := BM.O_cover b₀
  have hbl : b₀ ∈ BM.O l \ bdry BM.s := ⟨hl, hb₀⟩
  have hnone := blk_none_of_top M hN
  obtain ⟨h0, h1, h2⟩ := (BM.good l b₀ hl).2.2 p hnone
  obtain ⟨V₁, f₁, o₁, m₁, H₁, n₁, e₁⟩ := val_local BM.Rb b₀ h0 h1 h2
  obtain ⟨V₂, Pi, m₂, o₂, H₂, P₂⟩ := BM.period l b₀ hbl
  obtain ⟨V₃, o₃, m₃, s₃⟩ := exists_nhd_off_bdry BM.sec hb₀
  have hsub : V₁ ∩ V₂ ∩ V₃ ∩ BM.O l ⊆ BM.O l \ bdry BM.s := fun b hb => ⟨hb.2, s₃ hb.1.2⟩
  have hdet := holoOn_det (H₂ p.1)
  refine ⟨l, V₁ ∩ V₂ ∩ V₃ ∩ BM.O l, fun b => (Pi p.1 b).det / f₁ b, ((o₁.inter o₂).inter o₃).inter (BM.O_open l),
    ⟨⟨⟨m₁, m₂⟩, m₃⟩, hl⟩, hsub, ?_, ?_, ?_⟩
  · intro c u hu
    have hu₁ : (BM.Rb.A.chart c).symm u ∈ V₁ := hu.2.1.1.1
    have hu₂ : (BM.Rb.A.chart c).symm u ∈ V₂ := hu.2.1.1.2
    exact (hdet c u ⟨hu.1, hu₂⟩).div (H₁ c u ⟨hu.1, hu₁⟩) (n₁ _ hu₁)
  · intro b hb
    exact div_ne_zero (P₂ p.1 b hb.1.1.2).1.1.ne_zero (n₁ b hb.1.1.1)
  · intro b hb z hz
    have hbG := BM.G_pos l p.1 b (hsub hb)
    rw [blockPot_top M.j_le p.2 hN (P₂ p.1 b hb.1.1.2) hbG.1 hbG.2, e₁ b hb.1.1.1 z hz, norm_div,
      Real.log_div (norm_ne_zero_iff.2 (P₂ p.1 b hb.1.1.2).1.1.ne_zero) (norm_ne_zero_iff.2 (n₁ b hb.1.1.1))]
end GlobalTheory.CompanionTheory.Ar.PB.FA.Flat
