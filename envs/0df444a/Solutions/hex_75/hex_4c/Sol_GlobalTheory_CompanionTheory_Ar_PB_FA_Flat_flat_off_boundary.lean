-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FA.Flat.flat_off_boundary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:01:11.795331+00:00
-- url     : https://prove2.me/submissions/6154168d-c274-4fec-9f9c-75a1a18a5922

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
import Theorems.hex_3a.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_Flat_levi_log_norm
import Theorems.hex_b1.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_Flat_local_log_norm
import Theorems.hex_80.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_inv
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr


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
namespace GlobalTheory.CompanionTheory.Ar.PB.FA.Flat
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ]
    (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n : ℕ)
    (BM : BaseMetric M n) (p : Ψ × Fin N), (p.2 : ℕ) + 1 = N → ∀ (Kk : Type) [Fintype Kk] (ιk : Kk → Type)
    [∀ k, Fintype (ιk k)] (κ : Kk → K) (v : (Σ k, ιk k) → (Σ k, ι k)), IsBlockMap κ v →
    (∀ k, (∀ p', M.blk p' ≠ some k) → k ∈ Set.range κ) →
    ∀ (e : ℕ) (R : AnLogRes (mCoordIdeal (y ∘ v)) ⊤ e) (pr : R.X → BM.Rb.X) (hp : HoloMap R.A BM.Rb.A pr)
      (ph : R.X → ℝ),
    (∀ x, ∃ z ∈ mcPts (mCoordIdeal y), z ∘ v = R.lift x x ∧ SameOrbit (basePart M.blk z) (BM.Rb.lift (pr x) (pr x))) →
    (∀ x, pr x ∉ bdry BM.s → ∀ z ∈ mcPts (mCoordIdeal y), z ∘ v = R.lift x x →
      Real.log ((BM.hom p).h z) = Real.log ((fsHerm ι (M.dy p)).h z) + ph x) →
    IsPshOn R.A (bdry fun x y => BM.s (pr x) (pr y))ᶜ
        (potOf R (fsHerm ιk fun k => M.dy p (κ k)) + LocPot.ofFun ph) ∧
      IsPshOn R.A (bdry fun x y => BM.s (pr x) (pr y))ᶜ
        ((potOf R (fsHerm ιk fun k => M.dy p (κ k)) + LocPot.ofFun ph).rsmul (-1)) := by
  intro K _ ι _ Φ _ y Ψ _ _ N j M n BM p hN Kk _ ιk _ κ v hb hr e R pr hp ph H1 H2
  have key : ∀ (x₀ : R.X) (c : Fin R.A.n) (u : Fin e → ℂ), u ∈ (R.A.chart c).target →
      (R.A.chart c).symm u ∈ R.U x₀ → (R.A.chart c).symm u ∉ bdry (fun x y => BM.s (pr x) (pr y)) →
      ∃ G : (Fin e → ℂ) → ℂ, AnalyticAt ℂ G u ∧ G u ≠ 0 ∧
        (fun t => Real.log (refNorm (fun k => M.dy p (κ k)) (R.lift x₀ ((R.A.chart c).symm t))) +
          ph ((R.A.chart c).symm t)) =ᶠ[𝓝 u] fun t => Real.log ‖G t‖ := by
    intro x₀ c u hu h1 h2
    obtain ⟨W, H, oW, mW, HW, nW, eW⟩ := local_log_norm BM hN hb hr R pr hp ph H1 H2 h1 h2
    refine ⟨H ∘ (R.A.chart c).symm, HW c u ⟨hu, mW⟩, nW _ mW, ?_⟩
    filter_upwards [((R.A.chart c).isOpen_inter_preimage_symm oW).mem_nhds ⟨hu, mW⟩] with t ht
    exact eW _ ht.2
  constructor
  · intro x₀ c u hu w
    obtain ⟨G, hG, hG0, hE⟩ := key x₀ c u hu.1 hu.2.1.1 hu.2.2
    refine (levi_congr (φ := (potOf R (fsHerm ιk fun k => M.dy p (κ k)) + LocPot.ofFun ph).φ x₀ ∘
      (R.A.chart c).symm) hE w).trans_ge ?_
    rw [levi_log_norm hG hG0]
  · intro x₀ c u hu w
    obtain ⟨G, hG, hG0, hE⟩ := key x₀ c u hu.1 hu.2.1.1 hu.2.2
    have hE' : ((potOf R (fsHerm ιk fun k => M.dy p (κ k)) + LocPot.ofFun ph).rsmul (-1)).φ x₀ ∘
        (R.A.chart c).symm =ᶠ[𝓝 u] fun t => Real.log ‖(G t)⁻¹‖ := by
      filter_upwards [hE] with t ht
      have ht' : ((potOf R (fsHerm ιk fun k => M.dy p (κ k)) + LocPot.ofFun ph).rsmul (-1)).φ x₀
          ((R.A.chart c).symm t) = -1 * (Real.log (refNorm (fun k => M.dy p (κ k)) (R.lift x₀ ((R.A.chart c).symm t))) +
            ph ((R.A.chart c).symm t)) := rfl
      rw [Function.comp_apply, ht', ht, norm_inv, Real.log_inv]
      ring
    rw [levi_congr hE' w, levi_log_norm (G := fun t => (G t)⁻¹) (hG.inv hG0) (inv_ne_zero hG0)]
end GlobalTheory.CompanionTheory.Ar.PB.FA.Flat
