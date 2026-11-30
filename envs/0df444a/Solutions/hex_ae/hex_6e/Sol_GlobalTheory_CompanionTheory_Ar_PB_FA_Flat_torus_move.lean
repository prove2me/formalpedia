-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FA.Flat.torus_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:33:30.450916+00:00
-- url     : https://prove2.me/submissions/0d8f025f-ea1c-4a02-bfbf-91dcccd97b09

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
import Theorems.hex_4c.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_Flat_dy_eq_zero
import Theorems.hex_02.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_Flat_sameOrbit_trans
import Theorems.hex_63.hex_48.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_BlockPot_refNorm_block
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_5d.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_isMultiHomogIdeal_e52032a6c383
import Theorems.hex_52.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_fsHerm_h_2fda21fa2b8a
import Theorems.hex_21.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mem_mcPts_of_sameOrbit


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
    {Kk : Type} [Fintype Kk] {ιk : Kk → Type} [∀ k, Fintype (ιk k)] {κ : Kk → K} {v : (Σ k, ιk k) → (Σ k, ι k)}
    (hb : IsBlockMap κ v) (hr : ∀ k, (∀ p', M.blk p' ≠ some k) → k ∈ Set.range κ) {e : ℕ}
    (R : AnLogRes (mCoordIdeal (y ∘ v)) ⊤ e) (pr : R.X → BM.Rb.X) (ph : R.X → ℝ)
    (H1 : ∀ x, ∃ z ∈ mcPts (mCoordIdeal y), z ∘ v = R.lift x x ∧
      SameOrbit (basePart M.blk z) (BM.Rb.lift (pr x) (pr x)))
    (H2 : ∀ x, pr x ∉ bdry BM.s → ∀ z ∈ mcPts (mCoordIdeal y), z ∘ v = R.lift x x →
      Real.log ((BM.hom p).h z) = Real.log ((fsHerm ι (M.dy p)).h z) + ph x)
    {x₀ t : R.X} (ht : t ∈ R.U x₀) (hbd : pr t ∉ bdry BM.s) :
    ∃ z₁ ∈ mcPts (mCoordIdeal y), z₁ ∘ v = R.lift x₀ t ∧ SameOrbit (basePart M.blk z₁) (BM.Rb.lift (pr t) (pr t)) ∧
      Real.log (refNorm (fun k => M.dy p (κ k)) (R.lift x₀ t)) + ph t = Real.log ((BM.hom p).h z₁) := by
  obtain ⟨z, hz, hzv, ho⟩ := H1 t
  obtain ⟨c, hc, ec⟩ := R.compat x₀ t t ⟨ht, R.mem_U t⟩
  set ct : K → ℂ := Function.extend κ c 1 with hct
  have hκ : ∀ k, ct (κ k) = c k := fun k => hb.1.extend_apply _ _ _
  have hct0 : ∀ k, ct k ≠ 0 := by
    intro k
    by_cases hk : ∃ k', κ k' = k
    · obtain ⟨k', rfl⟩ := hk
      rw [hκ]
      exact hc k'
    · rw [hct, Function.extend_apply' _ _ _ hk]
      exact one_ne_zero
  have hm : (fun q => ct q.1 * z q) ∈ mcPts (mCoordIdeal y) :=
    mem_mcPts_of_sameOrbit (CoordinateConeArithVar.isMultiHomogIdeal y) ⟨ct, hct0, rfl⟩ hz
  have hv : (fun q => ct q.1 * z q) ∘ v = R.lift x₀ t := by
    funext q
    have e1 := congrFun ec q
    have e2 := congrFun hzv q
    simp only [Function.comp_apply] at e2 ⊢
    rw [e1, hb.2.2.1 q, hκ, e2]
  have ha : ∀ k, k ∉ Set.range κ → M.dy p k = 0 := fun k hk => dy_eq_zero M hN fun h => hk (hr k h)
  refine ⟨fun q => ct q.1 * z q, hm, hv, sameOrbit_trans ⟨fun k => ct k.1, fun k => hct0 _, rfl⟩ ho, ?_⟩
  have e1 : refNorm (fun k => M.dy p (κ k)) (R.lift x₀ t) = refNorm (M.dy p) fun q => ct q.1 * z q := by
    rw [← hv]
    exact (BlockPot.refNorm_block hb ha _).symm
  have e2 : refNorm (M.dy p) (fun q => ct q.1 * z q) = (∏ k, ‖ct k‖ ^ M.dy p k) * refNorm (M.dy p) z :=
    refNorm_smul _ ct z
  have e3 := (BM.hom p).smul ct z hct0
  rw [BM.hom_deg] at e3
  have hP : (∏ k, ‖ct k‖ ^ M.dy p k) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (norm_ne_zero_iff.2 (hct0 k))
  rw [e1, e2, e3, Real.log_mul hP (refNorm_pos _ hz.1).ne', Real.log_mul hP ((BM.hom p).pos z hz.1).ne',
    H2 t hbd z hz hzv, fsHerm_h]
  ring
end GlobalTheory.CompanionTheory.Ar.PB.FA.Flat
