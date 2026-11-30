-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FA.Flat.local_log_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:00:01.016191+00:00
-- url     : https://prove2.me/submissions/b6fd644c-56df-48ef-9039-c463abb8eba5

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
import Theorems.hex_8e.hex_2b.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_Flat_base_flat
import Theorems.hex_c7.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_Flat_coord_ne
import Theorems.hex_c1.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_Flat_log_hom_eq
import Theorems.hex_ae.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_Flat_torus_move
import Theorems.hex_5c.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_BlockPot_continuousAt_of_holoOn
import Theorems.hex_d6.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_BlockPot_holoOn_comp
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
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
theorem _root_.solution {M : FlagModel y Ψ N j} {n : ℕ} (BM : BaseMetric M n) {p : Ψ × Fin N}
    (hN : (p.2 : ℕ) + 1 = N) {Kk : Type} [Fintype Kk] {ιk : Kk → Type} [∀ k, Fintype (ιk k)] {κ : Kk → K}
    {v : (Σ k, ιk k) → (Σ k, ι k)} (hb : IsBlockMap κ v) (hr : ∀ k, (∀ p', M.blk p' ≠ some k) → k ∈ Set.range κ)
    {e : ℕ} (R : AnLogRes (mCoordIdeal (y ∘ v)) ⊤ e) (pr : R.X → BM.Rb.X) (hp : HoloMap R.A BM.Rb.A pr)
    (ph : R.X → ℝ)
    (H1 : ∀ x, ∃ z ∈ mcPts (mCoordIdeal y), z ∘ v = R.lift x x ∧
      SameOrbit (basePart M.blk z) (BM.Rb.lift (pr x) (pr x)))
    (H2 : ∀ x, pr x ∉ bdry BM.s → ∀ z ∈ mcPts (mCoordIdeal y), z ∘ v = R.lift x x →
      Real.log ((BM.hom p).h z) = Real.log ((fsHerm ι (M.dy p)).h z) + ph x)
    {x₀ t₀ : R.X} (ht₀ : t₀ ∈ R.U x₀) (hbd : pr t₀ ∉ bdry BM.s) :
    ∃ (W : Set R.X) (H : R.X → ℂ), IsOpen W ∧ t₀ ∈ W ∧ R.A.HoloOn W H ∧ (∀ t ∈ W, H t ≠ 0) ∧
      ∀ t ∈ W, Real.log (refNorm (fun k => M.dy p (κ k)) (R.lift x₀ t)) + ph t = Real.log ‖H t‖ := by
  obtain ⟨l, V, f, oV, mV, sV, HV, nV, eV⟩ := base_flat BM hN hbd

  have hw : ∀ k : NonPluckerBlocks M.blk, ∃ q, v q = ⟨k.1, (BM.F l).c k⟩ := fun k => hb.2.2.2 _ (hr k.1 k.2)
  choose w hw using hw
  have hE : ∀ k, R.A.HoloOn (R.U x₀) fun t => R.lift x₀ t (w k) := fun k => R.holo x₀ (w k)
  have hO : ∀ k, IsOpen (R.U x₀ ∩ (fun t => R.lift x₀ t (w k)) ⁻¹' {0}ᶜ) := fun k =>
    ContinuousOn.isOpen_inter_preimage (fun t ht => (BlockPot.continuousAt_of_holoOn (hE k) ht).continuousWithinAt)
      (R.isOpen_U x₀) isOpen_compl_singleton
  set W₀ : Set R.X := R.U x₀ ∩ pr ⁻¹' V with hW₀
  set W : Set R.X := W₀ ∩ ⋂ k, (R.U x₀ ∩ (fun t => R.lift x₀ t (w k)) ⁻¹' {0}ᶜ) with hW
  have oW : IsOpen W := ((R.isOpen_U x₀).inter (oV.preimage hp.1)).inter (isOpen_iInter_of_finite hO)
  have hbase : ∀ t ∈ W, ∃ z₁ ∈ mcPts (mCoordIdeal y), z₁ ∘ v = R.lift x₀ t ∧
      SameOrbit (basePart M.blk z₁) (BM.Rb.lift (pr t) (pr t)) ∧
      Real.log (refNorm (fun k => M.dy p (κ k)) (R.lift x₀ t)) + ph t = Real.log ((BM.hom p).h z₁) :=
    fun t ht => torus_move BM hN hb hr R pr ph H1 H2 ht.1.1 (sV ht.1.2).2
  let ℓ : K → R.X → ℂ := fun k t => if h : ∀ p', M.blk p' ≠ some k then R.lift x₀ t (w ⟨k, h⟩) else 1
  have hℓ0 : ∀ t ∈ W, ∀ k, ℓ k t ≠ 0 := by
    intro t ht k
    simp only [ℓ]
    split_ifs with h
    · exact (Set.mem_iInter.1 ht.2 ⟨k, h⟩).2
    · exact one_ne_zero
  have hℓH : ∀ k, R.A.HoloOn W (ℓ k) := by
    intro k c u hu
    by_cases h : ∀ p', M.blk p' ≠ some k
    · have e : ℓ k ∘ (R.A.chart c).symm = (fun t => R.lift x₀ t (w ⟨k, h⟩)) ∘ (R.A.chart c).symm := by
        funext t
        simp only [ℓ, Function.comp_apply, dif_pos h]
      rw [e]
      exact hE ⟨k, h⟩ c u ⟨hu.1, hu.2.1.1⟩
    · have e : ℓ k ∘ (R.A.chart c).symm = fun _ => 1 := by
        funext t
        simp only [ℓ, Function.comp_apply, dif_neg h]
      rw [e]
      exact analyticAt_const
  have hfH : R.A.HoloOn W fun t => f (pr t) :=
    fun c u hu => BlockPot.holoOn_comp hp HV c u ⟨hu.1, hu.2.1.2⟩
  have hcz : ∀ z₁, ∀ t, z₁ ∘ v = R.lift x₀ t → ∀ k, cz M (BM.F l) z₁ k = ℓ k t := by
    intro z₁ t hz k
    simp only [cz, ℓ]
    split_ifs with h
    · rw [← hz, Function.comp_apply, hw]
    · rfl
  have mW : t₀ ∈ W := by
    refine ⟨⟨ht₀, mV⟩, Set.mem_iInter.2 fun k => ⟨ht₀, ?_⟩⟩
    obtain ⟨z₁, -, hz, ho, -⟩ := torus_move BM hN hb hr R pr ph H1 H2 ht₀ hbd
    have := coord_ne BM (sV mV).1 ho k
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
    rw [← hz, Function.comp_apply, hw]
    exact this
  refine ⟨W, fun t => (∏ k, ℓ k t ^ M.dy p k) * f (pr t), oW, mW, ?_, ?_, ?_⟩
  · intro c u hu
    refine AnalyticAt.mul (Finset.analyticAt_fun_prod _ fun k _ => ?_) (hfH c u hu)
    exact (hℓH k c u hu).zpow (hℓ0 _ hu.2 k)
  · intro t ht
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (hℓ0 t ht k)) (nV _ ht.1.2)
  · intro t ht
    obtain ⟨z₁, hz₁, hv, ho, he⟩ := hbase t ht
    obtain ⟨zb, hzb, hf⟩ := log_hom_eq BM hN (sV ht.1.2) hz₁ ho
    have hb' := eV _ ht.1.2 zb hzb
    rw [he, hf, norm_mul, norm_prod,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun k _ => norm_ne_zero_iff.2 (zpow_ne_zero _ (hℓ0 t ht k)))
        (norm_ne_zero_iff.2 (nV _ ht.1.2)),
      Real.log_prod fun k _ => norm_ne_zero_iff.2 (zpow_ne_zero _ (hℓ0 t ht k)), ← hb']
    simp only [norm_zpow, Real.log_zpow, hcz z₁ t hv]
    ring
end GlobalTheory.CompanionTheory.Ar.PB.FA.Flat
