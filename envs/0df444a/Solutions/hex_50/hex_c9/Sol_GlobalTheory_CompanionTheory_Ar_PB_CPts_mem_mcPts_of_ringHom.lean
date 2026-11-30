-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.CPts.mem_mcPts_of_ringHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:33:07.478285+00:00
-- url     : https://prove2.me/submissions/0d3d6c25-d91d-4a3b-ab62-4fc7ba8cd0d8

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_b5.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishingStatement
import Definitions.hex_a3.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AevalNeZeroOfNotMem
import Definitions.hex_5b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsValueAtOfTorus
import Definitions.hex_76.hex_f8.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_FiniteEtaleSurjectiveOfPullback
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_2c.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChartNormPtsA
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
import Definitions.hex_5a.hex_63.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorSumIdentityBaseChangeStatement
import Definitions.hex_79.hex_43.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagValuationNormalizationStatement
import Definitions.hex_4f.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ValuationRingExtensionSpecializationStatement
import Definitions.hex_fc.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_StepRowsInverseNonzeroEntryStatement
import Definitions.hex_1b.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenericFlagAlgebraicallyIndependentStatement
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_a6.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_PB_form_mem_mCoordIdeal_iff
import Theorems.hex_5d.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_isMultiHomogIdeal_e52032a6c383
import Theorems.hex_8f.hex_de.Thm_P2M_GroundTheory_Heights__Heights_Inter_ChartNormPts_aeval_smul_homog_55357c1b3f89
import Theorems.hex_53.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_eval_smul_homog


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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CPts
open GlobalTheory.CompanionTheory.Ar.PB.ValRing
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.PB.CPts
theorem _root_.solution {L R : Type} [Field L] [CommRing R] (i : R →+* L) (hi : Function.Injective i)
    (ρ : R →+* ℂ) (a : (Σ k, ι k) → L) (s : (Σ k, ι k) → R) (e : K → L) (t : K → ℂ) (zt : (Σ k, ι k) → ℂ)
    (hzt : ∀ k, ∃ i, zt ⟨k, i⟩ ≠ 0) (he : ∀ k, e k ≠ 0) (ht : ∀ k, t k ≠ 0) (has : ∀ q, a q = e q.1 * i (s q))
    (hv : ∀ q, ρ (s q) = t q.1 * zt q) : zt ∈ mcPts (mCoordIdeal a) := by
  refine ⟨hzt, fun f hf => ?_⟩
  obtain ⟨T, hT, hE⟩ := GroundTheory.Heights₂.Heights.CoordinateConeArithVar.isMultiHomogIdeal a
  rw [hE] at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨d, hd⟩ := hT g hg
    have h0 : aeval a g = 0 :=
      (GlobalTheory.CompanionTheory.Ar.PB.form_mem_mCoordIdeal_iff a hd).1 (by rw [hE]; exact Ideal.subset_span hg)
    have ha : a = fun p => e p.1 * i (s p) := funext has
    have h1 : aeval (fun p => i (s p)) g = 0 := by
      have h := GroundTheory.Heights₂.Heights.Inter.ChartNormPts.aeval_smul_homog g d hd e fun p => i (s p)
      rw [← ha, h0] at h
      have hne : (∏ k, e k ^ d k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (he k)
      exact (mul_eq_zero.1 h.symm).resolve_left hne
    have comp : ∀ {R' R'' : Type} [CommRing R'] [CommRing R''] (φ : R' →+* R'') (w : (Σ k, ι k) → R') (f : MRing ι),
        aeval (fun p => φ (w p)) f = φ (aeval w f) := by
      intro R' R'' _ _ φ w f
      induction f using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p n hp => simp only [map_mul, hp, aeval_X]
    have h2 : aeval s g = 0 := hi (by rw [← comp, h1, map_zero])
    have h3 : eval (fun p => t p.1 * zt p) (map (Int.castRingHom ℂ) g) = 0 := by
      have : aeval (fun p => ρ (s p)) g = 0 := by rw [comp, h2, map_zero]
      rw [funext hv, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map] at this
      simpa using this
    rw [ReciprocityTheory.ChartRestriction.G.Geo.eval_smul_homog g d hd t zt] at h3
    have hne : (∏ k, t k ^ d k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (ht k)
    exact (mul_eq_zero.1 h3).resolve_left hne
  | zero => simp
  | add x y _ _ hx hy => simp [map_add, hx, hy]
  | smul r x _ hx => simp [smul_eq_mul, map_mul, hx]
end GlobalTheory.CompanionTheory.Ar.PB.CPts
