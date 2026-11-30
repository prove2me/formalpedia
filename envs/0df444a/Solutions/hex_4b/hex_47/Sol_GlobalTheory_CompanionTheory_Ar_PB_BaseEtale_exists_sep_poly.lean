-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.BaseEtale.exists_sep_poly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:33:23.81989+00:00
-- url     : https://prove2.me/submissions/95751ce1-329c-468e-be51-bfff3eea7e04

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_5b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsValueAtOfTorus
import Definitions.hex_a3.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AevalNeZeroOfNotMem
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
import Definitions.hex_27.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticSeventh
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BaseEtale
namespace GlobalTheory.CompanionTheory.Ar.PB.BaseEtale
theorem _root_.solution {Ω : Type} [Field Ω] [CharZero Ω] {L L' : IntermediateField ℚ Ω} (hle : L ≤ L')
    (hpos : 0 < L.relfinrank L') {t : Ω} (ht : t ∈ L') :
    ∃ μ A B : Polynomial Ω, (∀ e, μ.coeff e ∈ L) ∧ (∀ e, A.coeff e ∈ L) ∧ (∀ e, B.coeff e ∈ L) ∧
      A * μ + B * Polynomial.derivative μ = 1 ∧ μ.eval t = 0 := by
  rw [IntermediateField.relfinrank_eq_finrank_of_le hle] at hpos
  have hfin : FiniteDimensional L (IntermediateField.extendScalars hle) := Module.finite_of_finrank_pos hpos
  let t' : IntermediateField.extendScalars hle := ⟨t, ht⟩
  have hi : IsIntegral L t' := IsIntegral.of_finite L t'
  have hsep : (minpoly L t').Separable := (minpoly.irreducible hi).separable
  obtain ⟨a, b, hab⟩ := hsep
  refine ⟨(minpoly L t').map (algebraMap L Ω), a.map (algebraMap L Ω), b.map (algebraMap L Ω),
    fun e => ?_, fun e => ?_, fun e => ?_, ?_, ?_⟩
  · rw [Polynomial.coeff_map]; exact SetLike.coe_mem _
  · rw [Polynomial.coeff_map]; exact SetLike.coe_mem _
  · rw [Polynomial.coeff_map]; exact SetLike.coe_mem _
  · have := congrArg (Polynomial.map (algebraMap L Ω)) hab
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.derivative_map] using this
  · have h := congrArg (algebraMap (IntermediateField.extendScalars hle) Ω) (minpoly.aeval L t')
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply] at h
    rw [Polynomial.eval_map_algebraMap]
    exact h
end GlobalTheory.CompanionTheory.Ar.PB.BaseEtale
