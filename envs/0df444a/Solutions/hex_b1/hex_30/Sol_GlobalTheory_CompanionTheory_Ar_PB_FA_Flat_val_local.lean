-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FA.Flat.val_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:33:31.887334+00:00
-- url     : https://prove2.me/submissions/7f9fb626-7a24-4b8f-89ee-a88ffab60fae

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
import Theorems.hex_1a.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_Flat_sameOrbit_symm
import Theorems.hex_02.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_Flat_sameOrbit_trans
import Theorems.hex_0b.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_Flat_eval_ne_zero_of_not_mem
import Theorems.hex_cd.hex_c9.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_Flat_aeval_ne_zero_of_eval
import Theorems.hex_f9.hex_16.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_Flat_isValueAt_of_orbit
import Theorems.hex_5c.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_BlockPot_continuousAt_of_holoOn
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_5d.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_isMultiHomogIdeal_e52032a6c383
import Theorems.hex_b3.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_mul_d91c22cfe178
import Theorems.hex_c3.hex_15.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_unique_d279c6dbe068
import Theorems.hex_3f.hex_44.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_valAt_eq_31bc992f98c6
import Theorems.hex_a6.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_Geo_holoOn_eval_lift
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
variable {Kb : Type} [Fintype Kb] {ιb : Kb → Type} [∀ k, Fintype (ιb k)] {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.PB.FA.Flat
theorem _root_.solution {n : ℕ} {x : (Σ k, ιb k) → Ω} (Rb : AnLogRes (mCoordIdeal x) ⊤ n) (b₀ : Rb.X) {s : Ω}
    (hs0 : s ≠ 0) (hs : RegAt x (mCoordIdeal (Rb.lift b₀ b₀)) s)
    (hs' : RegAt x (mCoordIdeal (Rb.lift b₀ b₀)) s⁻¹) :
    ∃ (V : Set Rb.X) (f : Rb.X → ℂ), IsOpen V ∧ b₀ ∈ V ∧ Rb.A.HoloOn V f ∧ (∀ b ∈ V, f b ≠ 0) ∧
      ∀ b ∈ V, ∀ z, SameOrbit z (Rb.lift b b) → valAt x s z = f b := by
  obtain ⟨d, g, h, hg, hh, hQ, he⟩ := hs
  obtain ⟨d', g', h', hg', hh', hQ', he'⟩ := hs'
  have hz₀ : Rb.lift b₀ b₀ ∈ mcPts (mCoordIdeal x) := Rb.mem b₀ b₀ (Rb.mem_U b₀)
  have n1 := eval_ne_zero_of_not_mem hh hQ
  have n2 := eval_ne_zero_of_not_mem hh' hQ'
  have a1 := aeval_ne_zero_of_eval hz₀ hh n1
  have a2 := aeval_ne_zero_of_eval hz₀ hh' n2
  let E : MRing ιb → Rb.X → ℂ := fun f b => eval (Rb.lift b₀ b) (map (Int.castRingHom ℂ) f)
  have hE : ∀ f, Rb.A.HoloOn (Rb.U b₀) (E f) := holoOn_eval_lift Rb b₀
  have hC : ∀ f, ContinuousOn (E f) (Rb.U b₀) := fun f b hb =>
    (BlockPot.continuousAt_of_holoOn (hE f) hb).continuousWithinAt
  have hO : ∀ f, IsOpen (Rb.U b₀ ∩ E f ⁻¹' {0}ᶜ) := fun f =>
    (hC f).isOpen_inter_preimage (Rb.isOpen_U b₀) isOpen_compl_singleton
  refine ⟨(Rb.U b₀ ∩ E h ⁻¹' {0}ᶜ) ∩ (Rb.U b₀ ∩ E h' ⁻¹' {0}ᶜ), fun b => E g b / E h b, (hO h).inter (hO h'),
    ⟨⟨Rb.mem_U b₀, n1⟩, ⟨Rb.mem_U b₀, n2⟩⟩, ?_, ?_, ?_⟩
  · intro c u hu
    exact (hE g c u ⟨hu.1, hu.2.1.1⟩).div (hE h c u ⟨hu.1, hu.2.1.1⟩) hu.2.1.2
  · rintro b ⟨⟨hb, hb1⟩, -, hb2⟩ e
    have hm := Rb.mem b₀ b hb
    have v1 : IsValueAt x s (Rb.lift b₀ b) (E g b / E h b) :=
      isValueAt_of_orbit hg hh a1 he ⟨fun _ => 1, fun _ => one_ne_zero, by simp⟩ hb1
    have v2 : IsValueAt x s⁻¹ (Rb.lift b₀ b) (E g' b / E h' b) :=
      isValueAt_of_orbit hg' hh' a2 he' ⟨fun _ => 1, fun _ => one_ne_zero, by simp⟩ hb2
    have v3 := isValueAt_mul v1 v2
    rw [mul_inv_cancel₀ hs0] at v3
    have v4 : IsValueAt x 1 (Rb.lift b₀ b) 1 :=
      ⟨d, h, h, hh, hh, a1, by rw [one_mul], hb1, (div_self hb1).symm⟩
    have := isValueAt_unique hm v3 v4
    simp only at e
    rw [e, zero_mul] at this
    exact zero_ne_one this
  · rintro b ⟨⟨hb, hb1⟩, -⟩ z hz
    have ho : SameOrbit z (Rb.lift b₀ b) :=
      sameOrbit_trans hz (sameOrbit_symm (Rb.compat b₀ b b ⟨hb, Rb.mem_U b⟩))
    exact valAt_eq (mem_mcPts_of_sameOrbit (CoordinateConeArithVar.isMultiHomogIdeal x) ho (Rb.mem b₀ b hb))
      (isValueAt_of_orbit hg hh a1 he ho hb1)
end GlobalTheory.CompanionTheory.Ar.PB.FA.Flat
