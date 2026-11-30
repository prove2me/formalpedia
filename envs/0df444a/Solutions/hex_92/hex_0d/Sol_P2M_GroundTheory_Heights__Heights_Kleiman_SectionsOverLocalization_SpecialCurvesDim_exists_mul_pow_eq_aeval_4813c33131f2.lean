-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesDim_exists_mul_pow_eq_aeval_4813c33131f2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:47:07.312665+00:00
-- url     : https://prove2.me/submissions/bc96ed4e-2083-4823-a239-7c7e20213ddb

import Mathlib
import Definitions.hex_00.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailLast
import Definitions.hex_7f.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TrdegEqOfLeOfIsAlgebraic
import Definitions.hex_a5.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PModelGenericPoint
import Definitions.hex_08.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSpecialCurvesDim
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver chartRingOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SpecialCurvesDim
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SpecialCurvesDim
theorem _root_.solution {ι₀ : Type} (x : ι₀ → Ω) (j : Unit → ι₀) (c₀ : ι₀) (hj : x (j ()) ≠ 0) {a : Ω}
    (ha : a ∈ chartRingOver O (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) j) :
    ∃ (D : ℕ) (g : MvPolynomial ι₀ O), a * (x (j ()) / x c₀) ^ D = aeval (fun l => x l / x c₀) g := by
  unfold chartRingOver at ha
  induction ha using Algebra.adjoin_induction with
  | mem u hu =>
    obtain ⟨⟨⟨⟩, l⟩, rfl⟩ := hu
    refine ⟨1, X l, ?_⟩
    simp only [IndefiniteRowSideFullHecke.Kleiman2.oneBlock, aeval_X, pow_one]
    rw [div_mul_div_comm, mul_comm (x l), mul_div_mul_left _ _ hj]
  | algebraMap r => exact ⟨0, C r, by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨D₁, g₁, h₁⟩ := hu
    obtain ⟨D₂, g₂, h₂⟩ := hv
    refine ⟨D₁ + D₂, g₁ * X (j ()) ^ D₂ + g₂ * X (j ()) ^ D₁, ?_⟩
    simp only [map_add, map_mul, map_pow, aeval_X, ← h₁, ← h₂]
    ring
  | mul u v _ _ hu hv =>
    obtain ⟨D₁, g₁, h₁⟩ := hu
    obtain ⟨D₂, g₂, h₂⟩ := hv
    refine ⟨D₁ + D₂, g₁ * g₂, ?_⟩
    simp only [map_mul, ← h₁, ← h₂]
    ring
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SpecialCurvesDim
