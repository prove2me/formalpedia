-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FibreCount.img_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:46:46.402891+00:00
-- url     : https://prove2.me/submissions/63f84f67-1dac-4754-9777-3819ea112603

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_ff.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SameOrbitRefl
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_b5.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishingStatement
import Definitions.hex_a5.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPointsStatement
import Definitions.hex_1e.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFirstStatement
import Definitions.hex_db.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticThirdStatement
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_55.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFifth
import Theorems.hex_61.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_basePart_orbit
import Theorems.hex_f5.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_comp_orbit
import Theorems.hex_e6.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_mCoordIdeal_eq_of_orbit
import Theorems.hex_2c.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_chart_ne
import Theorems.hex_b1.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_exists_normal_base
import Theorems.hex_39.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_eq_of_orbit_normal
import Theorems.hex_13.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_sameOrbit_of_blocks
import Theorems.hex_16.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_trans_unit
import Theorems.hex_d3.hex_d6.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_step_prop
import Theorems.hex_6b.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_sameOrbit_symm
import Theorems.hex_bb.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_sameOrbit_trans
import Theorems.hex_c3.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_comp_orbit
import Theorems.hex_eb.hex_cb.Thm_GlobalTheory_T_flag_cover_arithmetic_third
import Theorems.hex_20.hex_19.Thm_GlobalTheory_T_flag_model_base_projection_points
import Theorems.hex_5d.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_isMultiHomogIdeal_e52032a6c383
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_21.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mem_mcPts_of_sameOrbit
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FibreCount
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
  {Φ' : Type} [Field Φ'] {y' : (Σ k, ι' k) → Φ'}
namespace GlobalTheory.CompanionTheory.Ar.PB.FibreCount
theorem _root_.solution {M : FlagModel y Ψ N j} {M' : FlagModel y' Ψ N j} (Cv : FlagCover M' M) {d : ℕ}
    (hy : IsArithVar (mCoordIdeal y) (d + 2)) (hy' : IsArithVar (mCoordIdeal y') (d + 2))
    {w : (Σ k, ι k) → ℂ} (hw : w ∈ mcPts (mCoordIdeal y)) {z₁ z₂ : (Σ k, ι' k) → ℂ}
    (h₁ : z₁ ∈ mcPts (mCoordIdeal y')) (h₂ : z₂ ∈ mcPts (mCoordIdeal y'))
    (i₁ : CovMap.IsImg Cv z₁ w) (i₂ : CovMap.IsImg Cv z₂ w)
    (hb : SameOrbit (basePart M'.blk z₁) (basePart M'.blk z₂)) : SameOrbit z₁ z₂ := by
  have P := GlobalTheory.T.flag_model_base_projection_points K ι Φ y Ψ N j M
  have P' := GlobalTheory.T.flag_model_base_projection_points K' ι' Φ' y' Ψ N j M'
  obtain ⟨F', hF', hg'⟩ := P'.2.1 _ (P'.1 z₁ h₁)
  obtain ⟨a₁, o₁, n₁⟩ := exists_normal_base M'.blk F'.c z₁ fun k => chart_ne (hg'.1 k)
  obtain ⟨a₂, o₂, n₂⟩ := exists_normal_base M'.blk F'.c z₂ fun k =>
    chart_ne (by rw [← mCoordIdeal_eq_of_orbit hb]; exact hg'.1 k)
  have ob₁ := basePart_orbit M'.blk o₁
  have ob₂ := basePart_orbit M'.blk o₂
  have eb : basePart M'.blk a₁ = basePart M'.blk a₂ := eq_of_orbit_normal (c := F'.c)
    (Cj.sameOrbit_trans ob₁ (Cj.sameOrbit_trans hb (Cj.sameOrbit_symm ob₂))) n₁ n₂
  have hbm : basePart M'.blk a₁ ∈ mcPts (mCoordIdeal M'.x) :=
    mem_mcPts_of_sameOrbit (CoordinateConeArithVar.isMultiHomogIdeal _) ob₁ (P'.1 z₁ h₁)
  have hgb : M'.GoodAt F' (mCoordIdeal (basePart M'.blk a₁)) := by rw [mCoordIdeal_eq_of_orbit ob₁]; exact hg'
  have ha₁ := mem_mcPts_of_sameOrbit hy'.2.1.2.1 o₁ h₁
  have ha₂ := mem_mcPts_of_sameOrbit hy'.2.1.2.1 o₂ h₂
  have hbw : SameOrbit (basePart M'.blk a₁ ∘ Cv.v) (basePart M.blk w) := Cj.sameOrbit_trans
    (comp_orbit Cv.block ob₁) (Cj.sameOrbit_symm (GlobalTheory.T.flag_cover_arithmetic_third K ι Φ y Ψ N j M K' ι' Φ' y' M' Cv d hy hy' z₁ h₁ w i₁))
  have hbv := mem_mcPts_of_sameOrbit (CoordinateConeArithVar.isMultiHomogIdeal _) hbw (P.1 w hw)
  obtain ⟨F, hF, hg⟩ := P.2.1 _ hbv
  obtain ⟨g₁, fl₁⟩ := (P'.2.2 F' hF' a₁ hbm hgb n₁).1 ha₁
  obtain ⟨g₂, fl₂⟩ := (P'.2.2 F' hF' a₂ (by rw [← eb]; exact hbm) (by rw [← eb]; exact hgb) n₂).1 ha₂
  obtain ⟨z₀, s₁, t₁, f₁⟩ := i₁ a₁ o₁ F' F hF' hF hgb hg g₁ fl₁
  obtain ⟨z₀', s₂, t₂, f₂⟩ := i₂ a₂ o₂ F' F hF' hF (by rw [← eb]; exact hgb) (by rw [← eb]; exact hg) g₂ fl₂
  rw [← eb] at t₂ f₂
  have eβ : basePart M.blk z₀ = basePart M.blk z₀' :=
    eq_of_orbit_normal (c := F.c) (Cj.sameOrbit_trans t₁ (Cj.sameOrbit_symm t₂)) f₁.1 f₂.1
  have hβ : basePart M.blk z₀ ∈ mcPts (mCoordIdeal M.x) :=
    mem_mcPts_of_sameOrbit (CoordinateConeArithVar.isMultiHomogIdeal _) t₁ hbv
  have hgβ : M.GoodAt F (mCoordIdeal (basePart M.blk z₀)) := by rw [mCoordIdeal_eq_of_orbit t₁]; exact hg
  obtain ⟨c, hc, ez⟩ := Cj.sameOrbit_trans s₁ (Cj.sameOrbit_symm s₂)
  have hT := trans_unit Cv hbm hF' hF hgb hg
  have hfin : SameOrbit a₁ a₂ := sameOrbit_of_blocks M'.blk eb fun p k' hp' => by
    have hpr : IsProperStep N j p.2 := by
      by_contra hn
      rw [(M'.blk_none p).2 hn] at hp'
      exact absurd hp' (by simp)
    obtain ⟨k, hk⟩ : ∃ k, M.blk p = some k := Option.ne_none_iff_exists'.1 fun e => (M.blk_none p).1 e hpr
    obtain ⟨e₁, he₁, v₁⟩ := f₁.2.2 p k hk
    obtain ⟨e₂, he₂, v₂⟩ := f₂.2.2 p k hk
    have key := step_prop (M' := M') (c := c k) (e₁ := e₁) (e₂ := e₂) hF hβ hgβ hk hpr (hT p.1) (fl₁.2.1 p.1).1
      (fl₂.2.1 p.1).1 he₁ (fun m => by
        have x3 : z₀ ⟨k, m⟩ = c k * z₀' ⟨k, m⟩ := congrFun ez ⟨k, m⟩
        have x1 := v₁ m
        have x2 := v₂ m
        rw [← eβ] at x2
        rw [x1, x2] at x3
        exact x3)
    obtain ⟨a, ha, w₁⟩ := fl₁.2.2 p k' hp'
    obtain ⟨a', ha', w₂⟩ := fl₂.2.2 p k' hp'
    refine ⟨a * (c k * e₂ / e₁) / a', div_ne_zero (mul_ne_zero ha (div_ne_zero (mul_ne_zero (hc k) he₂) he₁)) ha',
      fun m => ?_⟩
    rw [w₁ m, w₂ m, ← eb]
    simp only [key]
    have g1 : ∑ I, valAt M'.x (F'.u ⟨k', m⟩ I) (basePart M'.blk a₁) *
        ((c k * e₂ / e₁) * minorIJ (g₂ p.1) I (stepCols N j p.2)) =
        (c k * e₂ / e₁) * ∑ I, valAt M'.x (F'.u ⟨k', m⟩ I) (basePart M'.blk a₁) * minorIJ (g₂ p.1) I (stepCols N j p.2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [g1]
    field_simp
  exact Cj.sameOrbit_trans (Cj.sameOrbit_symm o₁) (Cj.sameOrbit_trans hfin o₂)
end GlobalTheory.CompanionTheory.Ar.PB.FibreCount
