-- Prove2me | solution 1 for GlobalTheory.SubgroupUnfold.ae_mem_orbit_satFrames
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:57:31.082788+00:00
-- url     : https://prove2.me/submissions/010df476-30ac-45db-9287-5deca27c42d1

import Mathlib
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_a0.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_UnitaryHaarVolume
import Definitions.hex_df.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasurableSetSatFrames
import Definitions.hex_e6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasureStatements
import Definitions.hex_b3.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalIsometryMapsFlagDomainFrames
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_e1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFundamentalSetConjFiniteIndexSubgroup
import Theorems.hex_bb.hex_45.Thm_GlobalTheory_FrameMeasureClosed_measInv_holds
import Theorems.hex_c9.hex_5b.Thm_GlobalTheory_SubgroupUnfold_isIsom_inv
import Theorems.hex_70.hex_32.Thm_GlobalTheory_SubgroupUnfold_isOrth_lact_iso
import Theorems.hex_db.hex_c1.Thm_GlobalTheory_SubgroupUnfold_muF_lact_iso
import Theorems.hex_f0.hex_6d.Thm_GlobalTheory_Unfold_continuous_lact
import Theorems.hex_fb.hex_29.Thm_GlobalTheory_Unfold_cpt_lact
import Theorems.hex_b4.hex_cc.Thm_GlobalTheory_Unfold_measurableSet_satFrames
import Theorems.hex_e1.hex_8d.Thm_GlobalTheory_Unfold_rmul_mem_satFrames_iff
import Theorems.hex_c2.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_cont_cpt
import Theorems.hex_b4.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_countable_GL
import Theorems.hex_02.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_inv
import Theorems.hex_8d.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_mul
import Theorems.hex_d3.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_one
import Theorems.hex_49.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_rmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.LevGeo
open scoped ENNReal
open GlobalTheory GlobalTheory.SubgroupUnfold
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem solution (Y : Data E r) {x0' : Frame Y.Ψ r} (ho' : IsOrth Y x0')
    {FF' : Set (V (nd Y))} (hF' : IsFundSet Y x0' FF') {x1 : Frame Y.Ψ r} (ho1 : IsOrth Y x1)
    {h : GL (Fin r) E} (hh : IsIsom Y.Gm h) :
    ∀ᵐ z ∂muF Y x1, ∃ γ' ∈ Y.Γ, lact (γ'⁻¹ * h) (cpt Y x1 z) ∈ GlobalTheory.Unfold.satFrames Y x0' FF' := by
  classical
  have := FundSetPf.countable_GL (E := E) (r := r)
  set S := GlobalTheory.Unfold.satFrames Y x0' FF' with hSdef
  have hS : MeasurableSet S := GlobalTheory.Unfold.measurableSet_satFrames Y ho' hF'.1 hF'.2.1
  set G' : Set (Frame Y.Ψ r) := ⋃ γ' : Y.Γ, (fun x => lact (γ'.1)⁻¹ x) ⁻¹' S with hG'def
  have hG' : MeasurableSet G' :=
    MeasurableSet.iUnion fun γ' => (GlobalTheory.Unfold.continuous_lact Y _).measurable hS
  have hmemG : ∀ y, y ∈ G' ↔ ∃ γ' ∈ Y.Γ, lact γ'⁻¹ y ∈ S := by
    intro y
    simp only [G', Set.mem_iUnion, Set.mem_preimage]
    constructor
    · rintro ⟨γ', hy⟩; exact ⟨γ'.1, γ'.2, hy⟩
    · rintro ⟨γ', hγ', hy⟩; exact ⟨⟨γ', hγ'⟩, hy⟩
  set D : Set (Frame Y.Ψ r) := (fun x => lact h x) ⁻¹' G'ᶜ with hDdef
  have hD : MeasurableSet D := (GlobalTheory.Unfold.continuous_lact Y h).measurable hG'.compl
  have hGB : ∀ y, ∀ b ∈ Bor Y.Ψ r, rmul y b ∈ G' ↔ y ∈ G' := by
    intro y b hb
    simp only [hmemG, FundSetPf.lact_rmul, hSdef, GlobalTheory.Unfold.rmul_mem_satFrames_iff Y x0' FF' _ hb]
  have hDB : ∀ x ∈ Y.dom, ∀ b ∈ Bor Y.Ψ r,
      D.indicator (1 : Frame Y.Ψ r → ℝ≥0∞) (rmul x b) = D.indicator 1 x := by
    intro x _ b hb
    have hiff : rmul x b ∈ D ↔ x ∈ D := by
      simp only [D, Set.mem_preimage, Set.mem_compl_iff, FundSetPf.lact_rmul, hGB _ b hb]
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.2 hx)]; rfl
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h' => hx (hiff.1 h'))]
  have hmeasD : Measurable (D.indicator (1 : Frame Y.Ψ r → ℝ≥0∞)) := measurable_const.indicator hD
  have ho2 : IsOrth Y (lact h⁻¹ x0') := isOrth_lact_iso Y (isIsom_inv hh) ho'
  have key : ∫⁻ z, D.indicator (1 : Frame Y.Ψ r → ℝ≥0∞) (cpt Y x1 z) ∂muF Y x1 = 0 := by
    rw [GlobalTheory.FrameMeasureClosed.measInv_holds r Y x1 (lact h⁻¹ x0') ho1 ho2 _ hmeasD hDB,
      muF_lact_iso Y (isIsom_inv hh)]
    refine (lintegral_eq_zero_iff (f := fun z => D.indicator (1 : Frame Y.Ψ r → ℝ≥0∞)
      (cpt Y (lact h⁻¹ x0') z)) (hmeasD.comp (FundSetPf.cont_cpt Y _).measurable)).2 ?_
    filter_upwards [hF'.2.2.2] with z hz
    obtain ⟨z', hz', γ, hγ, b, hb, he⟩ := hz
    show D.indicator (1 : Frame Y.Ψ r → ℝ≥0∞) (cpt Y (lact h⁻¹ x0') z) = 0
    apply Set.indicator_of_notMem
    simp only [D, Set.mem_preimage, Set.mem_compl_iff, not_not, GlobalTheory.Unfold.cpt_lact,
      ← FundSetPf.lact_mul, mul_inv_cancel, FundSetPf.lact_one, hmemG]
    exact ⟨γ, hγ, z', hz', b, hb, by rw [he, FundSetPf.lact_inv]⟩
  have hae := (lintegral_eq_zero_iff (f := fun z => D.indicator (1 : Frame Y.Ψ r → ℝ≥0∞)
    (cpt Y x1 z)) (hmeasD.comp (FundSetPf.cont_cpt Y x1).measurable)).1 key
  filter_upwards [hae] with z hz
  have hz' : D.indicator (1 : Frame Y.Ψ r → ℝ≥0∞) (cpt Y x1 z) = 0 := hz
  have hnot : cpt Y x1 z ∉ D := fun hm => by
    rw [Set.indicator_of_mem hm] at hz'; exact one_ne_zero hz'
  simp only [D, Set.mem_preimage, Set.mem_compl_iff, not_not, hmemG] at hnot
  obtain ⟨γ', hγ', hm⟩ := hnot
  exact ⟨γ', hγ', by rw [FundSetPf.lact_mul]; exact hm⟩
