-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.SmoothExt.local_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:19:19.433011+00:00
-- url     : https://prove2.me/submissions/832edd5b-7706-4920-aeb6-132cbfd1a970

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_fd.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHermExtend
import Definitions.hex_53.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedA
import Definitions.hex_f7.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedB
import Definitions.hex_cd.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothFunctionAsDegreeZeroMetric
import Theorems.hex_5d.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_PB_SmoothExt_proj_diag_ne
import Theorems.hex_77.hex_8f.Thm_GlobalTheory_CompanionTheory_Ar_PB_SmoothExt_deproj_proj
import Theorems.hex_75.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_PB_SmoothExt_contDiffAt_deproj
import Theorems.hex_07.hex_69.Thm_GlobalTheory_CompanionTheory_Ar_PB_SmoothExt_proj_eq_of_sameOrbit
import Theorems.hex_83.hex_c1.Thm_GlobalTheory_CompanionTheory_Ar_PB_SmoothExt_exists_localLeftInverse
import Theorems.hex_c0.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_PB_SmoothExt_not_mem_mcPts_top
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_24.hex_41.Thm_ReciprocityTheory_ChartRestriction_G_Geo_continuousOn_lift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ContDiff
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Manifold
local notation "𝕟" => ((⊤ : ℕ∞) : WithTop ℕ∞)
open GlobalTheory.CompanionTheory.Ar.PB.SmoothExt
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P : Ideal (MRing ι)} {D : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.SmoothExt
theorem _root_.solution (R : AnLogRes P ⊤ D) {u : R.X → ℝ} (hu : R.A.Smooth u) (x₀ : R.X) :
    ∃ f : ((Σ k, ι k × ι k) → ℂ) → ℝ,
      (∀ᶠ w in 𝓝 (HermExtend.proj (R.lift x₀ x₀)), ContDiffAt ℝ 𝕟 f w) ∧
      ∀ᶠ y in 𝓝 x₀, f (HermExtend.proj (R.lift y y)) = u y := by
  classical
  have hz₀ : R.lift x₀ x₀ ∈ mcPts P := R.mem x₀ x₀ (R.mem_U x₀)
  choose p hp using hz₀.1
  obtain ⟨j, hj⟩ := R.A.cover x₀
  have hy₀ : R.A.chart j x₀ ∈ (R.A.chart j).target := (R.A.chart j).map_source hj
  have hsy : (R.A.chart j).symm (R.A.chart j x₀) = x₀ := (R.A.chart j).left_inv hj
  have hyT : R.A.chart j x₀ ∈ (R.A.chart j).target ∩ (R.A.chart j).symm ⁻¹' R.U x₀ :=
    ⟨hy₀, by rw [Set.mem_preimage, hsy]; exact R.mem_U x₀⟩
  have ha : AnalyticAt ℂ (fun y => affCoord p (R.lift x₀ ((R.A.chart j).symm y)))
      (R.A.chart j x₀) := by
    refine analyticAt_pi_iff.2 fun q => ?_
    have h1 := R.holo x₀ q j _ hyT
    have h2 := R.holo x₀ ⟨q.1, p q.1⟩ j _ hyT
    refine AnalyticAt.div h1 h2 ?_
    simpa [hsy] using hp q.1
  have hk := R.immersion x₀ (not_mem_mcPts_top _) p hp j hj
  obtain ⟨r, hr, hr0, hrl⟩ := exists_localLeftInverse ha hk
  have ha0 : deproj p (HermExtend.proj (R.lift x₀ x₀)) =
      affCoord p (R.lift x₀ ((R.A.chart j).symm (R.A.chart j x₀))) := by
    rw [deproj_proj hp, hsy]
  refine ⟨fun w => u ((R.A.chart j).symm (r (deproj p w))), ?_, ?_⟩
  · have hdp := contDiffAt_deproj p (proj_diag_ne hp)
    have hopen : ∀ᶠ w : (Σ k, ι k × ι k) → ℂ in 𝓝 (HermExtend.proj (R.lift x₀ x₀)),
        ∀ k, w ⟨k, (p k, p k)⟩ ≠ 0 :=
      Filter.eventually_all.2 fun k =>
        ((continuous_apply (⟨k, (p k, p k)⟩ : Σ k, ι k × ι k)).continuousAt).eventually_ne
          (proj_diag_ne hp k)
    have hcont : Filter.Tendsto (deproj p) (𝓝 (HermExtend.proj (R.lift x₀ x₀)))
        (𝓝 (affCoord p (R.lift x₀ ((R.A.chart j).symm (R.A.chart j x₀))))) := by
      rw [← ha0]
      exact hdp.continuousAt.tendsto
    have htar : ∀ᶠ w' in 𝓝 (affCoord p (R.lift x₀ ((R.A.chart j).symm (R.A.chart j x₀)))),
        r w' ∈ (R.A.chart j).target :=
      hr.self_of_nhds.continuousAt.tendsto.eventually_mem
        ((R.A.chart j).open_target.mem_nhds (by rw [hr0]; exact hy₀))
    filter_upwards [hopen, hcont.eventually hr, hcont.eventually htar] with w h1 h2 h3
    have hus : ContDiffAt ℝ 𝕟 (u ∘ (R.A.chart j).symm) (r (deproj p w)) := by
      refine (hu j).contDiffAt ?_
      have : (R.A.chart j).target ∩ (R.A.chart j).symm ⁻¹' Set.univ = (R.A.chart j).target := by simp
      rw [this]
      exact (R.A.chart j).open_target.mem_nhds h3
    have hrw : ContDiffAt ℝ 𝕟 r (deproj p w) := h2.contDiffAt.restrict_scalars ℝ
    exact ContDiffAt.comp (g := u ∘ (R.A.chart j).symm) w hus (hrw.comp w (contDiffAt_deproj p h1))
  · have hl : ∀ᶠ y in 𝓝 x₀, r (affCoord p (R.lift x₀ ((R.A.chart j).symm (R.A.chart j y)))) =
        R.A.chart j y := ((R.A.chart j).continuousAt hj).tendsto.eventually hrl
    have hU : R.U x₀ ∈ 𝓝 x₀ := (R.isOpen_U x₀).mem_nhds (R.mem_U x₀)
    have hnz : ∀ᶠ y in 𝓝 x₀, ∀ k, R.lift x₀ y ⟨k, p k⟩ ≠ 0 :=
      Filter.eventually_all.2 fun k =>
        ((continuousOn_lift R x₀ ⟨k, p k⟩).continuousAt hU).eventually_ne (hp k)
    filter_upwards [hl, hnz, hU, (R.A.chart j).open_source.mem_nhds hj] with y h1 h2 h3 h4
    have hs : (R.A.chart j).symm (R.A.chart j y) = y := (R.A.chart j).left_inv h4
    rw [hs] at h1
    show u ((R.A.chart j).symm (r (deproj p (HermExtend.proj (R.lift y y))))) = u y
    rw [proj_eq_of_sameOrbit (R.compat y x₀ y ⟨R.mem_U y, h3⟩), deproj_proj h2, h1, hs]
end GlobalTheory.CompanionTheory.Ar.PB.SmoothExt
