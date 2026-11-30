-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_RefChartDisc_proof_bc53e692a075
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:51:30.971274+00:00
-- url     : https://prove2.me/submissions/0a406faf-4bb6-4c9a-b880-239943df4852

import Mathlib
import Definitions.hex_5f.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StRefChartDisc
import Definitions.hex_5f.hex_80.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffMulOfTsupport
import Definitions.hex_b0.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PRefChartDisc
import Theorems.hex_ef.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_RefChartDisc_log_norm_eq_re_6e9d55599929
import Theorems.hex_71.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_RefChartDisc_analyticAt_comp_54d53fa09c55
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
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree Filter Topology
open ReciprocityTheory.AnForm.M (IsCompatChart FinHolAtlas)
namespace GroundTheory.Heights₂.Heights.NineStatements
namespace RefChartDisc
theorem _root_.solution (hProj : ProjChartHolo.Statement) : RefChartDisc.Statement := by
  intro II Ψ _ _ K _ ι _ Ω _ _ E _ _ D H M S j γ hγ hmem hsrc
  set x := M.proj (γ 0) with hx
  set e := S.R.chart j with he_def
  have he : IsCompatChart M.atlas e := S.R.compat j
  have hφ : AnalyticAt ℂ (fun s => e (M.proj (γ s))) 0 := hProj II Ψ K ι Ω E D M e he γ hγ hmem hsrc
  have hγ0 : γ 0 ∈ mcPts (mCoordIdeal D.y) := hmem.self_of_nhds
  have hcont : Tendsto (fun s => M.proj (γ s)) (𝓝 0) (𝓝 x) :=
    (M.cont _ hγ0).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hγ.continuousAt.tendsto, hmem⟩)
  obtain ⟨U, hUo, hxU, hUsub, σ, hσ, hσh, G1, hG1, hG1eq⟩ := S.th_ref x x (S.R.th.mem_U x)
  obtain ⟨W, hWo, hxW, G2, hG2, hG2eq⟩ := S.R.q_th j x x ⟨S.R.th.mem_U x, hsrc⟩
  have hV : ∀ᶠ s in 𝓝 (0 : ℂ), M.proj (γ s) ∈ U ∩ W ∩ e.source :=
    hcont.eventually (((hUo.inter hWo).inter e.open_source).mem_nhds ⟨⟨hxU, hxW⟩, hsrc⟩)
  have hA : ∀ {V : Set M.Xc} {F : M.Xc → ℂ}, M.atlas.HoloOn V F → x ∈ V →
      AnalyticAt ℂ (fun s => F (M.proj (γ s))) 0 :=
    fun hF hxV => RefChartDisc.analyticAt_comp he hφ (hV.mono fun _ h => h.2) hF hxV

  choose i hi using (hσ x hxU).1.1
  set T : K → ℂ → ℂ := fun b s => γ s ⟨b, i b⟩ / σ (M.proj (γ s)) ⟨b, i b⟩ with hT_def
  have hden : ∀ b, AnalyticAt ℂ (fun s => σ (M.proj (γ s)) ⟨b, i b⟩) 0 := fun b => hA (hσh ⟨b, i b⟩) hxU
  have hT : ∀ b, AnalyticAt ℂ (T b) 0 := fun b =>
    (analyticAt_pi_iff.1 hγ ⟨b, i b⟩).div (hden b) (hi b)
  obtain ⟨c0, hc0, hγc0⟩ := (M.fibre _ (hσ x hxU).1 _ hγ0).1 (hσ x hxU).2
  have hT0 : ∀ b, T b 0 ≠ 0 := fun b => by
    have : γ 0 ⟨b, i b⟩ = c0 b * σ x ⟨b, i b⟩ := by rw [hγc0]; rfl
    simp only [hT_def, ← hx, this]
    exact div_ne_zero (mul_ne_zero (hc0 b) (hi b)) (hi b)
  choose L hL hLeq using fun b => RefChartDisc.log_norm_eq_re (hT b) (hT0 b)
  have hdenev : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ b, σ (M.proj (γ s)) ⟨b, i b⟩ ≠ 0 :=
    eventually_all.2 fun b => (hden b).continuousAt.eventually_ne (hi b)
  refine ⟨fun s => G1 (M.proj (γ s)) + G2 (M.proj (γ s)) - ∑ b, ((S.ref.a b : ℝ) : ℂ) * L b s, ?_, ?_⟩
  · refine ((hA hG1 hxU).add (hA hG2 hxW)).sub ?_
    have := Finset.analyticAt_sum (𝕜 := ℂ) Finset.univ fun b _ => (analyticAt_const (v := ((S.ref.a b : ℝ) : ℂ))).mul (hL b)
    refine this.congr (Eventually.of_forall fun s => ?_)
    simp [Finset.sum_apply]
  filter_upwards [hV, hmem, hdenev, eventually_all.2 hLeq] with s hs hγs hds hLs
  obtain ⟨⟨hsU, hsW⟩, hssrc⟩ := hs
  set y := M.proj (γ s) with hy
  obtain ⟨hσy, hpσy⟩ := hσ y hsU
  obtain ⟨c, hc, hγc⟩ := (M.fibre _ hσy _ hγs).1 (by rw [hpσy])
  have hcT : ∀ b, c b = T b s := fun b => by
    have : γ s ⟨b, i b⟩ = c b * σ y ⟨b, i b⟩ := by rw [hγc]; rfl
    simp only [hT_def, ← hy, this]
    field_simp [hds b]
  have hmet : S.ref.h (γ s) = (∏ b, ‖c b‖ ^ S.ref.a b) * S.ref.h (σ y) := by
    rw [← S.ref.smul c (σ y) hc, hγc]; rfl
  have hpos : 0 < S.ref.h (σ y) := S.ref.pos _ hσy.1
  have hlog : Real.log (S.ref.h (γ s)) = ∑ b, (S.ref.a b : ℝ) * (L b s).re + Real.log (S.ref.h (σ y)) := by
    rw [hmet, Real.log_mul (Finset.prod_ne_zero_iff.2 fun b _ => zpow_ne_zero _ (norm_ne_zero_iff.2 (hc b)))
      hpos.ne', Real.log_prod (fun b _ => zpow_ne_zero _ (norm_ne_zero_iff.2 (hc b)))]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Real.log_zpow, hcT b, hLs b]
  have h1 := hG1eq y hsU
  have h2 := hG2eq y ⟨⟨hsW, hUsub hsU⟩, hssrc⟩
  simp only [Complex.sub_re, Complex.add_re, Complex.re_sum, Complex.re_ofReal_mul]
  rw [hlog]
  linarith
end RefChartDisc
end GroundTheory.Heights₂.Heights.NineStatements
