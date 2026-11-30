-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_quot_compat_05d0af1543d7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:54:30.71682+00:00
-- url     : https://prove2.me/submissions/3c936248-e89c-472f-94ad-c61a22e0ef18

import Mathlib
import Definitions.hex_eb.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOneQuot
import Definitions.hex_54.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionDimOneQuot
import Theorems.hex_57.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_punctured_neBot_13b9ed2b098e
import Theorems.hex_b1.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_continuousAt_of_chart_97af3de256a4
import Theorems.hex_cd.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_jac_comp_analyticAt_18b3e4768b8e
import Theorems.hex_e8.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_s_mem_efcf46857add
import Theorems.hex_68.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_mem_zeroSet_of_d0518780b2e5
import Theorems.hex_c6.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_quot_alg_11d6625a7af5
import Theorems.hex_ff.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_chart_data_eda563a0276b
import Theorems.hex_6b.hex_53.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_quot_continuousAt_cf253dff4e68
import Theorems.hex_ee.hex_58.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_continuousAt_of_holoOn_589b7f8b0f1f
import Theorems.hex_62.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_MulTower_Raises_pow_f43fcada5b6c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
variable {U : Type} [TopologicalSpace U]
variable {X : EmbDatum 1} (Z : ZeroDatum X)
namespace GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
theorem _root_.solution {m : ℕ} {F : Fin X.A.n → X.U → ℂ}
    (hF : F ∈ topSections X.A X.L₂ X.L (1 + (m + 1))) (hfil : IsFil X.A Z.s F m)
    (j k : Fin X.A.n) (x : X.U) (hx : x ∈ (X.A.chart j).source ∩ (X.A.chart k).source) :
    quot X (Z.s 0) F m j x =
      jac X.A j k x * X.L₂.g j k x * X.L.g j k x ^ (1 + 1) * quot X (Z.s 0) F m k x := by
  have hs := s_mem Z
  have hoff : ∀ y ∈ (X.A.chart j).source ∩ (X.A.chart k).source, Z.s 0 k y ≠ 0 →
      quot X (Z.s 0) F m j y =
        jac X.A j k y * X.L₂.g j k y * X.L.g j k y ^ (1 + 1) * quot X (Z.s 0) F m k y := by
    intro y hy hsk
    have hg := X.L.ne_zero j k y hy
    have hsj : Z.s 0 j y = X.L.g j k y ^ 1 * Z.s 0 k y := hs.2.1 j k y hy
    have hsj0 : Z.s 0 j y ≠ 0 := by rw [hsj]; exact mul_ne_zero (pow_ne_zero _ hg) hsk
    simp only [quot, hsj0, hsk, and_false, if_false]
    rw [hF.2.1 j k y hy, hsj]
    exact quot_alg m hg hsk
  by_cases hsk : Z.s 0 k x = 0
  · have hz := mem_zeroSet_of Z hx.2 hsk
    have hsj : Z.s 0 j x = 0 := by rw [hs.2.1 j k x hx, hsk, mul_zero]
    obtain ⟨Q, hQ, hFQ, hne⟩ := chart_data Z hF hfil hz
    have hxc : x ∈ (X.A.chart (chartIdx X.A x)).source := Classical.choose_spec (X.A.cover x)
    have hcj := quot_continuousAt Z hF hfil hx.1 hsj
    have hck := quot_continuousAt Z hF hfil hx.2 hsk
    have hjac : ContinuousAt (jac X.A j k) x := by
      have hl := (X.A.chart j).left_inv hx.1
      refine continuousAt_of_chart X.A hx.1 (jac_comp_analyticAt X.A j k j
        ((X.A.chart j).map_source hx.1) ?_ ?_).continuousAt
      · rw [hl]; exact hx.1
      · rw [hl]; exact hx.2
    have hg₂ := continuousAt_of_holoOn (X.L₂.holo j k) hx.1 hx
    have hg := continuousAt_of_holoOn (X.L.holo j k) hx.1 hx
    have hR := ((hjac.mul hg₂).mul (hg.pow (1 + 1))).mul hck
    have := punctured_neBot X.A x
    have hW : ∀ᶠ y in 𝓝 x, y ∈ ((X.A.chart j).source ∩ (X.A.chart k).source) ∩
        (X.A.chart (chartIdx X.A x)).source :=
      (((X.A.chart j).open_source.inter (X.A.chart k).open_source).inter
        (X.A.chart (chartIdx X.A x)).open_source).mem_nhds ⟨hx, hxc⟩
    have hev : quot X (Z.s 0) F m j =ᶠ[𝓝[≠] x]
        fun y => jac X.A j k y * X.L₂.g j k y * X.L.g j k y ^ (1 + 1) *
          quot X (Z.s 0) F m k y := by
      filter_upwards [nhdsWithin_le_nhds hW, hne] with y hy hsc
      refine hoff y hy.1 ?_
      have h1 := hs.2.1 k (chartIdx X.A x) y ⟨hy.1.2, hy.2⟩
      rw [h1]
      exact mul_ne_zero (pow_ne_zero _ (X.L.ne_zero _ _ y ⟨hy.1.2, hy.2⟩)) hsc
    exact tendsto_nhds_unique ((hcj.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
      (hR.tendsto.mono_left nhdsWithin_le_nhds)
  · exact hoff x hx hsk
end GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
