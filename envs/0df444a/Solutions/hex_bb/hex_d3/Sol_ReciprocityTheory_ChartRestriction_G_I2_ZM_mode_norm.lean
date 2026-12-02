-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.ZM.mode_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:21:03.204984+00:00
-- url     : https://prove2.me/submissions/95812fc0-b3ed-48f3-9ab2-1f95191794d6

import Definitions.hex_b9.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddRealDirection
import Definitions.hex_c9.hex_96.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ThetaSectionPointwiseNormSqEq
import Theorems.hex_5d.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_norm_uc_sq
import Theorems.hex_2a.hex_0b.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_re_gaugeExp
import Theorems.hex_54.hex_f9.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_norm_orthProj_add_sq
import Theorems.hex_0f.hex_34.Thm_P2M_ReciprocityTheory_ChartRestriction_G_I2_Col_jj_wmap__b94ff5905b0f
import Theorems.hex_95.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_hK_of
import Theorems.hex_c5.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_norm_wmap
import Theorems.hex_66.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_proj_two_add
import Theorems.hex_e7.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_uc_add
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_ab.hex_92.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_z_add
import Theorems.hex_be.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_zeroMode_proj_two
import Theorems.hex_ad.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_zmC_add
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField MeasureTheory Col
noncomputable section
variable {E : Type} [Field E] [NumberField E]
open ReciprocityTheory.ChartRestriction.G.I2.ZM
variable [IsCMField E] {X : PT E} {DF : ℕ} {P : Par X DF} {I : Submodule ℤ (Vsp X.dim)}
namespace ReciprocityTheory.ChartRestriction.G.I2.ZM
theorem _root_.solution (hI : IsSplit P I) (hP : Ext.PackingCount) {s : (Fin 1 → Vsp X.dim) → ℂ}
    (hs : s ∈ X.Sec 1 1) {γ : Vsp X.dim} (hγ : γ ∈ X.L) (m : Fin (Module.finrank ℝ (IR I)) → ℤ)
    (hm : ∀ i, (Hf γ ((Ib hI i : IR I) : Vsp X.dim)).im = m i) (v : Vsp X.dim) :
    ‖zmC hI s m v‖ * Real.exp (-Real.pi * ‖uc (IR I) v‖ ^ 2 - Real.pi / 2 * ‖p2 (IR I) v‖ ^ 2) =
      Real.sqrt ((YB hI hP 1).ptN2 1 (zmB hI s) (wmap (IR I) (v + γ))) *
        Real.exp (-Real.pi * ‖uc (IR I) v + uc (IR I) γ‖ ^ 2) := by
  have hK := hK_of hI
  have h := zmC_add hI hs hγ m hm 0 v
  rw [zero_add] at h
  have heps : ‖(X.eps γ : ℂ)‖ = 1 := by rcases X.eps_pm γ hγ with h | h <;> simp [h]
  have hn : ‖zmC hI s 0 (v + γ)‖ = Real.exp (gaugeExp I γ v).re * ‖zmC hI s m v‖ := by
    rw [h, norm_mul, norm_mul, heps, one_mul, Complex.norm_exp]
  have hβ : zmB hI s (wmap (IR I) (v + γ)) = zmC hI s 0 (v + γ) := by
    simp only [zmB]; rw [jj_wmap' hK, ← zeroMode_proj_two hI hs]
  have hpt : Real.sqrt ((YB hI hP 1).ptN2 1 (zmB hI s) (wmap (IR I) (v + γ))) =
      ‖zmC hI s 0 (v + γ)‖ * Real.exp (-(Real.pi / 2) * ‖p2 (IR I) (v + γ)‖ ^ 2) := by
    rw [GT.ptN2, hβ, norm_wmap hK, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    congr 1
    rw [show Real.exp (-(((1 : ℕ) : ℝ) * Real.pi) * ‖p2 (IR I) (v + γ)‖ ^ 2) =
        Real.exp (-(Real.pi / 2) * ‖p2 (IR I) (v + γ)‖ ^ 2) ^ 2 by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
    exact Real.sqrt_sq (Real.exp_pos _).le
  rw [hpt, hn]
  have hu : ‖uc (IR I) v + uc (IR I) γ‖ ^ 2 =
      ∑ k, ((z (IR I) k v).im + (z (IR I) k γ).im) ^ 2 := by
    rw [← uc_add, norm_uc_sq hI (v + γ)]
    simp [z_add]
  have hsq : ∑ k, ((z (IR I) k v).im + (z (IR I) k γ).im) ^ 2 =
      ∑ k, (z (IR I) k v).im ^ 2 + 2 * ∑ k, (z (IR I) k γ).im * (z (IR I) k v).im +
        ∑ k, (z (IR I) k γ).im ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hp := norm_orthProj_add_sq (I := I) v γ
  rw [← proj_two_add] at hp
  have hv := norm_uc_sq hI v
  have hg := re_gaugeExp hI γ v
  have key : -Real.pi * ‖uc (IR I) v‖ ^ 2 - Real.pi / 2 * ‖p2 (IR I) v‖ ^ 2 =
      (gaugeExp I γ v).re + -(Real.pi / 2) * ‖p2 (IR I) (v + γ)‖ ^ 2 +
        -Real.pi * ‖uc (IR I) v + uc (IR I) γ‖ ^ 2 := by
    rw [hu, hsq, hp, hv, hg]; ring
  rw [key, Real.exp_add, Real.exp_add]
  ring
end ReciprocityTheory.ChartRestriction.G.I2.ZM
