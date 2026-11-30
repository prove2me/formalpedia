-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.hon_shape
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:17:50.664642+00:00
-- url     : https://prove2.me/submissions/f99f559d-51c8-4ba6-ab0f-681284c33be6

import Mathlib
import Definitions.hex_2e.hex_3f.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_DivByPartialYAtZeroSubstAtXAtY
import Definitions.hex_99.hex_a7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgHonD
import Definitions.hex_b0.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_SubstOfLog
import Theorems.hex_75.hex_3f.Thm_ReciprocityTheory_ChartRestriction_L1_mulL_homCls
import Theorems.hex_7c.hex_3f.Thm_ReciprocityTheory_ChartRestriction_L1_mulL_deriv
import Theorems.hex_e4.hex_c3.Thm_ReciprocityTheory_ChartRestriction_L1_HD_coeff_one_A
import Theorems.hex_48.hex_b5.Thm_ReciprocityTheory_ChartRestriction_L1_coeff_one_desc
import Theorems.hex_8d.hex_3f.Thm_ReciprocityTheory_ChartRestriction_L1_divBy_add
import Theorems.hex_f1.hex_50.Thm_ReciprocityTheory_ChartRestriction_L1_divBy_expand_iff
import Theorems.hex_b6.hex_0c.Thm_ReciprocityTheory_ChartRestriction_L1_hom_deriv
import Theorems.hex_a2.hex_eb.Thm_ReciprocityTheory_ChartRestriction_L1_hom_desc
import Theorems.hex_ee.hex_7d.Thm_ReciprocityTheory_ChartRestriction_L1_hom_eigen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open PowerSeries Formalism.G Formalism.LT Formalism.L2.Th1.CM
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K] {l : ℕ} {σ : K →+* K}
variable {lam : PowerSeries K} {Φ : MvPowerSeries (Fin 2) K} {A : PowerSeries K} {a : K}
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution (hF : FrobField K l σ) (h : HD σ lam Φ A a) {e : PowerSeries K}
    (he0 : constantCoeff e = 0) (he : IntegralPS e) (hlog : lam.subst e = C (l : K) * lam) :
    ∃ hh : PowerSeries K,
      HomCls l (MvPowerSeries.map (σ.comp σ) Φ) (PowerSeries.map (σ.comp σ) A) Φ A hh ∧
      DivBy (l : K) (e - hh.subst ((X : PowerSeries K) ^ (l ^ 2))) ∧
      coeff 1 hh = coeff (l ^ 2) e := by
  have hl0 : l ≠ 0 := hF.prime.ne_zero
  have hσ := h.map hF
  obtain ⟨hc1, hH1⟩ := hom_desc hF h.Φ0 h.Φint h.Φ0 h.Φint h.A0 h.Aint h.A0 h.Aint
    (mulL_homCls h he0 he hlog) (mulL_deriv h.toLawD he0 he hlog)
  have hsmall : ‖coeff 1 (desc l e)‖ ≤ ‖(l : K)‖ := by
    refine hom_eigen hσ.A0 h.A0 hH1 ?_
    rw [hσ.coeff_one_A, h.coeff_one_A]
    exact h.a_ne
  have hd1 : DivBy (l : K) (derivative K (desc l e)) :=
    hom_deriv hF.norm_l.le hσ.toLawD h.toLawD hH1 hsmall
  obtain ⟨hc2, hH2⟩ := hom_desc hF hσ.Φ0 hσ.Φint h.Φ0 h.Φint hσ.A0 hσ.Aint h.A0 h.Aint hH1 hd1
  refine ⟨desc l (desc l e), ?_, ?_, ?_⟩
  · have e1 : MvPowerSeries.map (σ.comp σ) Φ = MvPowerSeries.map σ (MvPowerSeries.map σ Φ) := by
      ext d; simp
    have e2 : PowerSeries.map (σ.comp σ) A = PowerSeries.map σ (PowerSeries.map σ A) := by
      ext d; simp
    rw [e1, e2]
    exact hH2
  · have hXs : PowerSeries.HasSubst ((X : PowerSeries K) ^ l) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hl0])
    have h3 := (divBy_expand_iff (l : K) l hl0 _).2 hc2
    rw [PowerSeries.subst_sub hXs, PowerSeries.subst_comp_subst_apply hXs hXs,
      PowerSeries.subst_pow hXs, PowerSeries.subst_X hXs, ← pow_mul, ← sq] at h3
    have h4 := divBy_add hc1 h3
    rwa [sub_add_sub_cancel] at h4
  · rw [coeff_one_desc, desc, coeff_mk, sq]
end ReciprocityTheory.ChartRestriction.L1
