-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.tMapD_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:52:38.611527+00:00
-- url     : https://prove2.me/submissions/d0e9ea71-61d9-4578-a019-70e2ed65a3e6

import Definitions.hex_7b.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_FrobTranslateLe
import Definitions.hex_8c.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_GapNeed
import Definitions.hex_b4.hex_7f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_DecDeriv
import Definitions.hex_c0.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IntegrVGA
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_1e.hex_bc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_MemLpOfBound
import Theorems.hex_35.hex_f7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_memLp_of_bound
import Theorems.hex_1d.hex_e5.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_a_gt
import Theorems.hex_e2.hex_dc.Thm_Formalism_REAL_indefinite_unitary_mul_mem
import Theorems.hex_66.hex_bc.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecDeriv_decDeriv
import Theorems.hex_d5.hex_f5.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_Fw_mem
import Theorems.hex_1e.hex_2b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_Qp_genSub
import Theorems.hex_e7.hex_8c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_Qp_word
import Theorems.hex_0f.hex_fc.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_inv_mem
import Theorems.hex_fd.hex_ab.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_psi_smooth
import Theorems.hex_f0.hex_21.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_tMapD_Eab
import Theorems.hex_ba.hex_db.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_tMapD_Eword
import Theorems.hex_b9.hex_e6.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_tMapD_bound
import Theorems.hex_9b.hex_a4.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_tMapD_smooth
import Theorems.hex_c4.hex_ee.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_gapNeed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
namespace ReciprocityTheory.ChartRestriction.DS.Lap
theorem _root_.solution : TMapDStatement := by
  intro k r ε lam h H _ _ _ σ D E V T μ ι hσ hE hV hcas hK hμ hcoef hp hq hgap hHC hGap x₁ x₀ w hx₀ f hf
  obtain ⟨hq0, hneed⟩ := gapNeed k r ε h hp hq hgap
  have hx₀' : Formalism.REAL.inUJ ε x₀ := hx₀
  have hagt := TDAux.a_gt (ε := ε) hneed hq0
  have hn : (0 : ℝ) ≤ ((2 * r + k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hq0' : (0 : ℝ) ≤ (S7.q0 ε : ℝ) := Nat.cast_nonneg _
  have ha0 : 0 ≤ aExp ε h := by nlinarith
  have ha : ((2 * r + k + 1 : ℕ) : ℝ) * (S7.q0 ε : ℝ) < aExp ε h - 1 := by nlinarith
  have hQ : ∀ m ∈ genSub E V, TDAux.Qp ε σ x₀ ((w : D) : H) (aExp ε h) (m : H) := by
    refine TDAux.Qp_genSub (fun v hv wd => ?_)
    refine TDAux.Qp_word hσ hE hx₀' (ψ := fun y => ⟪ι w, S7.PsiM T μ y (ι ⟨v, hv⟩)⟫_ℂ) ?_
      (TDAux.psi_smooth T μ hμ _ _) ha0 ?_ wd
    · intro y hy
      exact hcoef (x₀⁻¹ * y) (Formalism.REAL.indefinite_unitary_mul_mem ε (TDAux.inv_mem hx₀') hy) ⟨v, hv⟩ w
    · intro wd'
      obtain ⟨C, hC⟩ := S0.DecDeriv.decDeriv _ ε lam h T μ hHC hGap hneed hq0 hμ wd' (ι ⟨v, hv⟩) (ι w)
      exact ⟨C, fun y hy => hC y hy⟩
  have hQf : ∀ wd c, TDAux.Qp ε σ x₀ ((w : D) : H) (aExp ε h) ((TDAux.Fw E wd f c : D) : H) :=
    fun wd c => hQ _ (TDAux.Fw_mem E V hf wd c)
  have hsm := TDAux.tMapD_smooth (σ := σ) x₁ (hQf [])
  refine ⟨⟨hsm, fun wd => ?_⟩, fun a b g hg => TDAux.tMapD_Eab hσ hE hx₀' hg x₁ _ f a b, fun wd => ?_⟩
  · obtain ⟨C, hC⟩ := TDAux.tMapD_bound (σ := σ) x₁ (hQf wd)
    exact TDAux.memLp_of_bound (Formalism.REAL.smooth_iterated_lie_derivative hsm wd) ha (fun g hg => by
      rw [TDAux.tMapD_Eword hσ hE hx₀' x₁ _ f wd g hg]; exact hC g hg)
  · obtain ⟨C, hC⟩ := TDAux.tMapD_bound (σ := σ) x₁ (hQf wd)
    exact ⟨C, fun g hg => by rw [TDAux.tMapD_Eword hσ hE hx₀' x₁ _ f wd g hg]; exact hC g hg⟩
end ReciprocityTheory.ChartRestriction.DS.Lap
