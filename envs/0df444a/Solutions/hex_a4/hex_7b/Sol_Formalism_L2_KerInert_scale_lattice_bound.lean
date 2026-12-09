-- Prove2me | solution 1 for Formalism.L2.KerInert.scale_lattice_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T00:01:16.173653+00:00
-- url     : https://prove2.me/submissions/84c04d73-bf50-46fc-b660-440998ad2fe8

import Definitions.hex_a8.hex_5a.Def_Formalism_LocalToGlobal_InertKernelTheory_OneCopyTh1S
import Definitions.hex_e4.hex_74.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ReBase
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_44.hex_fb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_RenameBlockSingleVariableSeries
import Definitions.hex_72.hex_22.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OneLetterGaussTranslateOfCmCase
import Definitions.hex_02.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_LatticeOnly
import Definitions.hex_19.hex_b1.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetCounting_IntegralSeriesOneLetter
import Definitions.hex_8f.hex_86.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_NotSquareOfJacobiNegOne
import Theorems.hex_84.hex_f5.Thm_Formalism_L2_KerInert_not_dvd_of_jacobi_neg_one
import Theorems.hex_82.hex_6b.Thm_Formalism_L2_KerInert_not_square_of_jacobi_neg_one
import Theorems.hex_3f.hex_8a.Thm_Formalism_L2_DIV_C_hostIntFree
import Theorems.hex_f5.hex_14.Thm_Formalism_L2_KerInert_ReBase_isLTNorm_congr
import Theorems.hex_66.hex_a1.Thm_Formalism_L2_KerInert_ReBase_theta_change_of_base
import Theorems.hex_f7.hex_a2.Thm_Formalism_L2_Th1_E_Joints_joint
import Theorems.hex_78.hex_24.Thm_Formalism_L2_Th1_GD_GramFrameLocalizationLemmas_data
import Theorems.hex_db.hex_02.Thm_Formalism_L2_Th1_Top_HAux_data
import Theorems.hex_f3.hex_f9.Thm_Formalism_L2_Th1_Top_InhA_joint
import Theorems.hex_91.hex_7c.Thm_Formalism_L2_Th1_Top_modelInert


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
variable [Fact _root_.Formalism.L2.Th1.CM.CM2]
namespace Formalism.L2.KerInert
theorem _root_.solution : ScaleLTB := by
  intro D cc δ B hcc hδ p _ h5 hj ι
  obtain ⟨a₀, g, b₀, c₀, ha, hd, hl, B', hcm, -, hIs, hlat, -⟩ := ReBase.theta_change_of_base D cc δ B hcc
  have hnd := not_dvd_of_jacobi_neg_one p D.host.d hj
  have hin := not_square_of_jacobi_neg_one p D.host.d hj
  obtain ⟨hsq, hmod, hCM⟩ := Formalism.L2.Th1.Top.HAux.data ha hd hcm
  obtain ⟨g2, g3, ε, hgood, hε, hth⟩ := Formalism.L2.Th1.Top.modelInert _ _ hsq hmod hCM p h5 hnd hin ι
  obtain ⟨s2, lam, hlam, -, hLT, hCur, -⟩ :=
    Formalism.L2.DIV.C.hostIntFree a₀ b₀ c₀ _ ha hd hcm p h5 hnd hin ι g2 g3 ε hgood hε hth
  obtain ⟨σ0, F, -, -, -, -, hU0, hF, -⟩ := Formalism.L2.Th1.Top.InhA.joint p h5 1 0 0
  have hc : lam / ((g : ℂ) * δ) ≠ 0 := div_ne_zero hlam hl
  have hL : (Formalism.L2.Th1.F.scalePair B.L (lam / ((g : ℂ) * δ)) hc).lattice =
      (Formalism.L2.Th1.H.cmL a₀ b₀ D.host.d ha hd lam hlam).lattice := by
    have hB' : B'.L = Formalism.L2.Th1.H.cmL a₀ b₀ D.host.d ha hd ((g : ℂ) * δ) hl := hIs.1
    ext z
    rw [Formalism.L2.Th1.F.Homog.mem_scale, ← hlat, hB', Formalism.L2.Th1.H.cmL, Formalism.L2.Th1.H.cmL,
      Formalism.L2.Th1.F.Homog.mem_scale, Formalism.L2.Th1.F.Homog.mem_scale]
    have e : ((g : ℂ) * δ)⁻¹ * ((lam / ((g : ℂ) * δ))⁻¹ * z) = lam⁻¹ * z := by
      field_simp
      exact mul_div_cancel_left₀ z hl
    rw [e]
  have hC0 := hCur σ0 F hU0 hF
  obtain ⟨-, hg2, hg3, -, -, -, -, -, hD⟩ := hC0
  refine ⟨lam / ((g : ℂ) * δ), hc, g2, g3, ε, s2, (ReBase.isLTNorm_congr hL p ι g2 g3 s2 ε).2 hLT, hg2, hg3, hD, hε, hth, ?_⟩
  intro σ hU α hα hσα
  exact (hCur σ F hU hF).2.2.2.2.2.2.2.1 α hα hσα
end Formalism.L2.KerInert
