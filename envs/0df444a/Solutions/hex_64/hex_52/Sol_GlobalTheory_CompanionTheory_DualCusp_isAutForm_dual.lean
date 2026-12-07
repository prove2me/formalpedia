-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DualCusp.isAutForm_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:24:06.458648+00:00
-- url     : https://prove2.me/submissions/17c4bb40-ec22-4b11-aa33-ded4e7067f5b

import Mathlib
import Definitions.hex_b9.hex_1b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_IsCuspFormDualMap
import Definitions.hex_3a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothConjugateInverseMem
import Definitions.hex_2e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartStarInvT
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_9c.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspFormConjugateInverse
import Theorems.hex_b8.hex_e3.Thm_GlobalTheory_CompanionTheory_DualCusp_dual_apply
import Theorems.hex_38.hex_00.Thm_GlobalTheory_CompanionTheory_DualCusp_dual_injective
import Theorems.hex_12.hex_c3.Thm_GlobalTheory_CompanionTheory_DualCusp_act_dual
import Theorems.hex_86.hex_71.Thm_GlobalTheory_CompanionTheory_DualCusp_Zalg_dual
import Theorems.hex_5e.hex_72.Thm_GlobalTheory_CompanionTheory_DualCusp_finiteDimensional_map
import Theorems.hex_99.hex_f2.Thm_GlobalTheory_CompanionTheory_DualCusp_continuous_invT
import Theorems.hex_99.hex_c0.Thm_GlobalTheory_CompanionTheory_DualCusp_height_invT
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_33.hex_63.Thm_GlobalTheory_CompanionTheory_DualAct_invT_infGL
import Theorems.hex_0f.hex_5b.Thm_GlobalTheory_CompanionTheory_DualAct_map_invT
import Theorems.hex_34.hex_42.Thm_GlobalTheory_CompanionTheory_DualSm_map_invT
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.DiscSpec
open PositivityTheory.PRW.GKD GlobalTheory.SmGL GlobalTheory.ThetaPull
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DualCusp
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CompanionTheory.DualCusp
theorem _root_.solution {φ : Sm E a} (h : IsAutForm φ) : IsAutForm (dual E a φ) where
  left γ g := by
    rw [dual_apply, dual_apply, map_mul]
    have e : invA E a (ratGL E a γ) = ratGL E a (invT a E γ) :=
      (GlobalTheory.CompanionTheory.DualAct.map_invT (algebraMap E (Ad E)) γ).symm
    rw [e, h.left]
  level := by
    convert h.level.preimage (continuous_invT (a := a) (R := Af E)) using 1
    ext k
    exact (Eq.congr_left (act_dual (.fin k) φ)).trans dual_injective.eq_iff
  kfin := by
    have := h.kfin
    have := finiteDimensional_map _ this
    refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ (Set.range fun k => cptRep E a k φ)).map
      (dual E a)) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨_, rfl⟩, (act_dual (.cpt k) φ).symm⟩
  zfin := by
    have := finiteDimensional_map _ h.zfin
    refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ ((fun z : Module.End ℂ (Sm E a) => z φ) ''
      Zalg E a)).map (dual E a)) (Submodule.span_le.2 ?_)
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨z', h1, h2⟩ := Zalg_dual hz
    exact ⟨_, Submodule.subset_span ⟨z', h1, rfl⟩, (h2 φ).symm⟩
  growth g := by
    obtain ⟨C, N, h1⟩ := h.growth (invA E a g)
    refine ⟨C, N, fun y => ?_⟩
    have e : (dual E a φ).1 (g * infGL E a y) =
        star (φ.1 (invA E a g * infGL E a (invT a (Cinf E) y))) := by
      rw [dual_apply, map_mul, GlobalTheory.CompanionTheory.DualAct.invT_infGL]
    have h2 := h1 (invT a (Cinf E) y)
    rw [height_invT] at h2
    rw [e, norm_star]
    exact h2
end GlobalTheory.CompanionTheory.DualCusp
