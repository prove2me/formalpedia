-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CuspFinGL.Transl.isAutForm_rt_of_central
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:20:11.489212+00:00
-- url     : https://prove2.me/submissions/71188901-7ea4-4154-8204-e426c4f483bf

import Mathlib
import Definitions.hex_4f.hex_79.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_CuspInvariantsFinite_CuspInvFin
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
import Definitions.hex_1d.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitCentreTranslatePreservesCuspSpace
import Theorems.hex_ca.hex_ce.Thm_GlobalTheory_CompanionTheory_CuspFinGL_Transl_rt_comm_of_central
import Theorems.hex_ed.hex_5b.Thm_GlobalTheory_CompanionTheory_CuspFinGL_Transl_rt_injective
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_6e.hex_0f.Thm_GlobalTheory_CompanionTheory_CTFin_Slice1_commute_rt_of_mem_Zalg
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspFinGL GlobalTheory.CompanionTheory.CuspFinGL.Transl
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CompanionTheory.CuspFinGL.Transl
theorem _root_.solution {h : GA E a} (hc : ∀ g : GA E a, h * g = g * h) {φ : Sm E a}
    (hφ : IsAutForm φ) : IsAutForm (rt E a h φ) where
  left γ g := by
    change φ.1 (ratGL E a γ * g * h) = φ.1 (g * h)
    rw [mul_assoc, hφ.left]
  level := by
    have e : {k | finRep E a k (rt E a h φ) = rt E a h φ} = {k | finRep E a k φ = φ} := by
      ext k
      change rt E a (finGL E a k) (rt E a h φ) = rt E a h φ ↔ rt E a (finGL E a k) φ = φ
      rw [rt_comm_of_central hc]
      exact (rt_injective h).eq_iff
    rw [e]
    exact hφ.level
  kfin := by
    have := hφ.kfin
    refine Submodule.finiteDimensional_of_le
      (S₂ := (Submodule.span ℂ (Set.range fun k => cptRep E a k φ)).map (rt E a h))
      (Submodule.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    exact ⟨cptRep E a k φ, Submodule.subset_span ⟨k, rfl⟩, (rt_comm_of_central hc _ φ).symm⟩
  zfin := by
    have := hφ.zfin
    refine Submodule.finiteDimensional_of_le
      (S₂ := (Submodule.span ℂ ((fun z : Module.End ℂ (Sm E a) => z φ) '' Zalg E a)).map (rt E a h))
      (Submodule.span_le.2 ?_)
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨z φ, Submodule.subset_span ⟨z, hz, rfl⟩, ?_⟩
    exact (LinearMap.congr_fun (GlobalTheory.CompanionTheory.CTFin.Slice1.commute_rt_of_mem_Zalg hz h).eq φ).symm
  growth g := by
    obtain ⟨C, N, hb⟩ := hφ.growth (g * h)
    refine ⟨C, N, fun y => ?_⟩
    have e : (rt E a h φ).1 (g * infGL E a y) = φ.1 (g * h * infGL E a y) := by
      change φ.1 (g * infGL E a y * h) = _
      rw [mul_assoc g _ h, mul_assoc g h, hc]
    rw [e]
    exact hb y
end GlobalTheory.CompanionTheory.CuspFinGL.Transl
