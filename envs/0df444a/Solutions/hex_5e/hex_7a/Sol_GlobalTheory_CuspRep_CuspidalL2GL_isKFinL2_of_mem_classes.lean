-- Prove2me | solution 1 for GlobalTheory.CuspRep.CuspidalL2GL.isKFinL2_of_mem_classes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:33:03.04162+00:00
-- url     : https://prove2.me/submissions/d01f2210-d25b-47a5-9d87-e3cbd4c56881

import Mathlib
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_31.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsCompactOperatorOfIsHilbertSchmidt
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_e4.hex_51.Thm_GlobalTheory_CuspRep_ContAut_continuous_of_isOpen_stab
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_ea.hex_48.Thm_P2M_GlobalTheory_CuspRep_CuspidalL2GL_R_toL2__fd05cd46c2d5
import Theorems.hex_63.hex_8c.Thm_P2M_GlobalTheory_CuspRep_CuspidalL2GL_range_toL2__8698e115387a
import Theorems.hex_a6.hex_a5.Thm_P2M_GlobalTheory_CuspRep_CuspidalL2GL_toL2__injective_4ed8dfd5c677


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
  {μ : Measure (GA E a)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
namespace GlobalTheory.CuspRep.CuspidalL2GL
theorem _root_.solution {π : CuspSub E a} (h : ∀ φ ∈ π.V, MemL2Quotient (latticeGL E a) μ φ.1)
    {F : L2 (latticeGL E a) μ} (hF : F ∈ classes π.V μ) : IsKFinL2 μ F := by
  obtain ⟨φ, rfl⟩ := (range_toL2ₗ h).ge hF
  have hc := (π.cusp _ φ.2).1
  have hi := toL2ₗ_injective h fun ψ hψ => ContAut.continuous_of_isOpen_stab E a ψ (π.cusp ψ hψ).1.level
  refine ⟨?_, ?_⟩
  · convert hc.level using 1
    ext k
    exact (R_toL2ₗ h φ (π.stable (.fin k) _ φ.2)).congr_left.trans (hi.eq_iff.trans Subtype.ext_iff)
  · have := hc.kfin
    have : FiniteDimensional ℂ ((Submodule.span ℂ (Set.range fun k => cptRep E a k φ.1)).comap π.V.subtype) :=
      (Submodule.comapSubtypeEquivOfLe (Submodule.span_le.2 (by
        rintro _ ⟨k, rfl⟩
        exact π.stable (.cpt k) _ φ.2))).symm.finiteDimensional
    refine Submodule.finiteDimensional_of_le (S₂ := ((Submodule.span ℂ (Set.range fun k => cptRep E a k φ.1)).comap
      π.V.subtype).map (toL2ₗ μ π.V h)) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    exact ⟨⟨_, π.stable (.cpt k) _ φ.2⟩, Submodule.subset_span ⟨k, rfl⟩,
      (R_toL2ₗ h φ (π.stable (.cpt k) _ φ.2)).symm⟩
end GlobalTheory.CuspRep.CuspidalL2GL
