-- Prove2me | solution 1 for GlobalTheory.CuspRep.CuspidalL2GL.IsFinitePartOf.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:30:43.191929+00:00
-- url     : https://prove2.me/submissions/b4843559-b0dd-4eca-8515-d628f9870ee4

import Mathlib
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_31.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsCompactOperatorOfIsHilbertSchmidt
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Theorems.hex_a1.hex_15.Thm_GlobalTheory_CuspRep_CuspidalL2GL_IsFinitePartOf_mem_classes_iff
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_e4.hex_51.Thm_GlobalTheory_CuspRep_ContAut_continuous_of_isOpen_stab
import Theorems.hex_81.hex_9d.Thm_GlobalTheory_CuspRep_CuspidalL2GL_toL2_mem_classes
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
open NumberField MeasureTheory Matrix
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
  {μ : Measure (GA E a)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
open GlobalTheory.CuspRep.CuspidalL2GL.IsFinitePartOf
variable {π : CuspSub E a} {H : Submodule ℂ (L2 (latticeGL E a) μ)}
namespace GlobalTheory.CuspRep.CuspidalL2GL.IsFinitePartOf
theorem _root_.solution {π' : CuspSub E a} (h : IsFinitePartOf μ π H) (h' : IsFinitePartOf μ π' H) : π = π' := by
  have key : ∀ {π π' : CuspSub E a}, IsFinitePartOf μ π H → IsFinitePartOf μ π' H → π.V ≤ π'.V := by
    intro π π' h h' φ hφ
    obtain ⟨ψ, hψ, e⟩ := h'.mem_classes_iff.2 (h.mem_classes_iff.1 (toL2_mem_classes hφ (h.finitePartMemL2 φ hφ)))
    rwa [show φ = ψ from Subtype.ext ((Continuous.ae_eq_iff_eq μ
      (ContAut.continuous_of_isOpen_stab E a φ (π.cusp φ hφ).1.level)
      (ContAut.continuous_of_isOpen_stab E a ψ (π'.cusp ψ hψ).1.level)).1 ((h.finitePartMemL2 φ hφ).lift_toL2_ae_eq.symm.trans e))]
  exact CuspSub.ext (le_antisymm (key h h') (key h' h))
end GlobalTheory.CuspRep.CuspidalL2GL.IsFinitePartOf
