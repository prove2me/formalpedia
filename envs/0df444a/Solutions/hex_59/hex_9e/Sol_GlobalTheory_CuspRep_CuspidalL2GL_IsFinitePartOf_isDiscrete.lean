-- Prove2me | solution 1 for GlobalTheory.CuspRep.CuspidalL2GL.IsFinitePartOf.isDiscrete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:56:42.655358+00:00
-- url     : https://prove2.me/submissions/1340cb35-84e6-41c5-b7d4-6603c0a74e16

import Mathlib
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_31.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsCompactOperatorOfIsHilbertSchmidt
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Theorems.hex_e4.hex_51.Thm_GlobalTheory_CuspRep_ContAut_continuous_of_isOpen_stab
import Theorems.hex_1d.hex_5b.Thm_GlobalTheory_CuspRep_CuspidalL2GL_memL2_iff_isSqInt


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
theorem _root_.solution (h : IsFinitePartOf μ π H) : IsDiscrete π.V :=
  ⟨fun φ hφ => (π.cusp φ hφ).1, fun φ hφ => (memL2_iff_isSqInt
      (ContAut.continuous_of_isOpen_stab E a φ (π.cusp φ hφ).1.level) (π.cusp φ hφ).1.left (h.normalised φ hφ)).1
      (h.finitePartMemL2 φ hφ), π.stable, π.ne_bot, π.irred⟩
end GlobalTheory.CuspRep.CuspidalL2GL.IsFinitePartOf
