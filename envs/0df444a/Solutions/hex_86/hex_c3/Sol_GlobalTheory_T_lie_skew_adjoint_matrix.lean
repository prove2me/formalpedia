-- Prove2me | solution 1 for GlobalTheory.T.lie_skew_adjoint_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T03:59:28.713183+00:00
-- url     : https://prove2.me/submissions/f33d582e-7eec-4405-8582-2060e8d3786b

import Mathlib
import Definitions.hex_00.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieSkewAdjointMatrix
import Definitions.hex_86.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ResidualSpectrumByClass_ddb5f91ade2d48c9
import Definitions.hex_bc.hex_83.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CuspidalMultiplicityOne_80fc95ebdfa5d9f7
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_e9.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieSkewAdjointMatrixStatement
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_13.hex_3d.Thm_GlobalTheory_LieSkew_lie_skew


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.Published
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (N : ℕ) (μ : Measure (GA E N)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (W : Submodule ℂ (Sm E N)) (h : ∀ φ ∈ W, MemL2Quotient (latticeGL E N) μ φ.1) (hW : IsStable W), (∀ φ ∈ W, IsAutForm φ) → ∀ (X : Matrix (Fin N) (Fin N) (Cinf E)) (φ ψ : W), inner ℂ (toL2ₗ μ W h ⟨_, hW (.lie X) φ.1 φ.2⟩) (toL2ₗ μ W h ψ) = - inner ℂ (toL2ₗ μ W h φ) (toL2ₗ μ W h ⟨_, hW (.lie X) ψ.1 ψ.2⟩) := by
  first | exact @GlobalTheory.LieSkew.lie_skew | exact GlobalTheory.LieSkew.lie_skew | (intros; apply GlobalTheory.LieSkew.lie_skew <;> assumption)
end _root_.GlobalTheory.T
