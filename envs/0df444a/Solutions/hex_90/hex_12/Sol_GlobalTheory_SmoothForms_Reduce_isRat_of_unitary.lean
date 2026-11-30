-- Prove2me | solution 1 for GlobalTheory.SmoothForms.Reduce.isRat_of_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:24:13.110875+00:00
-- url     : https://prove2.me/submissions/07956e68-a08e-4812-8ec2-0aa789ada132

import Mathlib
import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_2d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinitePartPreservesFormDetNormOne
import Definitions.hex_65.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RationalPointsAdelicUnitaryEqUnitary
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_2c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryReductionPolynomialHeightBound
import Theorems.hex_b0.hex_f9.Thm_GlobalTheory_Member_RatElt_bc_mem_HR_iff
import Theorems.hex_b7.hex_b2.Thm_GlobalTheory_Member_RatElt_rational_elements
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms Matrix NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory GlobalTheory.SmoothForms GlobalTheory.SmoothForms.Reduce
variable {D : D7}
namespace GlobalTheory.SmoothForms.Reduce
theorem _root_.solution {D : D7} (V : HSp D) (γ : GL (Fin V.rank) D.host.E)
    (h : (γ : Matrix (Fin V.rank) (Fin V.rank) D.host.E)ᵀ * V.gramᵀ *
      (γ : Matrix (Fin V.rank) (Fin V.rank) D.host.E).map star = V.gramᵀ) :
    ∃ x ∈ GQ V, GlobalTheory.Member.IsRat V x γ := by
  have : Nontrivial (AF D.host.F) := (AdeleRing.algebraMap_injective (𝓞 D.host.F) D.host.F).nontrivial
  have h1 : γ ∈ Formalism.UG.UJ (D.sp.cm.sig : D.host.E →+* D.host.E) V.gram := by
    have h2 := congrArg Matrix.transpose h
    rw [transpose_mul, transpose_mul, transpose_transpose, transpose_transpose, ← Matrix.mul_assoc] at h2
    exact h2
  have h3 : GlobalTheory.Member.IsRat V ⟨_, (GlobalTheory.Member.RatElt.bc_mem_HR_iff (AF D.host.F) _ _ γ).2 h1⟩ γ := rfl
  exact ⟨_, ((GlobalTheory.Member.RatElt.rational_elements D V).1 _).2 ⟨_, h3⟩, h3⟩
end GlobalTheory.SmoothForms.Reduce
