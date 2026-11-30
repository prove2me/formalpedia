-- Prove2me | solution 1 for GlobalTheory.log_absNorm_conjFrac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:07:50.091848+00:00
-- url     : https://prove2.me/submissions/e79c44c8-d757-4051-b7a2-af8a62fbc099

import Mathlib
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_56.hex_01.Def_ReciprocityTheory_SemistableReduction_SemiDegCA
import Definitions.hex_1b.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_QCoreGlobPf
import Definitions.hex_af.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_TraceFormDualOneTraceFormDual
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_e1.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_OneMulConjFracOneEqInvDifferent
import Theorems.hex_74.hex_3e.Thm_GlobalTheory_exists_fractionalIdeal_eq_span_image

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module ReciprocityTheory.GeometryOfNumbersTheory
open scoped nonZeroDivisors ComplexOrder
open GlobalTheory
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
namespace GlobalTheory
theorem _root_.solution [IsCMField E] {𝔞 : FractionalIdeal (𝓞 E)⁰ E} (h𝔞 : 𝔞 ≠ 0) :
    Real.log (FractionalIdeal.absNorm (conjFrac 𝔞)) = Real.log (FractionalIdeal.absNorm 𝔞) := by
  obtain ⟨𝔠, -, h1, h2⟩ := exists_fractionalIdeal_eq_span_image
    ((IsCMField.complexConj E : E ≃ₐ[maximalRealSubfield E] E) : E →+* E) h𝔞
  have h3 : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have e : ((IsCMField.complexConj E : E ≃ₐ[maximalRealSubfield E] E) : E →+* E) '' 𝔞 =
      ((conjFrac 𝔞 : Submodule (𝓞 E) E) : Set E) := by
    ext x
    refine ⟨?_, fun h => ⟨_, mem_conjFrac.1 h, IsCMField.complexConj_apply_apply E x⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact cc_mem_conjFrac.2 hy
  rw [e, Submodule.span_eq, FractionalIdeal.coeToSubmodule_inj] at h1
  rwa [h1, div_left_inj' h3.ne'] at h2
end GlobalTheory
