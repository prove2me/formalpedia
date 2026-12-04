-- Prove2me | solution 1 for GlobalTheory.LocalDensityProduct.relIndex_colonV_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:42:09.065489+00:00
-- url     : https://prove2.me/submissions/ca0e5c03-0452-486d-afe9-dd44f1ed4f44

import Mathlib
import Definitions.hex_c9.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDualIndex
import Definitions.hex_03.hex_90.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsAdicCompleteAndCardQuotientAdicCompletionInteg
import Definitions.hex_1e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableAbsNormInvSq
import Definitions.hex_bc.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueIsStdChar
import Definitions.hex_18.hex_76.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUniqueIsStandardAdeleCharUnramifiedCMBaseStatement
import Definitions.hex_b6.hex_58.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DualLatticeDifferentIndexStatement
import Definitions.hex_19.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FinprodLocalDifferentIdealNormEqDiscrStatement
import Definitions.hex_0e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsEqStandardAdeleCharRationalDilateStatement
import Definitions.hex_bb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HasProdQuadExtLocalEulerFactorInvInvStatement
import Definitions.hex_24.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ProductLocalDensitiesAdeleCharacter
import Theorems.hex_3d.hex_ab.Thm_GlobalTheory_LocalDensityProduct_card_quot_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex
noncomputable section
open GlobalTheory GlobalTheory.LocalDensityProduct
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.LocalDensityProduct
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (c : v.adicCompletionIntegers F)
    (hc : (c : Fv F v) ≠ 0) :
    ((colonV v (c : Fv F v)⁻¹).relIndex (intV F v) : ℝ) = ‖(c : Fv F v)‖⁻¹ := by
  let f : v.adicCompletionIntegers F →+ Fv F v :=
    ((v.adicCompletionIntegers F).subtype : _ →+* _).toAddMonoidHom
  have hr : f.range = intV F v := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have hcm : (colonV v (c : Fv F v)⁻¹).comap f = (Ideal.span {c}).toAddSubgroup := by
    ext x
    change (x : Fv F v) * (c : Fv F v)⁻¹ ∈ v.adicCompletionIntegers F ↔ x ∈ Ideal.span {c}
    rw [Ideal.mem_span_singleton']
    constructor
    · intro h
      exact ⟨⟨_, h⟩, Subtype.ext (inv_mul_cancel_right₀ hc _)⟩
    · rintro ⟨a, rfl⟩
      change (a : Fv F v) * c * (c : Fv F v)⁻¹ ∈ _
      rw [mul_inv_cancel_right₀ hc]
      exact a.2
  rw [← hr, ← AddSubgroup.index_comap, hcm, ← card_quot_span v c hc]
  rfl
end GlobalTheory.LocalDensityProduct
