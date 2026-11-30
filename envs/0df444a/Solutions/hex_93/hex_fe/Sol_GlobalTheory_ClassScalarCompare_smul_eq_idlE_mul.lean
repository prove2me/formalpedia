-- Prove2me | solution 1 for GlobalTheory.ClassScalarCompare.smul_eq_idlE_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:18:44.35168+00:00
-- url     : https://prove2.me/submissions/c34df694-88d5-48b3-befa-21b2026b6267

import Mathlib
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_fa.hex_b1.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_DeterminantCharacterIdentity
import Definitions.hex_92.hex_21.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIndexIdeal
import Definitions.hex_eb.hex_88.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmAMemSpanShort
import Definitions.hex_a1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NotIsOfFinOrderUnitQuot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ClassScalarCompare
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.AdelicNormWeight GlobalTheory.IndefiniteRowSideFullHecke.DeterminantCharacterIdentity MvPolynomial
open scoped nonZeroDivisors Classical TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {n : ℕ}
namespace GlobalTheory.ClassScalarCompare
theorem _root_.solution (I : Ideal (𝓞 E)) (M : Submodule (𝓞 E) E) : I • M = idlE I * M := by
  refine le_antisymm (Submodule.smul_le.2 fun a ha x hx => ?_) (Submodule.mul_le.2 ?_)
  · exact Submodule.mul_mem_mul (⟨a, ha, rfl⟩ : (a : E) ∈ idlE I) hx
  · rintro _ ⟨a, ha, rfl⟩ x hx
    exact Submodule.smul_mem_smul ha hx
end GlobalTheory.ClassScalarCompare
