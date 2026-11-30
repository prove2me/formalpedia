-- Prove2me | solution 1 for UpperTheory.Esk.HeightsOnQuotientLemmas.fix_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:45:25.044942+00:00
-- url     : https://prove2.me/submissions/a6893872-fda9-4e89-9102-1fc678a1c3a5

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_67.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HeightsOnQuotientProof
import Theorems.hex_e9.hex_56.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_fix_mk
import Theorems.hex_09.hex_80.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_vm_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HeightsOnQuotientLemmas
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.HeightsOnQuotientLemmas
theorem _root_.solution (s : Fin 2 → F) (γ δ : GL (Fin 2) F) :
    Fix s ((δ : PG F) * γ * (δ : PG F)⁻¹) ↔ ∃ c : F, (s ᵥ* δ.val) ᵥ* γ.val = c • (s ᵥ* δ.val) := by
  rw [show ((δ : PG F) * γ * (δ : PG F)⁻¹) = ((δ * γ * δ⁻¹ : GL (Fin 2) F) : PG F) by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv], fix_mk]
  refine exists_congr fun c => ?_
  rw [Units.val_mul, ← Matrix.vecMul_vecMul, vm_inv, Units.val_mul, ← Matrix.vecMul_vecMul, Matrix.smul_vecMul]
end UpperTheory.Esk.HeightsOnQuotientLemmas
