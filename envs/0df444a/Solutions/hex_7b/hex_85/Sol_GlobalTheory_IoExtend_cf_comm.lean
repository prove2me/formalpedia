-- Prove2me | solution 1 for GlobalTheory.IoExtend.cf_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:44:25.355286+00:00
-- url     : https://prove2.me/submissions/d5c4f5f0-0cfc-4aff-bb57-da00ec642e66

import Mathlib
import Definitions.hex_02.hex_70.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LeCovCoeff
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_46.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MemOfForallLocP
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_73.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FFVMap
import Definitions.hex_54.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorValuedLiftFieldChange
import Theorems.hex_6c.hex_48.Thm_GlobalTheory_IoExtend_cf_add
import Theorems.hex_c3.hex_92.Thm_GlobalTheory_IoExtend_cf_smul_map
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.FieldBC
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IoExtend
variable {K K' : Type} [Field K] [Field K'] (j : K →+* K') {σ τ : Type}
namespace GlobalTheory.IoExtend
theorem _root_.solution {φ : K' →+ K} (hφ : ∀ a x, φ (j a * x) = a * φ x)
    (T : MvPolynomial σ K →ₗ[K] MvPolynomial τ K) (T' : MvPolynomial σ K' →ₗ[K'] MvPolynomial τ K')
    (h : ∀ Q, T' (map j Q) = map j (T Q)) (P : MvPolynomial σ K') : cf φ (T' P) = T (cf φ P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m x =>
    have e : (monomial m x : MvPolynomial σ K') = x • map j (monomial m 1) := by
      rw [map_monomial, map_one, smul_monomial, smul_eq_mul, mul_one]
    rw [e, map_smul, h, cf_smul_map j hφ, cf_smul_map j hφ, map_smul]
  | add p q hp hq => rw [map_add, cf_add, cf_add, map_add, hp, hq]
end GlobalTheory.IoExtend
