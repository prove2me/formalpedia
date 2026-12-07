-- Prove2me | solution 1 for GlobalTheory.DefU.CoefSp.coef_space
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:12:45.227686+00:00
-- url     : https://prove2.me/submissions/18f02b6a-d7cf-4b44-8a8d-946d843a84cd

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_01.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryAdmissibleFiniteMultiplicity
import Definitions.hex_f2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueWeightDefiniteUnitaryAt
import Definitions.hex_2e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinitePartAtOwnWeightNeBot
import Definitions.hex_a5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDimensionalArchRestrictionSpaceOfWei
import Theorems.hex_cf.hex_d9.Thm_GlobalTheory_DefU_CoefSp_mem_Y
import Theorems.hex_57.hex_e2.Thm_GlobalTheory_DefU_CoefSp_le_Y
import Theorems.hex_21.hex_2e.Thm_GlobalTheory_DefU_CoefSp_wt_eq
import Theorems.hex_4e.hex_a3.Thm_Formalism_L2_Col_GFam_wt_eq
import Theorems.hex_27.hex_e5.Thm_Formalism_L2_Col_GSD_wt_eq
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_62.hex_14.Thm_GlobalTheory_DefU_AutSub_finPart_wt_ne_bot
import Theorems.hex_4b.hex_18.Thm_GlobalTheory_DefU_admitted_le_Y
import Theorems.hex_20.hex_a1.Thm_GlobalTheory_DefU_admitted_mem_Y
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.DefU GlobalTheory.DefU.CoefSp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.DefU.CoefSp
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (lam : InfinitePlace E → DomWeight n),
    ∃ C : Submodule ℂ (infU E n → ℂ), FiniteDimensional ℂ C ∧ ∀ π : Submodule ℂ (UA E n → ℂ), IsAutRepU π →
      (∀ v, HasWeightAt π v.embedding (lam v)) → ∀ φ ∈ π, ∀ g : UA E n,
        (fun x : infU E n => φ (g * (x : UA E n))) ∈ C := by
  intro E _ _ _ n lam
  refine ⟨C lam, inferInstance, fun π hπ hw φ hφ g => ?_⟩
  let U : GlobalTheory.DefU.AutSub E n := ⟨π, hπ⟩
  have hne := GlobalTheory.DefU.AutSub.finPart_wt_ne_bot E n U
  rw [wt_eq U lam hw] at hne
  exact mem_Y.1 (le_Y U lam hne hφ) g
end GlobalTheory.DefU.CoefSp
