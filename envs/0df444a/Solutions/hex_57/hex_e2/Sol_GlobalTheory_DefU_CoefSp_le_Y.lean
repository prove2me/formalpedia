-- Prove2me | solution 1 for GlobalTheory.DefU.CoefSp.le_Y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:49:22.890163+00:00
-- url     : https://prove2.me/submissions/218a9e84-42d2-49ab-bfaa-3461c1623699

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_01.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryAdmissibleFiniteMultiplicity
import Definitions.hex_f2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueWeightDefiniteUnitaryAt
import Definitions.hex_2e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinitePartAtOwnWeightNeBot
import Definitions.hex_a5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDimensionalArchRestrictionSpaceOfWei
import Theorems.hex_d8.hex_00.Thm_GlobalTheory_DefU_CoefSp_C_right
import Theorems.hex_cf.hex_d9.Thm_GlobalTheory_DefU_CoefSp_mem_Y
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_19.hex_53.Thm_GlobalTheory_DefU_admitted_C_right
import Theorems.hex_4d.hex_28.Thm_GlobalTheory_DefU_admitted_exists_fin_mul_inf
import Theorems.hex_20.hex_a1.Thm_GlobalTheory_DefU_admitted_mem_Y
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_73.hex_05.Thm_GlobalTheory_UnitaryHighestWeight_stable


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
theorem _root_.solution (π : GlobalTheory.DefU.AutSub E n) (W : GlobalTheory.DefU.Wt E n) (hW : π.finPart W ≠ ⊥) : π.V ≤ Y W := by
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  obtain ⟨v, hv⟩ : ∃ v, f.1 v ≠ 0 := by
    by_contra h
    push_neg at h
    exact hf0 (Subtype.ext (LinearMap.ext h))
  have hvπ : f.1 v ∈ π.V := GlobalTheory.DefU.AutSub.mem_finPart.1 hf v
  have hvY : f.1 v ∈ Y W := mem_Y.2 fun g =>
    ⟨(LinearMap.proj g ∘ₗ f.1) ∘ₗ LinearMap.applyₗ v, funext fun x => by
      change f.1 (W.rep x v) g = f.1 v (g * x)
      rw [f.2.2 x v]
      rfl⟩
  have hst : ∀ x, ∀ ψ ∈ π.V ⊓ Y W, RU E n x ψ ∈ π.V ⊓ Y W := by
    intro x ψ hψ
    refine ⟨π.isAut.stable x ψ hψ.1, mem_Y.2 fun g => ?_⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := GlobalTheory.DefU.admitted.exists_fin_mul_inf x
    have e : (fun z : infU E n => RU E n (a * b) ψ (g * z)) =
        fun z => ψ ((g * a) * ((z * ⟨b, hb⟩ : infU E n) : UA E n)) := by
      funext z
      rw [GlobalTheory.DefU.RU_apply, Subgroup.coe_mul, Subgroup.coe_mk, ← mul_assoc, mul_assoc g,
        ← GlobalTheory.DefU.fin_mul_inf ha z.2, ← mul_assoc, mul_assoc (g * a)]
    rw [e]
    exact C_right W (mem_Y.1 hψ.2 (g * a)) ⟨b, hb⟩
  rcases π.isAut.irred (π.V ⊓ Y W) inf_le_left hst with h | h
  · exact absurd ((Submodule.mem_bot ℂ).1 (h ▸ (⟨hvπ, hvY⟩ : f.1 v ∈ π.V ⊓ Y W))) hv
  · rw [← h]
    exact inf_le_right
end GlobalTheory.DefU.CoefSp
