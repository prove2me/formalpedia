-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.unitaryCongruence.inv_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:00:10.904465+00:00
-- url     : https://prove2.me/submissions/49f9d4b2-fe31-45b9-867e-36b0cc6a35ed

import Mathlib
import Definitions.hex_0b.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DimFormC
import Definitions.hex_10.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_FlagLevelCharacterEqPsiDivN
import Theorems.hex_b2.hex_fa.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_K_inv
import Theorems.hex_d9.hex_1a.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_Mo_mono
import Theorems.hex_d7.hex_a3.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_sub_Mo
import Theorems.hex_f8.hex_d6.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_mL_Mo
import Theorems.hex_35.hex_06.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_pres
import Theorems.hex_43.hex_d1.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_inv_id
import Theorems.hex_90.hex_7d.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_lt_sub
import Theorems.hex_81.hex_bc.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_inv_e
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.unitaryCongruence
open MeasureTheory NumberField Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
variable (I : AutInst) (g : ℕ) {r k : ℕ} (e0 : Fin r → VA I) (z0 : VA I) (bw : Fin k → VA I)
namespace PI.UnitaryDimensionFormula.unitaryCongruence
theorem _root_.solution {x : I.Gf} (hx : x ∈ I.Kset)
    (hc1 : ∀ a : Fin r, (I.fmat x - 1) *ᵥ e0 a ∈ Mo I g (e0 '' {b | b.1 < a.1}))
    (hc3 : ∀ i : Fin k, (I.fmat x - 1) *ᵥ bw i ∈ Mo I g (Set.range e0 ∪ bw '' {j | j.1 < i.1})) :
    ∀ i : Fin k, (I.fmat x⁻¹ - 1) *ᵥ bw i ∈ Mo I g (Set.range e0 ∪ bw '' {j | j.1 < i.1}) := by
  have he := inv_e I g e0 hx hc1
  have key : ∀ m : ℕ, ∀ i : Fin k, i.1 < m →
      (I.fmat x⁻¹ - 1) *ᵥ bw i ∈ Mo I g (Set.range e0 ∪ bw '' {j | j.1 < i.1}) := by
    intro m
    induction m with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ m ih =>
      intro i hi
      rw [inv_id I]
      refine neg_mem (pres I (K_inv I hx) g _ _ (sub_Mo I) ?_ (mL_Mo I) _ (hc3 i))
      rintro _ (⟨a, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact Mo_mono I ((Set.image_subset_range _ _).trans (fun _ h => Or.inl h)) (he a)
      · exact Mo_mono I (fun _ h => Or.imp id (fun h' => (Set.image_mono (lt_sub (le_of_lt hj)) : bw '' _ ⊆ bw '' _) h') h)
          (ih j (lt_of_lt_of_le hj (Nat.lt_succ_iff.mp hi)))
  intro i
  exact key (i.1 + 1) i (Nat.lt_succ_self _)
end PI.UnitaryDimensionFormula.unitaryCongruence
