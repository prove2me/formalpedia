-- Prove2me | solution 1 for DiscreteGroups.sglob.DzLc.exists_inc_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:47:18.10505+00:00
-- url     : https://prove2.me/submissions/a4d2230a-bc96-4ed5-b9e4-86fd49a728ef

import Mathlib
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_49.hex_7f.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLcIso
import Theorems.hex_a8.hex_28.Thm_DiscreteGroups_sglob_DzLc_norm_symm_le_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzLc
variable {g : ℕ} [Fact g.Prime] {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
namespace DiscreteGroups.sglob.DzLc
theorem _root_.solution (i : ℚ_[g] ≃+* k) (hi : Continuous i) {n : ℕ} (k0 : GL (Fin n) k)
    (hk : k0 ∈ GLnLocal.integralGL k n) :
    ∃ κ : GL (Fin n) ℤ_[g], Matrix.GeneralLinearGroup.map i.toRingHom (GlobalTheory.GLp.inc g n κ) = k0 := by
  obtain ⟨h1, h2⟩ := (GLnLocal.mem_integralGL_iff k n).1 hk
  let M : Matrix (Fin n) (Fin n) ℤ_[g] := fun a b =>
    ⟨i.symm ((k0 : Matrix (Fin n) (Fin n) k) a b), norm_symm_le_one i hi (h1 a b)⟩
  let M' : Matrix (Fin n) (Fin n) ℤ_[g] := fun a b =>
    ⟨i.symm (((k0⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) a b), norm_symm_le_one i hi (h2 a b)⟩
  let φ : ℤ_[g] →+* k := i.toRingHom.comp (algebraMap ℤ_[g] ℚ_[g])
  have hφ : Function.Injective φ := fun a b h => Subtype.ext (i.injective h)
  have hMφ : M.map φ = (k0 : Matrix (Fin n) (Fin n) k) := by
    ext a b
    exact i.apply_symm_apply _
  have hM'φ : M'.map φ = ((k0⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) := by
    ext a b
    exact i.apply_symm_apply _
  have hMM : M * M' = 1 := by
    apply Matrix.map_injective hφ
    show (M * M').map φ = (1 : Matrix (Fin n) (Fin n) ℤ_[g]).map φ
    rw [Matrix.map_mul, hMφ, hM'φ, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.map_one _ (map_zero φ) (map_one φ)]
  have hM'M : M' * M = 1 := by
    apply Matrix.map_injective hφ
    show (M' * M).map φ = (1 : Matrix (Fin n) (Fin n) ℤ_[g]).map φ
    rw [Matrix.map_mul, hMφ, hM'φ, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.map_one _ (map_zero φ) (map_one φ)]
  refine ⟨⟨M, M', hMM, hM'M⟩, Matrix.GeneralLinearGroup.ext fun a b => ?_⟩
  exact i.apply_symm_apply _
end DiscreteGroups.sglob.DzLc
