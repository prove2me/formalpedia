-- Prove2me | solution 1 for UpperTheory.V.Pa.gr_I
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:07:24.09923+00:00
-- url     : https://prove2.me/submissions/00d41026-798e-4af6-bdc7-4f857ce4f485

import Definitions.hex_d3.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ClosureConjugation_GrAlg
import Definitions.hex_eb.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_UnitsBasic
import Definitions.hex_0c.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_UnitsOneBlock
import Definitions.hex_38.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ClosureConjugation_GrI
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_9b.hex_e2.Thm_UpperTheory_V_AlgebraTools_units_basic
import Theorems.hex_e9.hex_2e.Thm_UpperTheory_V_AlgebraTools_units_one_block
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right



set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.CA UpperTheory.V.Pa Polynomial
open scoped TensorProduct
namespace UpperTheory.V.Pa
theorem _root_.solution :
    ∀ {B E F : Type} [CommRing B] [IsLocalRing B] [Ring E] [Algebra B E] [Field F] [Algebra B F] {n : ℕ} (T : TrInv B E) (r : E →ₐ[B] Matrix (Fin n) (Fin n) F) (U : T.Units (Fin n) (oB n n)), 1 ≤ n → (∀ y, r (T.st y) = (r y)ᵀ) → (∀ i, r (U.x i) = single (oB n n i) i 1) → Nonempty (GrAlg T n n r U.ep) := by
  intro B E F _ _ _ _ _ _ n T r U hn hr hx
  have ho : ∀ i : Fin n, oB n n i = ⟨0, by omega⟩ := fun i => Fin.ext (by simp [oB, i.isLt])
  obtain ⟨φ, hφ, hst, -⟩ := units_one_block T (oB n n) U ⟨0, by omega⟩ ho
  have hU := units_basic T (oB n n) U
  have hxe : ∀ i' i : Fin n, U.x i' * U.ep i = if i' = i then U.x i' else 0 := by
    intro i' i
    conv_lhs => rw [← U.x_mem i']
    split_ifs with h
    · subst h
      rw [mul_assoc, (U.coi.idem i').eq, U.x_mem]
    · rw [mul_assoc, U.coi.ortho h, mul_zero]
  have hone : (1 : Submodule B B) = ⊤ :=
    eq_top_iff.2 fun x _ => Submodule.mem_one.2 ⟨x, rfl⟩
  refine ⟨@GrAlg.mk B E F _ _ _ _ _ _ T n n r U.ep B _ _ inferInstance (fun a b h => h) ⊥
    ?_ ?_ (fun _ => rfl) φ.toAlgHom φ.injective ?_ hst ?_ ?_⟩
  · rw [hone]
    exact isCompl_top_bot
  · intro y hy z hz
    rw [Submodule.mem_bot] at hy
    subst hy
    exact ⟨0, zero_mem _, by simp⟩
  · intro Y
    constructor
    · intro _
      intro i j
      refine ⟨fun _ => by rw [hone]; trivial, fun h => absurd ⟨fun _ => j.isLt, fun _ => i.isLt⟩ h⟩
    · intro _
      exact φ.surjective Y
  · intro i
    show φ (U.ep i) = _
    ext i' j'
    rw [hφ, hxe]
    split_ifs with h1
    · subst h1
      by_cases h2 : i' = j'
      · subst h2
        rw [U.x_st, U.tr_ep]
        simp [Matrix.single_apply]
      · rw [hU.1 i' j' h2, map_zero]
        simp [Matrix.single_apply, h2, Ne.symm h2]
    · simp [Matrix.single_apply, Ne.symm h1]
  · intro y i j b h
    rw [Submodule.mem_bot, sub_eq_zero] at h
    change φ y i j = b at h
    rw [← h, hφ]
    have he0 : r (U.ep ⟨0, by omega⟩) = single ⟨0, by omega⟩ ⟨0, by omega⟩ 1 := by
      have h0 := U.x_base ⟨0, by omega⟩
      rw [ho] at h0
      rw [← h0, hx, ho]
    have hk := hU.2.2.2.2.1 i j y (by rw [ho, ho])
    have hr2 := congrArg (fun M => M ⟨0, by omega⟩ ⟨0, by omega⟩) (congrArg r hk)
    simp only [map_mul, map_smul, hr, hx, ho, he0] at hr2
    simp [Matrix.mul_apply, Matrix.single_apply, Algebra.smul_def] at hr2
    rw [hr2]
end UpperTheory.V.Pa
