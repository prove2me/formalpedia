-- Prove2me | solution 1 for GlobalTheory.ThK.UnipDom.CoSkew.mem_gen
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:49:28.483486+00:00
-- url     : https://prove2.me/submissions/f464f7ad-d015-4541-a250-cca86599832e

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_0f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCentralCoordinateDetermined
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.CoSkew
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution {σ : E →ₐ[F] E} {d d₁ : ℕ} {W : Spc F E d} {H' : Plane E d d₁} {u : UA σ W.J}
    (hu : u ∈ unip σ W H') : mat u *ᵥ incV F H'.x = incV F H'.x ∧
      ∀ z, ∃ a : AE F E, mat u *ᵥ (incM F H'.ι *ᵥ z) = incM F H'.ι *ᵥ z + a • incV F H'.x := by
  let S : Subgroup (UA σ W.J) :=
    { carrier := {u | mat u *ᵥ incV F H'.x = incV F H'.x ∧
        ∀ z, ∃ a : AE F E, mat u *ᵥ (incM F H'.ι *ᵥ z) = incM F H'.ι *ᵥ z + a • incV F H'.x}
      one_mem' := ⟨by simp [mat], fun z => ⟨0, by simp [mat]⟩⟩
      mul_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        have hm : mat (a * b) = mat a * mat b := rfl
        refine ⟨by rw [hm, ← Matrix.mulVec_mulVec, hb, ha], fun z => ?_⟩
        obtain ⟨p, hp⟩ := hb' z
        obtain ⟨q, hq⟩ := ha' z
        refine ⟨q + p, ?_⟩
        rw [hm, ← Matrix.mulVec_mulVec, hp, Matrix.mulVec_add, Matrix.mulVec_smul, hq, ha, add_smul]
        abel
      inv_mem' := by
        rintro a ⟨ha, ha'⟩
        have hi : mat a⁻¹ * mat a = 1 := by simp [mat]
        have hx : mat a⁻¹ *ᵥ incV F H'.x = incV F H'.x := by
          conv_lhs => rw [← ha]
          rw [Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]
        refine ⟨hx, fun z => ?_⟩
        obtain ⟨p, hp⟩ := ha' z
        refine ⟨-p, ?_⟩
        have hz : incM F H'.ι *ᵥ z = mat a *ᵥ (incM F H'.ι *ᵥ z) - p • incV F H'.x := by rw [hp]; abel
        conv_lhs => rw [hz]
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hi, Matrix.one_mulVec, Matrix.mulVec_smul, hx, neg_smul,
          sub_eq_add_neg] }
  exact (Subgroup.closure_le S).mpr (fun _ h => h) hu
