-- Prove2me | solution 1 for LateralTheory.E.LeafCoordsPointResPf.delta_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:07:32.304888+00:00
-- url     : https://prove2.me/submissions/936304e8-5af4-4f8c-aba8-83f8c4db3418

import Definitions.hex_d0.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPf
import Definitions.hex_f6.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfDelta
import Theorems.hex_d0.hex_7d.Thm_LateralTheory_E_LeafCoordsPointResPf_delta_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_b2.hex_c8.Thm_LateralTheory_E_LeafCoordsPf_conormal_retraction
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoordsPointResPf
open LateralTheory.E.LeafCoordsPf LateralTheory.E.LeafCoordsPointPf
open scoped TensorProduct
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal B) (P : Ideal B) [P.IsPrime]
namespace LateralTheory.E.LeafCoordsPointResPf
theorem _root_.solution (n m : ℕ) (hB : Algebra.IsStandardSmoothOfRelativeDimension n A B)
    (hBI : Algebra.IsStandardSmoothOfRelativeDimension m A (B ⧸ I)) (hIP : I ≤ P) :
    Function.Injective (delta (A := A) I P hIP) := by
  obtain ⟨l, hl⟩ := conormal_retraction I n m hB hBI
  let ρ0 : Ω[B⁄A] →ₗ[B] P.ResidueField ⊗[B] I :=
    cot I P hIP ∘ₗ (l.restrictScalars B) ∘ₗ TensorProduct.mk B (B ⧸ I) Ω[B⁄A] 1
  let ρ := LinearMap.liftBaseChange P.ResidueField ρ0
  have h1 : ∀ x : I, ρ ((1 : P.ResidueField) ⊗ₜ[B] KaehlerDifferential.D A B (x : B)) =
      (1 : P.ResidueField) ⊗ₜ[B] x := by
    intro x
    have hx : (x : B) ∈ RingHom.ker (algebraMap B (B ⧸ I)) :=
      RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr x.2)
    have e1 : (1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D A B (x : B) =
        KaehlerDifferential.kerCotangentToTensor A B (B ⧸ I)
          ((RingHom.ker (algebraMap B (B ⧸ I))).toCotangent ⟨x, hx⟩) :=
      (KaehlerDifferential.kerCotangentToTensor_toCotangent A B (B ⧸ I) ⟨x, hx⟩).symm
    have e2 := LinearMap.congr_fun hl ((RingHom.ker (algebraMap B (B ⧸ I))).toCotangent ⟨x, hx⟩)
    simp only [ρ, ρ0, LinearMap.liftBaseChange_tmul, one_smul, LinearMap.coe_comp, Function.comp_apply,
      TensorProduct.mk_apply, LinearMap.coe_restrictScalars]
    rw [e1]
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply] at e2
    rw [e2]
    rfl
  have key : ∀ z, ρ (delta (A := A) I P hIP z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul k x =>
      rw [delta_tmul, LinearMap.map_smul, h1, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  exact Function.LeftInverse.injective key
end LateralTheory.E.LeafCoordsPointResPf
