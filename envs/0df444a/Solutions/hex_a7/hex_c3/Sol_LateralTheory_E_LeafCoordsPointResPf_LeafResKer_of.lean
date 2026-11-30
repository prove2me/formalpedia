-- Prove2me | solution 1 for LateralTheory.E.LeafCoordsPointResPf.LeafResKer_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:10:01.231737+00:00
-- url     : https://prove2.me/submissions/971ffcdf-a996-44f9-97e3-837090ef4b61

import Definitions.hex_f7.hex_81.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfY
import Definitions.hex_d5.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_LeafResKerPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_f3.hex_93.Thm_LateralTheory_E_LeafCoordsPointPf_clear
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
namespace LateralTheory.E.LeafCoordsPointResPf
theorem _root_.solution : LeafResKer := by
  intro d e A B _ _ _ I _ _ P _ hIP
  set K := P.ResidueField
  set C := B ⧸ I
  set S : Submodule K (K ⊗[B] Ω[B⁄A]) := Submodule.span K (Set.range fun x : I =>
      (1 : K) ⊗ₜ[B] KaehlerDifferential.D A B (x : B))
  let g : Ω[B⁄A] →ₗ[B] Ω[C⁄A] := (KaehlerDifferential.map A A B C).restrictScalars B
  have hI : ∀ a ∈ I, (Algebra.ofId B K) a = 0 := fun a ha => by
    simp only [Algebra.ofId_apply]
    exact (Ideal.algebraMap_residueField_eq_zero).mpr (hIP ha)
  let φ : C →ₗ[B] K := (Ideal.Quotient.liftₐ I (Algebra.ofId B K) hI).toLinearMap
  have hφ1 : φ 1 = 1 := by simp [φ]

  have h2 : ∀ ω : Ω[B⁄A], g ω = 0 → (1 : K) ⊗ₜ[B] ω ∈ S := by
    intro ω hω
    have hm : KaehlerDifferential.mapBaseChange A B C ((1 : C) ⊗ₜ[B] ω) = 0 := by
      rw [KaehlerDifferential.mapBaseChange_tmul, one_smul]; exact hω
    obtain ⟨y, hy⟩ := (KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange A B C
      Ideal.Quotient.mk_surjective ((1 : C) ⊗ₜ[B] ω)).mp hm
    obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ y
    rw [KaehlerDifferential.kerCotangentToTensor_toCotangent] at hy
    have hx : (x : B) ∈ I := by
      have := x.2; rw [RingHom.mem_ker] at this; exact Ideal.Quotient.eq_zero_iff_mem.mp this
    have := congrArg (LinearMap.rTensor (Ω[B⁄A]) φ) hy
    simp only [LinearMap.rTensor_tmul, hφ1] at this
    rw [← this]
    exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
  have hex := lTensor_exact K (LinearMap.exact_subtype_ker_map g)
    (KaehlerDifferential.map_surjective_of_surjective A A B C Ideal.Quotient.mk_surjective)
  intro z hz
  rw [LinearMap.mem_ker] at hz
  have hz' : LinearMap.lTensor K g z = 0 := by
    rw [← hz, nu]; rfl
  obtain ⟨w, rfl⟩ := (hex z).mp hz'
  clear hz hz'
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul k n =>
    rw [LinearMap.lTensor_tmul]
    have : k ⊗ₜ[B] ((LinearMap.ker g).subtype n) = k • ((1 : K) ⊗ₜ[B] (n : Ω[B⁄A])) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl
    rw [this]
    exact S.smul_mem k (h2 n n.2)
  | add a b ha hb => rw [map_add]; exact S.add_mem ha hb
end LateralTheory.E.LeafCoordsPointResPf
