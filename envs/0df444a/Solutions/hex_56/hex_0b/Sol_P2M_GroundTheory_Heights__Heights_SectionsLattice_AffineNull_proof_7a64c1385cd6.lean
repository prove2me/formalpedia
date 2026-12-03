-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SectionsLattice_AffineNull_proof_7a64c1385cd6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T02:39:20.201812+00:00
-- url     : https://prove2.me/submissions/8aca860f-0ab1-43ae-ac25-c1235a648861

import Mathlib
import Definitions.hex_95.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ReducedTensors_StatementsInj
import Definitions.hex_12.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_ReducedTensors_Imports
import Definitions.hex_de.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ReducedTensors_PAffineNull
import Theorems.hex_b3.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_SectionsLattice_eq_zero_of_forall_algHom_complex_01a5a1238cf2
import Theorems.hex_a8.hex_fe.Thm_GroundTheory_Arith_SchemeCoh_H_smul_def
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_83.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_ComplexAt_algebraMap_apply_de37bb391a59
import Theorems.hex_50.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_Via_algebraMap_apply_2ab0efe72b9a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField TensorProduct ComplexAt
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLattice
namespace GroundTheory.Heights₂.Heights.SectionsLattice
namespace AffineNull
theorem _root_.solution (h : BaseChangeReduced.Statement) : AffineNull.Statement := by
  classical
  intro K _ _ σ B _ _ hfin hred ι _ z hz f hf
  set w : ι → ℂ := fun i ↦ (ofComplex σ).symm (z i) with hw
  let : Algebra K ℂ := σ.toAlgebra

  have hind : ∀ c : ι → K, ∑ i, c i • w i = 0 → ∀ i, c i = 0 := by
    intro c hc
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (𝓞 K))
      (Finset.univ.image c)
    choose a ha using fun i ↦ hb (c i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hbK : ((b : 𝓞 K) : K) ≠ 0 :=
      RingOfIntegers.coe_ne_zero_iff.mpr (nonZeroDivisors.ne_zero b.2)
    have hsum : ∑ i, a i • z i = 0 := by
      have : ∑ i, a i • z i = ofComplex σ (σ ((b : 𝓞 K) : K) * ∑ i, c i • w i) := by
        rw [Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ComplexAt.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra, ← mul_assoc,
          ← map_mul, show ((a i : 𝓞 K) : K) = (b : 𝓞 K) * c i from (ha i).trans (Algebra.smul_def _ _)]
        rfl
      rw [this, hc, mul_zero, map_zero]
    intro i
    have := Fintype.linearIndependent_iff.mp hz a hsum i
    have h2 := (ha i).symm
    rw [this, map_zero, Algebra.smul_def] at h2
    exact (mul_eq_zero.mp h2).resolve_left hbK

  have := hfin
  let R := K ⊗[𝓞 K] B
  let : Algebra B R := Algebra.TensorProduct.rightAlgebra
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors (𝓞 K))) R :=
    IsLocalization.tensorRight _ _
  have hredR : IsReduced R :=
    isReduced_localizationPreserves (Algebra.algebraMapSubmonoid B (nonZeroDivisors (𝓞 K))) R hred
  have : IsReduced (ℂ ⊗[K] R) := h K ℂ R hredR

  let r : ι → R := fun i ↦ (1 : K) ⊗ₜ f i
  have hg : ∑ i, w i ⊗ₜ[K] r i = 0 := by
    apply eq_zero_of_forall_algHom_complex
    intro ψ
    let φ : B →+* ℂ := ψ.toRingHom.comp ((Algebra.TensorProduct.includeRight :
      R →ₐ[K] ℂ ⊗[K] R).toRingHom.comp (Algebra.TensorProduct.includeRight :
        B →ₐ[𝓞 K] R).toRingHom)
    have hφ : φ.comp (algebraMap (𝓞 K) B) = ProjScheme.intEmb σ := by
      ext a
      have e1 : ((algebraMap (𝓞 K) K a) ⊗ₜ[𝓞 K] (1 : B) : R) = algebraMap (𝓞 K) K a • (1 : R) := by
        rw [Algebra.TensorProduct.one_def, smul_tmul', smul_eq_mul, mul_one]
      have e2 := ψ.commutes (algebraMap K ℂ (algebraMap (𝓞 K) K a))
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at e2
      simp only [φ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        Algebra.TensorProduct.includeRight_apply]
      have e0 : (1 : K) ⊗ₜ[𝓞 K] algebraMap (𝓞 K) B a = algebraMap (𝓞 K) K a ⊗ₜ[𝓞 K] (1 : B) := by
        rw [Algebra.algebraMap_eq_smul_one (A := B) a, ← smul_tmul,
          Algebra.algebraMap_eq_smul_one (A := K) a]
      rw [e0, e1, ← smul_tmul, Algebra.smul_def, mul_one]
      exact e2
    have := hf φ hφ
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) this
    rw [show w i ⊗ₜ[K] r i = w i • ((1 : ℂ) ⊗ₜ[K] r i) by rw [smul_tmul', smul_eq_mul, mul_one],
      map_smul, smul_eq_mul]
    rfl
  obtain ⟨k, c, y, h1, h2⟩ := vanishesTrivially_of_sum_tmul_eq_zero_of_rTensor_injective K
    (Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective) hg
  intro i
  have hri : algebraMap B R (f i) = 0 := by
    change r i = 0
    rw [h1 i]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hind (fun i ↦ c i j) (h2 j) i, zero_smul]
  obtain ⟨⟨_, d, hd, rfl⟩, hm⟩ :=
    (IsLocalization.map_eq_zero_iff (Algebra.algebraMapSubmonoid B (nonZeroDivisors (𝓞 K))) R _).mp hri
  exact ⟨d, nonZeroDivisors.ne_zero hd, by rw [Algebra.smul_def]; exact hm⟩
end AffineNull
end GroundTheory.Heights₂.Heights.SectionsLattice
