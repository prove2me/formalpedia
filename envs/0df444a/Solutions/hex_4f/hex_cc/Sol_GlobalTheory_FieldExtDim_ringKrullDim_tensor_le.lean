-- Prove2me | solution 1 for GlobalTheory.FieldExtDim.ringKrullDim_tensor_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:19:37.802107+00:00
-- url     : https://prove2.me/submissions/e5f6762c-a13c-41c7-9ee5-801b17707a96

import Mathlib
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
import Definitions.hex_b5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimFieldBaseChangeLe
import Theorems.hex_fc.hex_b1.Thm_GlobalTheory_FieldExtDim_ringKrullDim_le_of_isIntegral
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic
open GlobalTheory.ThickeningDetermines (secIdeal)
open scoped TensorProduct
open GlobalTheory GlobalTheory.FieldExtDim
namespace GlobalTheory.FieldExtDim
theorem _root_.solution (k K A : Type) [Field k] [Field K] [Algebra k K] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] : ringKrullDim (K ⊗[k] A) ≤ ringKrullDim A := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · have : Subsingleton (K ⊗[k] A) := by
      refine ⟨fun x y => ?_⟩
      have h0 : (1 : K ⊗[k] A) = 0 := by
        rw [Algebra.TensorProduct.one_def, Subsingleton.elim (1 : A) 0, TensorProduct.tmul_zero]
      rw [← mul_one x, ← mul_one y, h0, mul_zero, mul_zero]
    rw [ringKrullDim_eq_bot_of_subsingleton]
    exact bot_le
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  let P := MvPolynomial (Fin s) k
  letI : Algebra P A := g.toRingHom.toAlgebra
  have hiA : Algebra.IsIntegral P A := ⟨hfin.to_isIntegral⟩
  have : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).2 hinj
  have hdA : ringKrullDim A = s := by
    rw [GlobalTheory.ringKrullDim_eq_of_isIntegral P A, MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
  let B := K ⊗[k] P
  have hdB : ringKrullDim B = s := by
    rw [ringKrullDim_eq_of_ringEquiv (MvPolynomial.scalarRTensorAlgEquiv (R := k) (N := K)
      (σ := Fin s)).toRingEquiv, MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
  let φ : B →ₐ[K] K ⊗[k] A := Algebra.TensorProduct.map (AlgHom.id K K) g
  letI : Algebra B (K ⊗[k] A) := φ.toRingHom.toAlgebra
  have hcomp : (algebraMap B (K ⊗[k] A)).comp
      (Algebra.TensorProduct.includeRight : P →ₐ[k] B).toRingHom =
      (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A).toRingHom.comp (algebraMap P A) := by
    refine RingHom.ext fun p => ?_
    change φ ((1 : K) ⊗ₜ[k] p) = (1 : K) ⊗ₜ[k] g p
    rw [Algebra.TensorProduct.map_tmul]
    rfl
  have hint : Algebra.IsIntegral B (K ⊗[k] A) := ⟨fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact isIntegral_zero
    | tmul c a =>
      have h1 : IsIntegral B ((Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A) a) :=
        IsIntegral.map_of_comp_eq _ _ hcomp (Algebra.IsIntegral.isIntegral a)
      have h2 : IsIntegral B (algebraMap B (K ⊗[k] A) (c ⊗ₜ 1)) := isIntegral_algebraMap
      have he : c ⊗ₜ[k] a = algebraMap B (K ⊗[k] A) (c ⊗ₜ 1) *
          (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A) a := by
        change c ⊗ₜ[k] a = φ (c ⊗ₜ[k] (1 : P)) * ((1 : K) ⊗ₜ[k] a)
        rw [Algebra.TensorProduct.map_tmul, map_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          one_mul]
        rfl
      rw [he]
      exact h2.mul h1
    | add x y hx hy => exact hx.add hy⟩
  calc ringKrullDim (K ⊗[k] A) ≤ ringKrullDim B := ringKrullDim_le_of_isIntegral B _
    _ = ringKrullDim A := hdB.trans hdA.symm
end GlobalTheory.FieldExtDim
