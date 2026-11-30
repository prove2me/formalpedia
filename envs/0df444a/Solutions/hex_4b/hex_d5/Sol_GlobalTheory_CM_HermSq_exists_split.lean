-- Prove2me | solution 1 for GlobalTheory.CM.HermSq.exists_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:18:56.276659+00:00
-- url     : https://prove2.me/submissions/94beb7d4-25b9-401d-b3ac-9db163a74fda

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_6d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueCmHermitianLatticeForm
import Definitions.hex_9a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegersOfCmFieldConjStructure
import Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MultipleOfHermitianFormSumOfNorms
import Theorems.hex_d0.hex_21.Thm_GlobalTheory_CM_HermSq_IsSumOfNorms_congr
import Theorems.hex_bd.hex_24.Thm_GlobalTheory_CM_HermSq_IsSumOfNorms_zero
import Theorems.hex_14.hex_bc.Thm_GlobalTheory_CM_HermSq_IsSumOfNorms_one
import Theorems.hex_ff.hex_08.Thm_GlobalTheory_CM_HermSq_IsSumOfNorms_add
import Theorems.hex_b0.hex_a4.Thm_GlobalTheory_CM_HermSq_IsSumOfNorms_nsmul
import Theorems.hex_e6.hex_5c.Thm_GlobalTheory_CM_HermSq_IsSumOfNorms_comp
import Theorems.hex_63.hex_f8.Thm_GlobalTheory_CM_HermSq_IsSumOfNorms_sum
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_CM_HermSq_exists_step
import Theorems.hex_ed.hex_a0.Thm_GlobalTheory_CM_HermSq_exists_kill
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_bb.hex_cb.Thm_GlobalTheory_LiftsToDetOne_one
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.HermSq
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (br : R →+* R)
variable {br}
variable (g : M → M →ₗ[R] R) (herm : ∀ x y, g x y = br (g y x))
variable (pos : ∀ x, x ≠ 0 → ∃ q : ℕ, 1 ≤ q ∧ g x x = q)
include herm pos
namespace GlobalTheory.CM.HermSq
theorem _root_.solution {n : ℕ} (u w : Fin n → M) (fr : ∀ a, a = ∑ i, g (w i) a • u i) :
    ∃ (N m : ℕ) (l : M →ₗ[R] (Fin m → R)) (r : (Fin m → R) →ₗ[R] M), 1 ≤ N ∧ r ∘ₗ l = LinearMap.id ∧
      ∀ x y, (N : R) * g y x = ∑ k, l x k * br (l y k) := by
  classical
  obtain ⟨N, Z, hN, hZ, hB⟩ := exists_kill g herm pos u Finset.univ
  have hZ0 : ∀ a, Z a = 0 := fun a => by
    rw [fr a, map_sum]
    exact Finset.sum_eq_zero fun i hi => by rw [map_smul, hZ i hi, smul_zero]
  have hB' : IsSumOfNorms br (fun x y => (N : R) * g y x) := hB.congr fun x y => by simp [hZ0]
  have key : ∀ e : M, ∃ K : ℕ, IsSumOfNorms br (fun x y => (K : R) * g y x - g e x * br (g e y)) := by
    intro e
    by_cases he : e = 0
    · refine ⟨0, IsSumOfNorms.zero.congr fun x y => ?_⟩
      subst he
      rw [herm 0 x]; simp
    · obtain ⟨q, hq1, hq⟩ := pos _ he
      obtain ⟨Y, -, hY'⟩ := exists_step g herm _ q hq
      obtain ⟨c, hc⟩ : ∃ c : ℕ, N * q = c + 1 := ⟨N * q - 1, by have := Nat.mul_pos hN hq1; omega⟩
      have hc' : (N : R) * q = c + 1 := by exact_mod_cast congrArg (Nat.cast : ℕ → R) hc
      refine ⟨N * q ^ 2, ((hB'.comp Y).add ((IsSumOfNorms.one (g e)).nsmul c)).congr fun x y => ?_⟩
      simp only [hY']
      push_cast
      linear_combination (g e x * br (g e y)) * hc'
  choose K hK using key
  obtain ⟨J, _, l, hl⟩ := hB'.add (IsSumOfNorms.sum Finset.univ fun i => hK (w i))
  let eqv := Fintype.equivFin (Fin n ⊕ J)
  refine ⟨N + ∑ i, K (w i), Fintype.card (Fin n ⊕ J),
    LinearMap.pi fun k => Sum.elim (fun i => g (w i)) l (eqv.symm k),
    ∑ i, (LinearMap.proj (eqv (Sum.inl i)) : (Fin _ → R) →ₗ[R] R).smulRight (u i), by omega, ?_, fun x y => ?_⟩
  · ext a
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      LinearMap.pi_apply, Equiv.symm_apply_apply, Sum.elim_inl, LinearMap.id_apply]
    exact (fr a).symm
  · simp only [LinearMap.pi_apply]
    rw [eqv.symm.sum_comp (fun k => Sum.elim (fun i => g (w i)) l k x * br (Sum.elim (fun i => g (w i)) l k y)),
      Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← hl x y]
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul]
    push_cast
    ring
end GlobalTheory.CM.HermSq
