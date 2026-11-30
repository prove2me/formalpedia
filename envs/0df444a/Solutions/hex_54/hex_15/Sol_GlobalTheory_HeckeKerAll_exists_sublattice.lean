-- Prove2me | solution 1 for GlobalTheory.HeckeKerAll.exists_sublattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:59:44.456094+00:00
-- url     : https://prove2.me/submissions/a2747469-32d0-45aa-a51c-807ee5885571

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_7d.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_HeckeKerZero
import Definitions.hex_8b.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsNsmulOfDvd
import Theorems.hex_92.hex_9a.Thm_GlobalTheory_HeckeTate_IsPart_exists_inv
import Theorems.hex_a4.hex_ae.Thm_GlobalTheory_HeckeTate_exists_local_iso
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.HeckeKerAll
open GlobalTheory.HeckeTate GlobalTheory.HeckeKerModel
namespace GlobalTheory.HeckeKerAll
theorem _root_.solution {R : Type} [CommRing R] [IsDedekindDomain R] {M : Type} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.IsTorsionFree R M] (P : Ideal R) (hP : P.IsMaximal) {i : ℕ}
    (hi : i ≤ Module.finrank R M) :
    ∃ L : Submodule R M, (∀ a ∈ P, ∀ x, a • x ∈ L) ∧ L.toAddSubgroup.index = Nat.card (R ⧸ P) ^ i := by
  classical
  have : P.IsPrime := hP.isPrime
  obtain ⟨φ, φ', s, hs, -, h2⟩ := GlobalTheory.HeckeTate.exists_local_iso (R := R) (M := M)
    (M' := Fin (Module.finrank R M) → R) (by simp) P
  obtain ⟨u, e, he, hue⟩ := hP.exists_inv hs
  let gL : M →ₗ[R] (Fin i → R ⧸ P) :=
    { toFun := fun x j => Ideal.Quotient.mk P (φ x (Fin.castLE hi j))
      map_add' := by
        intro x y
        funext j
        simp
      map_smul' := by
        intro c x
        funext j
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rfl }
  have hsurj : Function.Surjective gL := by
    intro t
    choose y0 hy0 using fun j => Ideal.Quotient.mk_surjective (I := P) (t j)
    let y : Fin (Module.finrank R M) → R := fun k => if h : (k : ℕ) < i then y0 ⟨k, h⟩ else 0
    refine ⟨u • φ' y, ?_⟩
    funext j
    change Ideal.Quotient.mk P (φ (u • φ' y) (Fin.castLE hi j)) = t j
    rw [map_smul, h2, smul_smul, Pi.smul_apply, smul_eq_mul]
    have hyj : y (Fin.castLE hi j) = y0 j := by
      simp [y, j.2]
    rw [hyj, ← hy0 j, Ideal.Quotient.eq]
    have : u * s * y0 j - y0 j = -(e * y0 j) := by
      linear_combination (y0 j) * hue
    rw [this]
    exact P.neg_mem (P.mul_mem_right _ he)
  refine ⟨LinearMap.ker gL, ?_, ?_⟩
  · intro c hc x
    rw [LinearMap.mem_ker]
    funext j
    change Ideal.Quotient.mk P (φ (c • x) (Fin.castLE hi j)) = 0
    rw [map_smul, Pi.smul_apply, smul_eq_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact P.mul_mem_right _ hc
  · have hk : (LinearMap.ker gL).toAddSubgroup = (gL.toAddMonoidHom).ker := rfl
    rw [hk, AddSubgroup.index_eq_card,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv]
    simp [Nat.card_fun]
end GlobalTheory.HeckeKerAll
