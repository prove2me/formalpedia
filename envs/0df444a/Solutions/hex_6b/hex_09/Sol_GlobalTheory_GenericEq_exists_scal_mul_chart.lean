-- Prove2me | solution 1 for GlobalTheory.GenericEq.exists_scal_mul_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:36:44.210177+00:00
-- url     : https://prove2.me/submissions/400c0a02-3667-45c6-9a0e-c5a775d3c86b

import Mathlib
import Definitions.hex_fd.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoGenericOfDenseFibres
import Definitions.hex_cf.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsAffineOpenDisjointImageOfIsConstructible
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_63.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsScalMulEqZero
import Theorems.hex_60.hex_08.Thm_GlobalTheory_GenericEq_exists_smul_eq_zero
import Theorems.hex_70.hex_38.Thm_GlobalTheory_GenericEq_appTop_scal
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_08.hex_4b.Thm_GlobalTheory_GenericIso_isPullback_tensor
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TensorProduct
open GlobalTheory
open GlobalTheory.GenericEq
open GenericIso
namespace GlobalTheory.GenericEq
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (X : Over (Sp R)) [LocallyOfFiniteType X.hom] {Sg : Set (Sp R)} (hD : Dense Sg)
    (u : Γ(X.left, ⊤))
    (H : ∀ x ∈ Sg, ∃ (K : Type) (_ : Field K) (t : Sp K ⟶ Sp R), Set.range t = {x} ∧
      (pullback.fst X.hom t).appTop.hom u = 0)
    (A : CommRingCat.{0}) (j : Spec A ⟶ X.left) [IsOpenImmersion j] :
    ∃ a : R, a ≠ 0 ∧ j.appTop.hom (Out.scal X.hom a * u) = 0 := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (j ≫ X.hom)
  let : Algebra R A := φ.hom.toAlgebra
  have : Algebra.FiniteType R A := by
    have : LocallyOfFiniteType (Spec.map φ) := by rw [hφ]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 this
  have hφ' : Spec.map (CommRingCat.ofHom (algebraMap R A)) = j ≫ X.hom := hφ
  obtain ⟨a, ha0, ha⟩ := exists_smul_eq_zero (R := R) hD
    ((Scheme.ΓSpecIso A).hom.hom (j.appTop.hom u)) fun x hx => by
      obtain ⟨K, _, t, ht, hu⟩ := H x hx
      obtain ⟨ψ, rfl⟩ := Spec.map_surjective t
      let : Algebra R K := ψ.hom.toAlgebra
      refine ⟨K, inferInstance, inferInstance, ?_, ?_⟩
      · have : Spec.map ψ (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K) = x :=
          ht.le (Set.mem_range_self _)
        rw [← this]
        rfl
      · have w := (isPullback_tensor (R := R) K A).w
        rw [hφ', ← Category.assoc] at w
        have e := congrArg (fun k => k.appTop.hom u) (pullback.lift_fst _ _ w)
        simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at e
        erw [hu, map_zero] at e
        have n := congrArg (fun k => k.hom (j.appTop.hom u)) (Scheme.ΓSpecIso_naturality
          (CommRingCat.ofHom (Algebra.TensorProduct.includeRight
            (R := R) (A := K) (B := A)).toRingHom))
        simp only [CommRingCat.hom_comp, RingHom.comp_apply] at n
        erw [← e, map_zero] at n
        exact n.symm
  refine ⟨a, ha0, ?_⟩
  apply (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv.injective
  rw [map_zero, ← ha, map_mul, map_mul, appTop_scal, ← hφ]
  congr 1
  have n := congrArg (fun k => k.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom a))
    (Scheme.ΓSpecIso_naturality φ)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at n
  refine n.trans ?_
  rw [Iso.inv_hom_id_apply]
  rfl
end GlobalTheory.GenericEq
