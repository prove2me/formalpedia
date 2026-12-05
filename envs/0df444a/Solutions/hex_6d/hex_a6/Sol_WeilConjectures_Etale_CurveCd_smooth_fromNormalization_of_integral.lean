-- Prove2me | solution 1 for WeilConjectures.Etale.CurveCd.smooth_fromNormalization_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:48:48.590094+00:00
-- url     : https://prove2.me/submissions/269ec046-a727-47fb-84ef-11ba4b71831b

import Mathlib
import Theorems.hex_df.hex_45.Thm_WeilConjectures_Etale_CurveCd_finite_integralClosure_sections_prime
import Theorems.hex_a9.hex_2f.Thm_WeilConjectures_Etale_CurveCd_isIntegrallyClosed_sections
import Theorems.hex_76.hex_06.Thm_WeilConjectures_Etale_RfShriek_topologicalKrullDim_le_of_isIntegralHom
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction
import Theorems.hex_9c.hex_48.Thm_Algebra_Smooth_of_isIntegrallyClosed_of_krullDimLE_one_of_perfectField

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.CurveCd.smooth_fromNormalization_of_integral`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.CurveCd

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K]

theorem smooth_integralClosure_of_domain (k : Type) [Field k] [PerfectField k] (A R : Type)
    [CommRing A] [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra k A] [Algebra A R]
    [Algebra k R] [IsScalarTower k A R] [Algebra.FiniteType k A]
    [Module.Finite A (integralClosure A R)] [Ring.KrullDimLE 1 (integralClosure A R)] :
    Algebra.Smooth k (integralClosure A R) := by
  haveI : IsIntegrallyClosed (integralClosure A R) :=
    IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn (R := integralClosure A R)
      (S := R)
  haveI : Algebra.FiniteType A (integralClosure A R) := inferInstance
  haveI : Algebra.FiniteType k (integralClosure A R) := Algebra.FiniteType.trans (S := A)
    inferInstance inferInstance
  exact Algebra.Smooth.of_isIntegrallyClosed_of_krullDimLE_one_of_perfectField k _

section Skeleton

variable {Z : Scheme.{0}} (c : Z ⟶ Spec (.of K)) [IsProper c]

theorem smooth_of_isEmpty {X Y : Scheme.{0}} [IsEmpty X] (g : X ⟶ Y) : Smooth g :=
  IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth) (ι := PEmpty.{1}) (fun i ↦ i.elim)
    (by ext x; exact isEmptyElim x) fun i ↦ i.elim

/-- Normalizing into a normal integral scheme gives a smooth curve over an algebraically closed field -/
theorem _root_.solution {W : Scheme.{0}} [IsIntegral W] (f : W ⟶ Z)
    [QuasiCompact f] [QuasiSeparated f] [LocallyOfFiniteType f]
    (hW : ∀ x : W, IsIntegrallyClosed (W.presheaf.stalk x)) (hdim : topologicalKrullDim Z ≤ 1) :
    Smooth (f.fromNormalization ≫ c) := by
  refine IsZariskiLocalAtSource.of_openCover (P := @Smooth) f.normalizationOpenCover
    fun (U : Z.affineOpens) ↦ ?_
  rw [← Category.assoc, f.ι_fromNormalization, Category.assoc]
  obtain ⟨φ, hφ⟩ : ∃ φ, U.2.fromSpec ≫ c = Spec.map φ :=
    ⟨Spec.preimage _, (Spec.map_preimage _).symm⟩
  have hφft : φ.hom.FiniteType := by
    have : LocallyOfFiniteType (Spec.map φ) := hφ ▸ inferInstance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp this
  rw [hφ, ← Spec.map_comp]
  letI := (f.app U.1).hom.toAlgebra
  by_cases hne : Nonempty (f ⁻¹ᵁ U.1)
  swap
  · haveI : Subsingleton Γ(W, f ⁻¹ᵁ U.1) := by
      have h0 : f ⁻¹ᵁ U.1 = ⊥ := by
        ext x
        simp only [TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
        exact fun hx ↦ hne ⟨⟨x, hx⟩⟩
      rw [h0]
      infer_instance
    haveI : IsEmpty (f.normalizationOpenCover.X U) := by
      change IsEmpty (PrimeSpectrum (integralClosure Γ(Z, U.1) Γ(W, f ⁻¹ᵁ U.1)))
      infer_instance
    exact smooth_of_isEmpty _
  haveI := hne
  haveI : IsIntegrallyClosed Γ(W, f ⁻¹ᵁ U.1) := isIntegrallyClosed_sections hW _
  letI : Algebra K Γ(Z, U.1) := φ.hom.toAlgebra
  letI : Algebra K Γ(W, f ⁻¹ᵁ U.1) := ((f.app U.1).hom.comp φ.hom).toAlgebra
  haveI : IsScalarTower K Γ(Z, U.1) Γ(W, f ⁻¹ᵁ U.1) := .of_algebraMap_eq' rfl
  haveI : Algebra.FiniteType K Γ(Z, U.1) := hφft
  haveI : Module.Finite Γ(Z, U.1) (integralClosure Γ(Z, U.1) Γ(W, f ⁻¹ᵁ U.1)) :=
    WeilConjectures.Etale.CurveCd.finite_integralClosure_sections_prime K c f U.2
  have hdB : topologicalKrullDim (f.normalizationOpenCover.X U) ≤ 1 :=
    (((f.normalizationOpenCover.f U).isOpenEmbedding.isInducing.topologicalKrullDim_le).trans
      (RfShriek.topologicalKrullDim_le_of_isIntegralHom f.fromNormalization)).trans hdim
  haveI : Ring.KrullDimLE 1 (integralClosure Γ(Z, U.1) Γ(W, f ⁻¹ᵁ U.1)) := by
    rw [Ring.krullDimLE_iff, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact_mod_cast hdB
  have hs := smooth_integralClosure_of_domain K Γ(Z, U.1) Γ(W, f ⁻¹ᵁ U.1)
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  have heq : algebraMap K (integralClosure Γ(Z, U.1) Γ(W, f ⁻¹ᵁ U.1)) =
      (φ ≫ f.normalizationDiagramMap.app (.op U.1)).hom :=
    RingHom.ext fun k ↦ Subtype.ext rfl
  rw [← heq]
  exact (RingHom.smooth_algebraMap (R := K)
    (S := integralClosure Γ(Z, U.1) Γ(W, f ⁻¹ᵁ U.1))).mpr hs

end Skeleton

end WeilConjectures.Etale.CurveCd
end

end
