-- Prove2me | solution 1 for CoverDenseAlt.kills_over_of_square_zero_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:17:48.685621+00:00
-- url     : https://prove2.me/submissions/0a444afa-4397-4760-aa17-7c3511e7a7c0

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_62.hex_55.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_SquareZeroDeformationAdditivity
import Definitions.hex_fa.hex_fc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLieLieModel
import Definitions.hex_b2.hex_e8.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_KillsOverOfSquareZeroIdeal
import Theorems.hex_7a.hex_9d.Thm_CoverDenseAlt_val_one
import Theorems.hex_4a.hex_d2.Thm_CoverDenseAlt_val_prim
import Theorems.hex_d2.hex_4d.Thm_CoverDenseAlt_prim_eq
import Theorems.hex_d7.hex_85.Thm_CoverDenseAlt_exists_affine
import Theorems.hex_91.hex_db.Thm_CoverDenseAlt_val_ext
import Theorems.hex_9e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_TorusModel_charVal_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open TensorProduct
open CoverDenseAlt
namespace CoverDenseAlt
theorem _root_.solution : ∀ (S : Scheme.{0}) (G : Over S) [GrpObj G] (X : Type) [AddCommGroup X] (u : splitTorus S X ⟶ G) [IsMonHom u] (Y : AddSubgroup X) (B : Type) [CommRing B] [IsLocalRing B] (b : Sp B ⟶ S) (I : Ideal B), I ^ 2 = ⊥ → KillsOver u Y (spMap (Ideal.Quotient.mk I) ≫ b) → KillsOver u Y b := by
  intro S G _ X _ u _ Y B _ _ b I hI hk A _ g t ht
  obtain ⟨U, hU, hb⟩ := exists_affine b
  obtain ⟨W, hW, ho⟩ := exists_affine (1 : Over.mk b ⟶ G).left
  let M := X ⧸ Y
  let R := AddMonoidAlgebra B M
  let c0 : Multiplicative X →* Rˣ := MonoidHom.toHomUnits
    ((AddMonoidAlgebra.of B M).comp (AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' Y)))
  obtain ⟨t0, ht0⟩ := GlobalTheory.CompanionTheory.Ar.TorusModel.exists_charVal (spMap (algebraMap B R) ≫ b) c0
  have hv0 : ∀ χ : X, charVal t0 χ = AddMonoidAlgebra.single (QuotientAddGroup.mk χ : M) (1 : B) := by
    intro χ
    rw [ht0]
    rfl
  have hY0 : ∀ y ∈ Y, charVal t0 y = 1 := by
    intro y hy
    rw [hv0, (QuotientAddGroup.eq_zero_iff y).mpr hy]
    rfl
  have hk0 : t0 ≫ u = 1 := by
    apply Over.OverMorphism.ext
    refine val_ext hW (pt_in hI hk ho t0 hY0) (one_in ho _) (fun s => ?_)
    have hp := val_prim (g' := algebraMap B (R ⊗[B] R)) hI hk hU hb hW ho t0 hY0
      (Algebra.TensorProduct.includeLeft : R →ₐ[B] R ⊗[B] R).toRingHom
      (Algebra.TensorProduct.includeRight : R →ₐ[B] R ⊗[B] R).toRingHom
      (Bialgebra.comulAlgHom B R).toRingHom
      (AlgHom.comp_algebraMap (Algebra.TensorProduct.includeLeft : R →ₐ[B] R ⊗[B] R))
      (AlgHom.comp_algebraMap (Algebra.TensorProduct.includeRight : R →ₐ[B] R ⊗[B] R))
      (AlgHom.comp_algebraMap (Bialgebra.comulAlgHom B R)) ?_ s
    · rw [val_one ho _ s]
      exact prim_eq _ _ hp
    · intro χ
      rw [hv0]
      show Bialgebra.comulAlgHom B R (AddMonoidAlgebra.single _ 1) =
        (Algebra.TensorProduct.includeLeft : R →ₐ[B] R ⊗[B] R) (AddMonoidAlgebra.single _ 1) *
          (Algebra.TensorProduct.includeRight : R →ₐ[B] R ⊗[B] R) (AddMonoidAlgebra.single _ 1)
      rw [Bialgebra.comulAlgHom_apply, AddMonoidAlgebra.comul_single, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one,
        _root_.one_mul]
      simp only [CommSemiring.comul_apply, TensorProduct.map_tmul, AddMonoidAlgebra.lsingle_apply]
  let f : X →+ Additive A :=
    { toFun := fun x => Additive.ofMul (charVal t x)
      map_zero' := by
        rw [GlobalTheory.CompanionTheory.Ar.TorusModel.charVal_zero]
        rfl
      map_add' := fun x y => by
        rw [GlobalTheory.CompanionTheory.Ar.TorusModel.charVal_add]
        rfl }
  have hle : Y ≤ f.ker := by
    intro y hy
    rw [AddMonoidHom.mem_ker]
    show Additive.ofMul (charVal t y) = 0
    rw [ht y hy]
    rfl
  let q := QuotientAddGroup.lift Y f hle
  let F : Multiplicative M →* A :=
    { toFun := fun m => Additive.toMul (q (Multiplicative.toAdd m))
      map_one' := by
        rw [toAdd_one, map_zero]
        rfl
      map_mul' := fun x y => by
        rw [toAdd_mul, map_add]
        rfl }
  let φ : R →+* A := AddMonoidAlgebra.liftNCRingHom g F (fun _ _ => Commute.all _ _)
  have he : φ.comp (algebraMap B R) = g := by
    ext x
    show φ (AddMonoidAlgebra.single 0 x) = g x
    rw [AddMonoidAlgebra.liftNCRingHom_single]
    simp [F]
  have htt : t = tm b φ he ≫ t0 := by
    apply GlobalTheory.CompanionTheory.Ar.TorusModel.charVal_ext
    intro χ
    rw [charVal_tm, hv0, AddMonoidAlgebra.liftNCRingHom_single, map_one, _root_.one_mul]
    rfl
  rw [htt, Category.assoc, hk0, comp_one]
end CoverDenseAlt
