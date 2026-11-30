-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartAlg.etale_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:39:09.606635+00:00
-- url     : https://prove2.me/submissions/241bc25c-b259-4116-a2b6-c3a8a15e8e63

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartAlg
variable {O R G : Type} [CommRing O] [CommRing R] [CommRing G] [Algebra O R] [Algebra O G]
namespace GlobalTheory.CompanionTheory.ChartAlg
theorem _root_.solution {d : ℕ} (t : Fin d → G)
    (h : (MvPolynomial.eval₂Hom (algebraMap O G) t : MvPolynomial (Fin d) O →+* G).Etale) :
    (MvPolynomial.eval₂Hom (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[O] G)
      (fun i => (1 : R) ⊗ₜ[O] t i)).Etale := by
  let f : MvPolynomial (Fin d) O →+* G := MvPolynomial.eval₂Hom (algebraMap O G) t
  let g : MvPolynomial (Fin d) R →+* R ⊗[O] G :=
    MvPolynomial.eval₂Hom Algebra.TensorProduct.includeLeftRingHom (fun i => (1 : R) ⊗ₜ[O] t i)
  letI a1 : Algebra (MvPolynomial (Fin d) O) G := f.toAlgebra
  letI a2 : Algebra (MvPolynomial (Fin d) R) (R ⊗[O] G) := g.toAlgebra
  letI a3 : Algebra (MvPolynomial (Fin d) O) (R ⊗[O] G) :=
    (g.comp (MvPolynomial.map (algebraMap O R))).toAlgebra
  letI a4 : Algebra G (R ⊗[O] G) := Algebra.TensorProduct.rightAlgebra
  letI a5 : Algebra (MvPolynomial (Fin d) O) (MvPolynomial (Fin d) R) := MvPolynomial.algebraMvPolynomial
  haveI t1 : IsScalarTower O (MvPolynomial (Fin d) O) G := .of_algebraMap_eq' (by
    ext a
    simp [RingHom.algebraMap_toAlgebra, f, MvPolynomial.algebraMap_eq])
  haveI t2 : IsScalarTower O (MvPolynomial (Fin d) O) (MvPolynomial (Fin d) R) := .of_algebraMap_eq' (by
    ext a
    simp [MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_apply])
  haveI t3 : IsScalarTower R (MvPolynomial (Fin d) R) (R ⊗[O] G) := .of_algebraMap_eq' (by
    ext a
    simp [RingHom.algebraMap_toAlgebra, g, MvPolynomial.algebraMap_eq])
  haveI t4 : IsScalarTower O (MvPolynomial (Fin d) R) (R ⊗[O] G) := .of_algebraMap_eq' (by
    refine RingHom.ext fun a => ?_
    change _ = g (algebraMap O (MvPolynomial (Fin d) R) a)
    rw [MvPolynomial.algebraMap_apply]
    simp only [g, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
    rfl)
  haveI t5 : IsScalarTower (MvPolynomial (Fin d) O) (MvPolynomial (Fin d) R) (R ⊗[O] G) := .of_algebraMap_eq' rfl
  haveI t6 : IsScalarTower (MvPolynomial (Fin d) O) G (R ⊗[O] G) := .of_algebraMap_eq' (by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_
    · change g (MvPolynomial.map _ (MvPolynomial.C a)) = (1 : R) ⊗ₜ[O] f (MvPolynomial.C a)
      simp only [g, f, MvPolynomial.map_C, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      change (algebraMap O R a) ⊗ₜ[O] (1 : G) = _
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    · change g (MvPolynomial.map _ (MvPolynomial.X i)) = (1 : R) ⊗ₜ[O] f (MvPolynomial.X i)
      simp [g, f])
  haveI t7 : IsScalarTower O G (R ⊗[O] G) := inferInstance
  have p1 : Algebra.IsPushout O (MvPolynomial (Fin d) O) R (MvPolynomial (Fin d) R) := inferInstance
  have p2 : Algebra.IsPushout O G R (R ⊗[O] G) := inferInstance
  have p3 := (Algebra.IsPushout.comp_iff O (MvPolynomial (Fin d) O) R (MvPolynomial (Fin d) R)
    (T := G) (T' := R ⊗[O] G)).1 p2
  exact RingHom.Etale.isStableUnderBaseChange (MvPolynomial (Fin d) O) G (MvPolynomial (Fin d) R) (R ⊗[O] G) h
end GlobalTheory.CompanionTheory.ChartAlg
