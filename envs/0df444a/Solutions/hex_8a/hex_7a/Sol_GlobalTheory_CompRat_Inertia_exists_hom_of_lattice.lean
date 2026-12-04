-- Prove2me | solution 1 for GlobalTheory.CompRat.Inertia.exists_hom_of_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:06:54.910152+00:00
-- url     : https://prove2.me/submissions/d45ca937-3995-4ddb-a500-185ffe243ea1

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_ef.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CmHostRootComplexEqPmSqrt
import Definitions.hex_2e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MultiplierIffExistsHom
import Definitions.hex_d3.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsGrpPullbackOfLattice
import Theorems.hex_c4.hex_40.Thm_GlobalTheory_EllipticHom_exists_coord
import Theorems.hex_f1.hex_9d.Thm_GlobalTheory_exists_hom_of_linear_scaling_hermForm
import Theorems.hex_30.hex_04.Thm_GlobalTheory_hermForm_principal_dim_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CompRat GlobalTheory.CompRat.Inertia
open GlobalTheory.WeierstrassCurve GlobalTheory.UnifCoord GlobalTheory.PeriodicWeierstrass PeriodPair GlobalTheory.CompRat.Weber
namespace GlobalTheory.CompRat.Inertia
theorem _root_.solution (P Q : Out.PolAV (Sp ℂ)) (g1 : P.g = 1) (g2 : Q.g = 1) (u : HolUnif P.A P.L P.g)
    (u' : HolUnif Q.A Q.L Q.g) (hu : IsThetaUnif u) (hu' : IsThetaUnif u') (L : PeriodPair) (w : Fin P.g → ℂ)
    (w' : Fin Q.g → ℂ) (w0 : w ≠ 0) (w0' : w' ≠ 0) (hΛ : ∀ z, z ∈ L.lattice ↔ z • w ∈ u.Λ)
    (hΛ' : ∀ z, z ∈ L.lattice ↔ z • w' ∈ u'.Λ) :
    ∃ f : P.A ⟶ Q.A, IsMonHom f ∧ ∀ z : ℂ, u'.ex (z • w') = u.ex (z • w) ≫ f := by
  obtain ⟨Hm, χ, Ef, hA, -, -, hθ, hE, hEb⟩ := hu
  obtain ⟨Hm', χ', Ef', hA', -, -, hθ', hE', hEb'⟩ := hu'
  have hH := hermForm_principal_dim_one _ u.Λ w L Hm Ef g1 w0 hΛ hA.1 (hA.2.1 w w0) hE hEb
  have hH' := hermForm_principal_dim_one _ u'.Λ w' L Hm' Ef' g2 w0' hΛ' hA'.1 (hA'.2.1 w' w0') hE' hEb'
  obtain ⟨c, hc, hc1⟩ := EllipticHom.exists_coord g1 w0
  let F : (Fin P.g → ℂ) →ₗ[ℂ] (Fin Q.g → ℂ) := c.smulRight w'
  have hF : ∀ x, F x = c x • w' := fun x => rfl
  obtain ⟨f, hf, hFf⟩ := exists_hom_of_linear_scaling_hermForm P Q u u' Hm χ Hm' χ' hA hA'
    (fun k => (hθ k).2) (fun k => (hθ' k).1) F 1
    (fun l hl => by
      rw [hF, ← hΛ']
      exact (hΛ _).2 (by rwa [hc]))
    (fun x y => by
      have e := hH (c x) (c y)
      rw [hc, hc] at e
      rw [hF, hF, hH', e, Nat.cast_one, _root_.one_mul])
  refine ⟨f, hf, fun z => ?_⟩
  rw [← hFf, hF, map_smul, hc1, smul_eq_mul, _root_.mul_one]
end GlobalTheory.CompRat.Inertia
