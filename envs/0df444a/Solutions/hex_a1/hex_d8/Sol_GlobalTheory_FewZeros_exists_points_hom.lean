-- Prove2me | solution 1 for GlobalTheory.FewZeros.exists_points_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:14:12.922497+00:00
-- url     : https://prove2.me/submissions/caaa6d74-1f02-4f02-ae5c-c7eb37f640eb

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_ca.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemiAbelianTorsionFiniteAndClosedPointFiniteOrde
import Definitions.hex_f7.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowEqTorus
import Definitions.hex_31.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CardTorsionZerosTwistLe
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusProdSec
import Definitions.hex_0c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ProdSurjectiveGeometricPoints
import Definitions.hex_35.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueOfIsAdicComplete
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_bb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CardTorsionTranslateZerosLt
import Theorems.hex_41.hex_86.Thm_GlobalTheory_FewZeros_finite_torsion_of_mulEquiv
import Theorems.hex_c7.hex_fa.Thm_GlobalTheory_FewZeros_exists_hom_of_extension
import Theorems.hex_d3.hex_e6.Thm_GlobalTheory_GeomSurj_exists_lift_of_surjective
import Theorems.hex_78.hex_06.Thm_GlobalTheory_SemiAbTorsion_finite_chars_pow_eq_one
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_de.hex_0f.Thm_GlobalTheory_TorsLift_exists_pow_eq_hom
import Theorems.hex_23.hex_1a.Thm_GlobalTheory_TorsLift_exists_pow_eq_unit
import Theorems.hex_59.hex_3d.Thm_GlobalTheory_TorsionLift_ptsEquiv_left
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.FewZeros
open IsLocalRing ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V] {D : DegData V (maximalIdeal V)}
  {A : PolAV (Spec (CommRingCat.of (FractionRing V)))} {G : Over (Spec (CommRingCat.of V))} [GrpObj G]
  [IsCommMonObj G]
namespace GlobalTheory.FewZeros
theorem _root_.solution (U : UnifPre (maximalIdeal V) D A G) {K : Type} [Field K] [IsAlgClosed K]
    (r : Sp K ⟶ Sp V) (hr : Set.range r = {closedPoint V}) {n : ℕ} (hn : 1 ≤ n) :
    ∃ p : (Over.mk r ⟶ G) →* (Over.mk r ⟶ D.toPre.P.A), Function.Surjective p ∧
      (∀ x, p x = 1 → ∃ y, p y = 1 ∧ y ^ n = x) ∧
      (Finite {b : Over.mk r ⟶ D.toPre.P.A // b ^ n = 1} → Finite {x : Over.mk r ⟶ G // x ^ n = 1}) ∧
      ∀ x, ∃ y : Sp K ⟶ (thickObj V (maximalIdeal V) 0 G).left,
        y ≫ fGl (maximalIdeal V) G 0 = x.left ∧ y ≫ pGl U 0 = (p x).left := by
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Sp K ⟶ Sp (V ⧸ maximalIdeal V ^ (0 + 1)), r₀ ≫ thick V (maximalIdeal V) 0 = r := by
    obtain ⟨φ, rfl⟩ := Spec.map_surjective r
    have h₁ : PrimeSpectrum.comap φ.hom ⟨⊥, Ideal.isPrime_bot⟩ = closedPoint V :=
      hr.le ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K), rfl⟩
    have h₂ : ∀ a ∈ maximalIdeal V ^ (0 + 1), φ.hom a = 0 := fun a ha => by
      rw [zero_add, pow_one] at ha
      have : a ∈ (PrimeSpectrum.comap φ.hom ⟨⊥, Ideal.isPrime_bot⟩).asIdeal := by rw [h₁]; exact ha
      exact this
    refine ⟨Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift _ φ.hom h₂)), ?_⟩
    rw [← Spec.map_comp]
    rfl
  let c := U.gt 0
  have := c.q_hom
  have := c.i_hom
  have := c.q_surj
  have := U.smooth
  have hk := c.isKernel
  let T : Over (Sp (V ⧸ maximalIdeal V ^ (0 + 1))) := Over.mk r₀
  let eG := TorsionLift.ptsEquiv (thick V (maximalIdeal V) 0) G T r hr₀
  let eB := TorsionLift.ptsEquiv (thick V (maximalIdeal V) 0) D.toPre.P.A T r hr₀
  let q := IsMonHom.monoidHom c.q T
  let i := IsMonHom.monoidHom c.i T
  let e := splitTorusPointsEquiv _ D.toPre.X T
  have hi : Function.Injective i := fun a b h => hk.hom_ext h (toUnit_unique _ _)
  have hqi : ∀ t, q (i t) = 1 := fun t => by
    change (t ≫ c.i) ≫ c.q = 1
    rw [Category.assoc, hk.w, ← Category.assoc, comp_toUnit]
    rfl
  have hker : ∀ x, q x = 1 → ∃ t, i t = x := fun x hx =>
    ⟨hk.lift x (toUnit _) (by rw [show x ≫ c.q = 1 from hx, Hom.one_def]), hk.lift_fst _ _ _⟩
  have hq : Function.Surjective q := fun b => by
    have : LocallyOfFiniteType (c.q.left ≫ (thickObj V (maximalIdeal V) 0 D.toPre.P.A).hom) := by
      rw [Over.w c.q]
      exact inferInstanceAs (LocallyOfFiniteType (pullback.snd G.hom (thick V (maximalIdeal V) 0)))
    have : LocallyOfFiniteType c.q.left :=
      locallyOfFiniteType_of_comp _ (thickObj V (maximalIdeal V) 0 D.toPre.P.A).hom
    obtain ⟨x, hx⟩ := GeomSurj.exists_lift_of_surjective c.q.left b.left
    exact ⟨Over.homMk x (by rw [← Over.w c.q, ← Category.assoc, ← hx]; exact Over.w b),
      Over.OverMorphism.ext hx.symm⟩
  have : IsDomain Γ(T.left, ⊤) := inferInstanceAs (IsDomain Γ(Sp K, ⊤))
  obtain ⟨p, h₁, h₂, h₃, h₄⟩ := exists_hom_of_extension i q eG eB n hi hqi hker hq (fun t => by
    obtain ⟨g, hg⟩ := TorsLift.exists_pow_eq_hom (M := Γ(T.left, ⊤)ˣ) n (TorsLift.exists_pow_eq_unit K n hn) (e t)
    exact ⟨e.symm g, by rw [← map_pow, hg, e.symm_apply_apply]⟩)
    (finite_torsion_of_mulEquiv e.symm n (SemiAbTorsion.finite_chars_pow_eq_one D.toPre.X Γ(T.left, ⊤) hn))
  refine ⟨p, h₁, h₂, h₃, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := eG.surjective x
  refine ⟨x.left, (TorsionLift.ptsEquiv_left _ _ _ _ _ x).symm, ?_⟩
  rw [h₄]
  exact (Category.assoc _ _ _).symm.trans (TorsionLift.ptsEquiv_left _ _ _ _ _ (q x)).symm
end GlobalTheory.FewZeros
