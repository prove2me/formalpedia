-- Prove2me | solution 1 for GlobalTheory.ThetaShiftProofs.be_self_eq_of_witData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:11:16.868771+00:00
-- url     : https://prove2.me/submissions/03548bae-02bb-4b9a-b29c-0d65f2577e44

import Mathlib
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_eb.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_BeTransSymmOfWitData
import Theorems.hex_20.hex_cb.Thm_GlobalTheory_ThetaShiftProofs_psi_value_of_witData
import Theorems.hex_74.hex_14.Thm_GlobalTheory_ThetaShiftProofs_be_self_nonneg
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaShiftProofs
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {c : Coeff l}
  {O : Type} [CommRing O] {β : O →+* c.F} {k : Type} [Field k] {b : O →+* k}
namespace GlobalTheory.ThetaShiftProofs
theorem _root_.solution (a : ArcIn D l β k b)
    (P : Out.DegData (PowerSeries k) (Ideal.span {PowerSeries.X})) [Module (𝓞 E) P.toPre.X]
    (oP : letI := H.starRing; P.toPre.OAct (𝓞 E)) (φ₁ φ₂ : P.toPre.P.A.left ⟶ a.D₀.P.A.left)
    (he₁ : eSec P.toPre.P.A ≫ φ₁ = spMap (PowerSeries.C (R := k)) ≫ eSec a.D₀.P.A)
    (he₂ : eSec P.toPre.P.A ≫ φ₂ = spMap (PowerSeries.C (R := k)) ≫ eSec a.D₀.P.A)
    (w₁ : LB.Iso P.toPre.P.L (a.D₀.P.L.pull φ₁)) (w₂ : LB.Iso P.toPre.P.L (a.D₀.P.L.pull φ₂))
    (e₁ e₂ : a.D₀.X ≃ₗ[𝓞 E] P.toPre.X)
    (h₁ : WitData a P oP φ₁ he₁ w₁ e₁) (h₂ : WitData a P oP φ₂ he₂ w₂ e₂) (y y' : a.D₀.X) (hy : e₁ y = e₂ y') :
    a.be y y = a.be y' y' := by
  let F := AlgebraicClosure (FractionRing (PowerSeries k))
  let f : PowerSeries k →+* F :=
    (algebraMap (FractionRing (PowerSeries k)) F).comp (algebraMap (PowerSeries k) _)
  have hf : Function.Injective f :=
    (algebraMap (FractionRing (PowerSeries k)) F).injective.comp (IsFractionRing.injective _ _)
  let g : k →+* F := f.comp (PowerSeries.C (R := k))
  let alg : Algebra (FractionRing k) F := (IsFractionRing.lift (K := FractionRing k) g.injective).toAlgebra
  have hF : ∀ x, @algebraMap (FractionRing k) F _ _ alg (algebraMap k _ x) =
      algebraMap (FractionRing (PowerSeries k)) F (algebraMap (PowerSeries k) _ (PowerSeries.C x)) := fun x =>
    IsFractionRing.lift_algebraMap g.injective x
  have z : Sp F := (default : PrimeSpectrum F)
  obtain ⟨j, hj⟩ := exists_chart P.toPre.P.isLB ((P.toPre.c (e₁ y)).left (cpt (PowerSeries k)))
  obtain ⟨u, hu⟩ := @psi_value_of_witData E _ _ _ H D l c O _ β k _ b a P _ oP φ₁ he₁ w₁ e₁ h₁ F _ _ _ alg hF z y _ rfl j hj
  obtain ⟨u', hu'⟩ := @psi_value_of_witData E _ _ _ H D l c O _ β k _ b a P _ oP φ₂ he₂ w₂ e₂ h₂ F _ _ _ alg hF z y' _
    hy.symm j hj
  have e := (toStk z).injective (hu.symm.trans hu')
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.ediv_nonneg (be_self_nonneg a y) (by norm_num : (0 : ℤ) ≤ 2))
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.ediv_nonneg (be_self_nonneg a y') (by norm_num : (0 : ℤ) ≤ 2))
  rw [hm, hn, zpow_natCast, zpow_natCast] at e
  have e' : u.val * PowerSeries.X ^ m = u'.val * PowerSeries.X ^ n := by
    apply hf
    rw [map_mul, map_mul, map_pow, map_pow, mul_comm, mul_comm (f u')]
    exact e
  have hmn : m = n := IsDiscreteValuationRing.unit_mul_pow_congr_pow PowerSeries.X_irreducible PowerSeries.X_irreducible
    u u' m n e'
  have d : (2 : ℤ) ∣ a.be y y := (Dvd.intro _ rfl).trans (a.be_dvd y y)
  have d' : (2 : ℤ) ∣ a.be y' y' := (Dvd.intro _ rfl).trans (a.be_dvd y' y')
  omega
end GlobalTheory.ThetaShiftProofs
