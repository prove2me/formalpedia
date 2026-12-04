-- Prove2me | solution 1 for GlobalTheory.PDivGroup.TorsionTower.tanDer_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:07:18.565557+00:00
-- url     : https://prove2.me/submissions/b74dc28d-ddfa-4c22-afb9-bf853a587560

import Mathlib
import Definitions.hex_fa.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBaseChangePtsBijective
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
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
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct Coalgebra Bialgebra WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent OAct IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
open ReciprocityTheory.ChartRestriction.G.Semi (Gm)
open GlobalTheory.DeRham (spOver spOver_comp GrpMor)
open GlobalTheory.Cris (dp0)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} {O O' O'' : Type} [CommRing O] [CommRing O'] [CommRing O'']
open GlobalTheory.PDivGroup.TorsionTower
variable {G H K : PDivGroup p O} {A A₁ A₂ : Over (Sp O)} [GrpObj A] [GrpObj A₁] [GrpObj A₂]
variable (t : G.TorsionTower A) (t₁ : H.TorsionTower A₁)
variable {v v' : epsR O ⟶ A}
variable {t} {x x' : G.Lie}
variable (t)
namespace GlobalTheory.PDivGroup.TorsionTower
theorem _root_.solution (hv : IsTangent v) (n : ℕ) (w : Cot O (G.A (n + 1))) (c : O)
    (hc : Ideal.Quotient.mk _ c = t.tanDer hv (n + 1) w) :
    Ideal.Quotient.mk _ c = t.tanDer hv n (cotMap (G.res n) w) := by
  obtain ⟨a, rfl⟩ := AugCot.d_surjective _ w
  let π : ModPow p O (n + 1) →ₐ[O] ModPow p O n := Ideal.Quotient.factorₐ O
    (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ n.le_succ))
  let _ : Algebra (ModPow p O (n + 1)) (ModPow p O n) := π.toRingHom.toAlgebra
  let π' : DualNumber (ModPow p O (n + 1)) →ₐ[O] DualNumber (ModPow p O n) :=
    { (epsTo (ModPow p O (n + 1)) (ModPow p O n)).toRingHom with
      commutes' := fun r => (epsTo (ModPow p O (n + 1)) (ModPow p O n)).commutes _ }
  have e : (t.tanPt hv n).comp (G.res n : G.A (n + 1) →ₐ[O] G.A n) =
      π'.comp (t.tanPt hv (n + 1)) := t.inj _ _ _ _ (by
    rw [← spOver_comp, ← spOver_comp, Category.assoc, Category.assoc, t.res, tanPt_y, tanPt_y,
      ← Category.assoc, spOver_comp]
    refine congrArg (spOver · ≫ v) (AlgHom.ext fun z => ?_)
    refine TrivSqZeroExt.ext ?_ ?_
    · exact (fst_epsTo ..).trans ((fst_epsTo ..).trans (congrArg π (fst_epsTo _ z))).symm
    · exact (snd_epsTo ..).trans ((snd_epsTo ..).trans (congrArg π (snd_epsTo _ z))).symm)
  rw [tanDer_d] at hc
  rw [cotMap_d, tanDer_d]
  exact ((congrArg TrivSqZeroExt.snd (DFunLike.congr_fun e a)).trans
    ((snd_epsTo ..).trans (congrArg π hc.symm))).symm
end GlobalTheory.PDivGroup.TorsionTower
