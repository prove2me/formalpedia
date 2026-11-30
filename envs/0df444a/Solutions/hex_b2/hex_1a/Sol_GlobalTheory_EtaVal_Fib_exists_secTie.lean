-- Prove2me | solution 1 for GlobalTheory.EtaVal.Fib.exists_secTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:45:21.62043+00:00
-- url     : https://prove2.me/submissions/d807d14b-b1a4-4223-8426-efd3599429c2

import Mathlib
import Definitions.hex_62.hex_29.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_IsNullVal
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_e7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicValuesInvariantUniversalEndomorphism
import Definitions.hex_ef.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolAVPullbackOfIsLocalRing
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_ExistsSecTie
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
open GlobalTheory GlobalTheory.EtaVal
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {R : Type} [CommRing R] [IsDomain R] {x : Sp (FractionRing R) ⟶ Xo.X}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {F : Type} [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.EtaVal
namespace Fib
theorem _root_.solution (Φ : Fib Xo x A) {xF : Sp F ⟶ Xo.X} (hx : xF = jFK (R := R) F ≫ x) (s : LB.Sec (PPx xF)) :
    ∃ th : GlobalTheory.UT.SecA A F 1, Φ.SecTie xF s th := by
  subst hx

  let hm : (TFK (R := R) F ⊗ A.A).left ⟶ (Over.mk (jFK (R := R) F ≫ x) ⊗ Xo.univ.t.G).left :=
    pullback.lift (pullback.fst (TFK (R := R) F).hom A.A.hom) (pullback.snd (TFK (R := R) F).hom A.A.hom ≫ Φ.φ)
      (by simp only [Category.assoc, Φ.cart.1.w]; exact pullback.condition_assoc x)
  have hψ : ∀ _k : Fin 1, (snd (TFK (R := R) F) A.A).left ≫ Φ.φ =
      hm ≫ (snd (Over.mk (jFK (R := R) F ≫ x)) Xo.univ.t.G).left := fun _ => (pullback.lift_snd _ _ _).symm
  obtain ⟨th, hth⟩ := GlobalTheory.ConstFam.exists_secThrough (w := Φ.ω) (ε := fun _ => 1) Φ.ωgen Xo.univ.t.PP.isLB A.isLB hψ s
  refine ⟨th, rfl, ?_⟩
  intro Z r r' h1 h2 z JA J hJA hJ
  have hr : r' = r ≫ hm := by
    refine pullback.hom_ext ?_ ?_
    · change r' ≫ (fst (Over.mk (jFK (R := R) F ≫ x)) Xo.univ.t.G).left = _
      rw [h2, Category.assoc]
      exact (congrArg (r ≫ ·) (pullback.lift_fst _ _ _)).symm
    · change r' ≫ (snd (Over.mk (jFK (R := R) F ≫ x)) Xo.univ.t.G).left = _
      rw [h1, Category.assoc]
      exact (congrArg (r ≫ ·) (pullback.lift_snd _ _ _)).symm
  subst hr
  refine (GlobalTheory.ConstFam.SecThrough.sval hψ hth r hJ hJA).trans ?_
  rw [Fin.prod_univ_one, zpow_one, h1]
  simp only [GlobalTheory.ConstFam.wVal, Category.assoc]
  rfl
end Fib
end GlobalTheory.EtaVal
