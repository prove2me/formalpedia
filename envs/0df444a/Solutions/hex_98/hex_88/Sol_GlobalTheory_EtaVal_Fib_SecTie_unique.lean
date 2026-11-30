-- Prove2me | solution 1 for GlobalTheory.EtaVal.Fib.SecTie.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T09:24:59.915174+00:00
-- url     : https://prove2.me/submissions/690c992f-fb5e-4e3a-81f7-03f2bd858813

import Mathlib
import Definitions.hex_62.hex_29.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_IsNullVal
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_e7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicValuesInvariantUniversalEndomorphism
import Definitions.hex_ef.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolAVPullbackOfIsLocalRing
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_ExistsSecTie
import Theorems.hex_d1.hex_e3.Thm_P2M_GlobalTheory_DegPull_exists_good__8835be56d0ec
import Theorems.hex_b6.hex_98.Thm_P2M_GlobalTheory_FieldBaseChange_sec_ext__7d36e2669680
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
namespace Fib.SecTie
theorem _root_.solution {Φ : Fib Xo x A} {xF : Sp F ⟶ Xo.X} {s s' : LB.Sec (PPx xF)}
    {th : GlobalTheory.UT.SecA A F 1} (h : Φ.SecTie xF s th) (h' : Φ.SecTie xF s' th) (i) : s.f i = s'.f i := by
  obtain ⟨hx, h2⟩ := h
  obtain ⟨-, h2'⟩ := h'
  subst hx

  let a := Φ.cart.1.lift (pullback.snd (jFK (R := R) F ≫ x) Xo.univ.t.G.hom)
    (pullback.fst (jFK (R := R) F ≫ x) Xo.univ.t.G.hom ≫ jFK (R := R) F)
    (by rw [← pullback.condition, Category.assoc])
  let r : (Over.mk (jFK (R := R) F ≫ x) ⊗ Xo.univ.t.G).left ⟶ (TFK (R := R) F ⊗ A.A).left :=
    pullback.lift (pullback.fst (jFK (R := R) F ≫ x) Xo.univ.t.G.hom) a (Φ.cart.1.lift_snd _ _ _).symm
  have e1 : 𝟙 _ ≫ (snd (Over.mk (jFK (R := R) F ≫ x)) Xo.univ.t.G).left =
      r ≫ (snd (TFK (R := R) F) A.A).left ≫ Φ.φ := by
    change 𝟙 _ ≫ pullback.snd _ _ = r ≫ pullback.snd _ _ ≫ Φ.φ
    rw [Category.id_comp, ← Category.assoc, pullback.lift_snd, IsPullback.lift_fst]
    rfl
  have e2 : 𝟙 _ ≫ (fst (Over.mk (jFK (R := R) F ≫ x)) Xo.univ.t.G).left = r ≫ (fst (TFK (R := R) F) A.A).left := by
    change 𝟙 _ ≫ pullback.fst _ _ = r ≫ pullback.fst _ _
    rw [Category.id_comp, pullback.lift_fst]
    rfl
  have hss : s = s' := by
    refine GlobalTheory.FieldBaseChange.sec_ext' Xo.univ.t.PP.isLB fun y J hJ => ?_
    obtain ⟨JA, hJA⟩ := GlobalTheory.ConstFam.exists_good' A.isLB y
    rw [h2 _ r (𝟙 _) e1 e2 y JA J hJA hJ, h2' _ r (𝟙 _) e1 e2 y JA J hJA hJ]
  rw [hss]
end Fib.SecTie
end GlobalTheory.EtaVal
