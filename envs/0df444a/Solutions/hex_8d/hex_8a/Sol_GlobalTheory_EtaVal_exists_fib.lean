-- Prove2me | solution 1 for GlobalTheory.EtaVal.exists_fib
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:03:12.033682+00:00
-- url     : https://prove2.me/submissions/99339763-7d9d-40c0-bc40-05f222e8db1a

import Mathlib
import Definitions.hex_62.hex_29.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_IsNullVal
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_e7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicValuesInvariantUniversalEndomorphism
import Definitions.hex_ef.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolAVPullbackOfIsLocalRing
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_ExistsSecTie
import Theorems.hex_40.hex_8c.Thm_GlobalTheory_ConstFam_exists_gen_through
import Theorems.hex_03.hex_4b.Thm_GlobalTheory_exists_polAV_pullback_of_isLocalRing
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.EtaVal
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
private lemma eSec_comp_eq_comp_eSec_of_isGrpPullback {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [GrpObj G'] {f : S' ⟶ S}
    {φ : G'.left ⟶ G.left} (h : IsGrpPullback G' G f φ) : eSec G' ≫ φ = f ≫ eSec G := by
  unfold eSec

  let T : Over S' := 𝟙_ (Over S')
  let x : T ⟶ G' := 1
  have hx : x.left = Over.Hom.left (η : 𝟙_ (Over S') ⟶ G') := by
    change (1 : T ⟶ G').left = _
    rw [Hom.one_def, CartesianMonoidalCategory.toUnit_unique (toUnit T) (𝟙 T), Category.id_comp]
  let x₀ : Over.mk (T.hom ≫ f) ⟶ G := Over.homMk (x.left ≫ φ) (by
    change (x.left ≫ φ) ≫ G.hom = T.hom ≫ f
    rw [Category.assoc, h.1.w, ← Category.assoc, Over.w])

  have hsq : x₀ * x₀ = x₀ := by
    ext
    rw [h.2 T x x x₀ x₀ rfl rfl]
    change (x * x).left ≫ φ = x.left ≫ φ
    rw [show x * x = x from _root_.mul_one (1 : T ⟶ G')]
  have h1 : x₀ = 1 := mul_left_cancel (hsq.trans (_root_.mul_one x₀).symm)
  have h2 : x₀.left = f ≫ Over.Hom.left (η : 𝟙_ (Over S) ⟶ G) := by
    rw [h1, Hom.one_def, Over.comp_left]
    congr 1
  rw [← hx]
  exact h2
section
variable {Xo : Moduli Dw l} {R : Type} [CommRing R] [IsDomain R] {x : Sp (FractionRing R) ⟶ Xo.X}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {F : Type} [Field F] [Algebra (FractionRing R) F]
end
example {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
    {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
    (U : UnifPre I D A G) {F : Type} [Field F] [Algebra (FractionRing R) F] (w : GlobalTheory.UT.W0 U) (hw : w.IsGen) :
    IntTh U (F := F) w ⟨fun _ => 0, fun _ _ => by simp⟩ := by
  refine ⟨hw, ⟨fun _ => 0, fun _ _ => by simp⟩, fun Z r z JA JG hA hG => ?_⟩
  have g0 : ∀ {X Y : Scheme.{0}} (f : Y ⟶ X) (y : Y) (V : X.Opens), gs f y V 0 = 0 := fun f y V => by
    unfold gs
    split_ifs
    · rw [map_zero, map_zero]
    · rfl
  exact (g0 _ _ _).trans ((congrArg (_ * ·) (g0 _ _ _)).trans (mul_zero _)).symm
end GlobalTheory.EtaVal
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EtaVal
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
namespace GlobalTheory.EtaVal
theorem _root_.solution (Xo : Moduli Dw l) {K : Type} [Field K] (x : Sp K ⟶ Xo.X) :
    ∃ A : PolAV (Spec (CommRingCat.of K)), Nonempty (Fib Xo x A) := by
  obtain ⟨P, φ, act, hc, ⟨ω, hω⟩, -⟩ := GlobalTheory.exists_polAV_pullback_of_isLocalRing E H Xo.X Xo.univ.t Xo.univ.proper
    Xo.univ.ample Xo.univ.ktriv K x

  have he : eSec P.A ≫ φ = x ≫ eSec Xo.univ.t.G := eSec_comp_eq_comp_eSec_of_isGrpPullback hc

  obtain ⟨ρ, hρ, hv⟩ := GlobalTheory.ConstFam.exists_gen_through (φ' := fun _ : PUnit => eSec P.A)
    (φ := fun _ : PUnit => eSec Xo.univ.t.G) (ε := fun _ => 1) (h := x) hω Xo.univ.t.PP.isLB P.isLB (fun _ => he)
    Xo.univ.t.PP.rig Xo.univ.t.PP.rigGen
  refine ⟨P, ⟨⟨φ, hc, ω, hω, ρ, hρ, ?_⟩⟩⟩
  intro z JA J hJA hJ
  have key := hv _ (𝟙 _) z J JA hJ hJA
  rw [Category.id_comp] at key
  rw [key]
  simp only [GlobalTheory.ConstFam.wVal, Fintype.prod_unique, zpow_one, Category.id_comp, he]
end GlobalTheory.EtaVal
