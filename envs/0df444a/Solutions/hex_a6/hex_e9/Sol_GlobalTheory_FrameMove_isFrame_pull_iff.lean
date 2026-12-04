-- Prove2me | solution 1 for GlobalTheory.FrameMove.isFrame_pull_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:23:21.27061+00:00
-- url     : https://prove2.me/submissions/d1b00906-bd07-487a-8a84-f68c309d02ee

import Mathlib
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_04.hex_74.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartPrimTrPfA
import Definitions.hex_16.hex_06.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartPf
import Definitions.hex_90.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExistsTruncatedIntegralChart
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_15.hex_99.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantCoeffEv
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_af.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IntegralFramedPointDiagonalBiextensionIsoCompatiStatement
import Definitions.hex_bc.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_AdjointSeriesFramesPullbackStatement
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameAdjointnessSeriesOfPullbackStatement
import Definitions.hex_31.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsFrameGCoefficientRingBaseChangeStatement
import Definitions.hex_91.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFramesCoefficientRingBaseChangeStatement
import Definitions.hex_f8.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetPointsUnitLawActionBaseChangeStatement
import Definitions.hex_1c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RigidificationAtOriginBaseChangeStatement
import Definitions.hex_60.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CubeFramesMoveToPullbackTripleStatement
import Definitions.hex_bc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsCubeFramesFromPullbackTripleStatement
import Definitions.hex_3b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsAbelianSchemePullbackUniversalTripleStatement
import Definitions.hex_2a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetPointsUnitLawActionIffPullbackStatement
import Definitions.hex_df.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameFirstPartialLawIffPullbackStatement
import Definitions.hex_c7.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameSecondPartialLawIffPullbackStatement
import Definitions.hex_35.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RigidificationAtOriginIffPullbackStatement
import Definitions.hex_ec.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RigidifiedIsoMapsCubicalGeneratorStatement
import Definitions.hex_75.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameSymmetryIffPullbackStatement
import Definitions.hex_33.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IntegralFramesTransportToFramedPoint
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_eb.hex_2f.Thm_GlobalTheory_T_adjointSeries_frames_pullback
import Theorems.hex_75.hex_2c.Thm_GlobalTheory_T_frame_adjointness_series_of_pullback
import Theorems.hex_ac.hex_c4.Thm_GlobalTheory_T_frame_firstPartialLaw_iff_pullback
import Theorems.hex_7c.hex_fc.Thm_GlobalTheory_T_frame_second_partial_law_iff_pullback_alt
import Theorems.hex_3c.hex_83.Thm_GlobalTheory_T_frame_symmetry_iff_pullback
import Theorems.hex_29.hex_df.Thm_GlobalTheory_T_rigidifiedIso_maps_cubical_generator
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw)
open MvPolynomial (X)
open GlobalTheory GlobalTheory.FrameMove
namespace GlobalTheory.FrameMove
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}}
    (t : SAB H X0) {S : Type} [CommRing S] (x0 : Sp S ⟶ X0) (t' : SAB H (Sp S)) (mp : SABMap t' t x0)
    (w : LB.Iso t'.PP.L (t.PP.L.pull mp.φ)) (hw : RigIso mp w) (hab : IsAbelianScheme t'.G) (d : ℕ)
    (x : ∀ m, jOG x0 d m 1 ⟶ t.G) (x' : ∀ m, jOG (𝟙 (Sp S)) d m 1 ⟶ t'.G)
    (hx : ∀ m, (x' m).left ≫ mp.φ = (x m).left)
    (e : ∀ m, FrTyG t x0 d x m) (e' : ∀ m, FrTyG t' (𝟙 (Sp S)) d x' m) (he : ∀ m, (e m).IsGen)
    (he' : ∀ m, (e' m).IsGen)
    (tie : ∀ m, ∃ c₁ : LB.Gen (LB.LinComb t.PP.L (fun J => cφG t' ![jptG t' (𝟙 (Sp S)) d x' m (0 : Fin 2),
        jptG t' (𝟙 (Sp S)) d x' m (1 : Fin 2)] J ≫ mp.φ) (cε 2)),
      LB.Gen.Corr t.PP.L _ _ _ _ c₁ (e m) ∧
      LB.Gen.Maps (LB.linCombIso w (cφG t' ![jptG t' (𝟙 (Sp S)) d x' m (0 : Fin 2),
        jptG t' (𝟙 (Sp S)) d x' m (1 : Fin 2)]) (cε 2)) (e' m) (flatGen t.PP.L mp.φ _ _ c₁))
    (F : Fin d → PS S 2 d) (act : 𝓞 E → Fin d → PS S 1 d) (ph1 ph2 : PS S 3 d) (sy : PS S 2 d)
    (ad : 𝓞 E → PS S 2 d) (hF : ∀ j, MvPowerSeries.constantCoeff (F j) = 0)
    (hact : ∀ b j, MvPowerSeries.constantCoeff (act b j) = 0) (had : ∀ a, MvPowerSeries.constantCoeff (ad a) = 1)
    (h0 : homAt (𝟙 (Sp S)) (jetAug : Jet S (Fin 1 × Fin d) 0 →ₐ[S] S) ≫ x' 0 = 1)
    (hl : ∀ m, homAt (𝟙 (Sp S)) (jetSubstP m fun p : Fin 1 × Fin d => psTrunc m (F p.2)) ≫ x' m =
      jptG t' (𝟙 (Sp S)) d x' m (0 : Fin 2) * jptG t' (𝟙 (Sp S)) d x' m (1 : Fin 2))
    (ha : ∀ m (b : 𝓞 E), x' m ≫ t'.act.act b =
      homAt (𝟙 (Sp S)) (jetSubstP m fun p : Fin 1 × Fin d => psTrunc m (act b p.2)) ≫ x' m) :
    IsFrameG t x0 d x F act ph1 ph2 sy ad e ↔ IsFrameG t' (𝟙 (Sp S)) d x' F act ph1 ph2 sy ad e' := by
  have laws : Laws := GlobalTheory.firstFiveLaws.1
  have cub := GlobalTheory.T.rigidifiedIso_maps_cubical_generator laws.globalFns E H X0 (Sp S) t t' x0 mp w hw hab
  have p1 := GlobalTheory.T.frame_firstPartialLaw_iff_pullback E H X0 t S x0 t' mp w hw d x x' hx cub e e' he he' tie F ph1
  have p2 := GlobalTheory.T.frame_second_partial_law_iff_pullback_alt E H X0 t S x0 t' mp w hw d x x' hx cub e e' he he' tie F ph2
  have p3 := GlobalTheory.T.frame_symmetry_iff_pullback E H X0 t S x0 t' mp w hw d x x' hx e e' he he' tie sy
  constructor
  · intro h
    refine ⟨he', ?_, ?_, p3.1 h.sy, fun a =>
      GlobalTheory.T.adjointSeries_frames_pullback E H X0 t S x0 t' mp w hw d x x' hx e e' he he' tie act ad a hact ha (h.ad a)⟩
    · first | exact (p1 hF hl).1 h.ph1 | exact p1.1 fun _ _ => h.ph1
    · first | exact (p2 hF hl).1 h.ph2 | exact p2.1 fun _ _ => h.ph2
  · intro h
    refine ⟨he, ?_, ?_, p3.2 h.sy, fun a =>
      GlobalTheory.T.frame_adjointness_series_of_pullback laws E H X0 t S x0 t' mp w hw d x x' hx hab h0 e e' he he' tie act ad a ha hact (had a) (h.ad a)⟩
    · first | exact (p1 hF hl).2 h.ph1 | exact p1.2 h.ph1 hF hl
    · first | exact (p2 hF hl).2 h.ph2 | exact p2.2 h.ph2 hF hl
end GlobalTheory.FrameMove
