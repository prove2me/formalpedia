-- Prove2me | solution 1 for GlobalTheory.AlphaPair.ndg_at_chart
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:30:34.96029+00:00
-- url     : https://prove2.me/submissions/48719b77-c0c7-4fad-814a-1a8fe237b447

import Mathlib
import Definitions.hex_ca.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubWeilOfInjective
import Definitions.hex_7d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushHomBijective
import Definitions.hex_72.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformisationTriplesCompleteDVRTorsion
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_88.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniqueFrameSer
import Definitions.hex_63.hex_46.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StarRingExtOfStar
import Definitions.hex_eb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalStatement
import Definitions.hex_b1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartFormalBiext
import Definitions.hex_f9.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AlphaPMultiplicativeCharacterEqOneStatement
import Definitions.hex_aa.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EqOneOfTangentVectorEqOneStatement
import Definitions.hex_11.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPthRootTorusPointNilpotentAugmentedExtStatement
import Definitions.hex_6e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AlphaPHomomorphismCubicalWeilTrivialRationalTorsStatement
import Definitions.hex_77.hex_38.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubicalWeilTrivialOfLocalArtinianPointsStatement
import Definitions.hex_58.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsIsTorusExtensionOnPointsModIdealStatement
import Definitions.hex_c6.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AbelianPartProjectionRespectsOrthogonalityStatement
import Definitions.hex_4c.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsFiniteExtensionSplitSpecialFibrePointStatement
import Definitions.hex_ab.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsTorusExtensionPointsPullbackFieldPointStatement
import Definitions.hex_75.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntegralFramedPointModelPolarisedGenericFibreStatement
import Definitions.hex_4e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsFormalChartPointNilpotentCoordinatesStatement
import Definitions.hex_8a.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_UniversalChartPointsOverFieldPointStatement
import Definitions.hex_2a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FramePartialLawsNilpotentCoordinatesStatement
import Definitions.hex_11.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_NotNondegenerateOfDegenerateSeriesDirectionStatement
import Definitions.hex_8a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsAlgClosedResidueFieldValuedFieldStatement
import Definitions.hex_3c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsRingHomValuationRingOfEmbOKStatement
import Definitions.hex_26.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_DegenerateDirectionOfNotNondegenerateStatement
import Definitions.hex_f8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BiextensionNondegenerateModMaximalIdealIntegralC
import Theorems.hex_2b.hex_03.Thm_GlobalTheory_AlphaPair_ev_map_eq_one
import Theorems.hex_a9.hex_0f.Thm_GlobalTheory_AlphaPair_nonDeg_of_polAt
import Theorems.hex_53.hex_ff.Thm_GlobalTheory_PowGerm_starSt
import Theorems.hex_07.hex_37.Thm_GlobalTheory_PowGerm_univSt_holds
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_T_degenerate_direction_of_not_nondegenerate
import Theorems.hex_df.hex_d1.Thm_GlobalTheory_T_exists_algClosed_residueField_valuedField
import Theorems.hex_8f.hex_a7.Thm_GlobalTheory_T_exists_formalChart_point_nilpotent_coordinates
import Theorems.hex_a8.hex_1a.Thm_GlobalTheory_T_exists_ringHom_valuationRing_of_embOK
import Theorems.hex_13.hex_49.Thm_GlobalTheory_T_frame_partial_laws_nilpotent_coordinates
import Theorems.hex_a4.hex_57.Thm_GlobalTheory_T_integralFramedPoint_model_polarised_generic_fibre
import Theorems.hex_62.hex_bb.Thm_GlobalTheory_T_not_nondegenerate_of_degenerate_series_direction
import Theorems.hex_24.hex_75.Thm_GlobalTheory_T_universalChart_points_over_field_point
import Theorems.hex_d9.hex_9d.Thm_GlobalTheory_integralChart_formalBiext
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.AlphaPair
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H) (l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) (Xo : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Moduli Dw l) (c : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff l) [StarRing (NumberField.RingOfIntegers E)], NondegenerateCharts Xo c := by
  intro E _ _ _ H Dw l Xo c inst hstar T io y C3 C _ _ V ι' hι k Y hY
  obtain rfl := PowGerm.starSt E H inst hstar
  letI := H.starRing
  letI := io.toAlgebra
  by_contra hN
  obtain ⟨Ω, _, _, _, ρ, hρ⟩ := GlobalTheory.T.exists_algClosed_residueField_valuedField C V Y.algClosed
  obtain ⟨j, hj, hjm⟩ := GlobalTheory.T.exists_ringHom_valuationRing_of_embOK T C V ι' hι
  have : Fact V.l.Prime := ⟨V.l_prime⟩
  obtain ⟨BT, hF, -, h1, h2, -⟩ := integralChart_formalBiext E H Dw l Xo c T io y C3
  have hF0 : ∀ i, MvPowerSeries.constantCoeff (C3.FT i) = 0 := fun i => hF ▸ BT.G.const i
  have e : V.RR.subtype.comp j = ι'.comp (algebraMap T.V T.Fr) := RingHom.ext hj
  have hD := GlobalTheory.T.degenerate_direction_of_not_nondegenerate C V _ _ Y T.V j C3.FT C3.ph2T hF0
    (fun i => by rw [hY.F, e, MvPowerSeries.map_comp]; exact congrArg _ (C3.gen.1.1 i))
    (by rw [hY.ph2, e, MvPowerSeries.map_comp]; exact congrArg _ C3.gen.1.2.2.2.1) Ω ρ hρ hN
  obtain ⟨P, hP, hL⟩ := GlobalTheory.T.exists_formalChart_point_nilpotent_coordinates E H T.V C3.I.G _ _ _ _ _ _ C3.chartT hF0 Ω (ρ.comp j)
  refine GlobalTheory.T.not_nondegenerate_of_degenerate_series_direction Ω V.l _ _ C3.I.G.G _ C3.I.G.cub _ _ (MvPowerSeries.map (ρ.comp j) C3.ph1T) _ P
    (fun i => by rw [MvPowerSeries.constantCoeff_map, hF0, map_zero]) ?_ ?_ ?_ hL
    (GlobalTheory.T.universalChart_points_over_field_point E H T.V C3.I.G _ _ (PowGerm.univSt_holds E H Dw l Xo c T io y C3) Ω _ P hP)
    (GlobalTheory.T.frame_partial_laws_nilpotent_coordinates E H T.V C3.I.G _ _ _ _ _ _ _ _ _ C3.frameT hF0 Ω _ P hP) hD
    (nonDeg_of_polAt ⟨T.dvr, T.cpl, T.ch0⟩ C3.I.G (GlobalTheory.T.integralFramedPoint_model_polarised_generic_fibre E H Dw l Xo c T io y.1 C3.I) V.l _
      fun a ha => (hρ _).2 (hjm a ha))
  · refine ev_map_eq_one _ _ _ _ ?_ ?_ (h1 ▸ BT.cocycleLeft_zero_fst) <;> intro a b <;> fin_cases a <;> simp [pt]
  · refine ev_map_eq_one _ _ _ _ ?_ ?_ (h1 ▸ BT.cocycleLeft_zero_snd) <;> intro a b <;> fin_cases a <;> simp [pt]
  · refine ev_map_eq_one _ _ _ _ ?_ ?_ (h2 ▸ BT.cocycleRight_zero_fst) <;> intro a b <;> fin_cases a <;> simp [pt]
