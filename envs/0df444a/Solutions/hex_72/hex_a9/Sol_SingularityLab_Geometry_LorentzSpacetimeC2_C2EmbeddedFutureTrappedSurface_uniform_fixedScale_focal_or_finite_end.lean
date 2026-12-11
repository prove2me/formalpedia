-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedFutureTrappedSurface.uniform_fixedScale_focal_or_finite_end
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:49:03.399218+00:00
-- url     : https://prove2.me/submissions/7de03fea-5a4f-4d6b-bc9b-0e4a1d5cc103

import Mathlib
import Definitions.hex_c2.hex_04.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.hex_a3.hex_2d.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.hex_c7.hex_88.Def_SingularityLab_C2Context_Geometry_C2AlongDefs
import Definitions.hex_83.hex_86.Def_SingularityLab_C2Context_Geometry_C2CausalDefs
import Definitions.hex_6f.hex_ff.Def_SingularityLab_C2Context_Geometry_C2Chart
import Definitions.hex_40.hex_ca.Def_SingularityLab_C2Context_Geometry_C2ChartDefs
import Definitions.hex_5f.hex_b8.Def_SingularityLab_C2Context_Geometry_C2CompactBase
import Definitions.hex_22.hex_da.Def_SingularityLab_C2Context_Geometry_C2CompactProp
import Definitions.hex_8f.hex_49.Def_SingularityLab_C2Context_Geometry_C2ConjDefs
import Definitions.hex_4c.hex_96.Def_SingularityLab_C2Context_Geometry_C2Defs
import Definitions.hex_c8.hex_72.Def_SingularityLab_C2Context_Geometry_C2DirectionSphereBundle
import Definitions.hex_97.hex_fb.Def_SingularityLab_C2Context_Geometry_C2ExampleDefs
import Definitions.hex_45.hex_df.Def_SingularityLab_C2Context_Geometry_C2FlowDefs
import Definitions.hex_27.hex_2c.Def_SingularityLab_C2Context_Geometry_C2Geodesic
import Definitions.hex_7c.hex_3c.Def_SingularityLab_C2Context_Geometry_C2HP1970Statement
import Definitions.hex_d0.hex_21.Def_SingularityLab_C2Context_Geometry_C2HPComplete
import Definitions.hex_00.hex_f2.Def_SingularityLab_C2Context_Geometry_C2HPDefs
import Definitions.hex_b3.hex_bd.Def_SingularityLab_C2Context_Geometry_C2HalfDefs
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.hex_c5.hex_1e.Def_SingularityLab_C2Context_Geometry_C2NormalDirectionCompactCover
import Definitions.hex_c5.hex_31.Def_SingularityLab_C2Context_Geometry_C2NullDirectionTransition
import Definitions.hex_55.hex_8f.Def_SingularityLab_C2Context_Geometry_C2OrientedTrappedFocal
import Definitions.hex_0d.hex_18.Def_SingularityLab_C2Context_Geometry_C2Q3Spec
import Definitions.hex_12.hex_fe.Def_SingularityLab_C2Context_Geometry_C2RadialDefs
import Definitions.hex_f1.hex_67.Def_SingularityLab_C2Context_Geometry_C2Spacetime
import Definitions.hex_45.hex_53.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs
import Definitions.hex_53.hex_2d.Def_SingularityLab_C2Context_Geometry_C2TwoChartDefs
import Definitions.hex_ce.hex_b4.Def_SingularityLab_C2Context_Geometry_LeviCivita
import Definitions.hex_36.hex_22.Def_SingularityLab_C2Context_Geometry_Lorentz
import Definitions.hex_f9.hex_9c.Def_SingularityLab_C2Context_Geometry_Minkowski
import Definitions.hex_fe.hex_ff.Def_SingularityLab_C2Context_Geometry_SG31Spec
import Definitions.hex_4a.hex_fa.Def_SingularityLab_C2Context_Geometry_SG32Spec
import Definitions.hex_14.hex_f8.Def_SingularityLab_C2Context_Geometry_Spacetime
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_f4.hex_21.Def_SingularityLab_C2ProofContext_Analysis_C1FlowVar
import Definitions.hex_30.hex_f5.Def_SingularityLab_C2ProofContext_Geometry_Along
import Definitions.hex_32.hex_68.Def_SingularityLab_C2ProofContext_Geometry_C2Along
import Definitions.hex_7d.hex_54.Def_SingularityLab_C2ProofContext_Geometry_C2AlongDefs
import Definitions.hex_68.hex_64.Def_SingularityLab_C2ProofContext_Geometry_C2AlongLocal
import Definitions.hex_6f.hex_83.Def_SingularityLab_C2ProofContext_Geometry_C2BoundaryLocalNull
import Definitions.hex_37.hex_fb.Def_SingularityLab_C2ProofContext_Geometry_C2CausalCone
import Definitions.hex_24.hex_62.Def_SingularityLab_C2ProofContext_Geometry_C2CausalDefs
import Definitions.hex_59.hex_97.Def_SingularityLab_C2ProofContext_Geometry_C2CausalMain
import Definitions.hex_61.hex_66.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPW
import Definitions.hex_04.hex_43.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPiece
import Definitions.hex_95.hex_ec.Def_SingularityLab_C2ProofContext_Geometry_C2CausalRadial
import Definitions.hex_7a.hex_9f.Def_SingularityLab_C2ProofContext_Geometry_C2CausalSets
import Definitions.hex_9a.hex_ef.Def_SingularityLab_C2ProofContext_Geometry_C2ChartNormalCompatibility
import Definitions.hex_ad.hex_0e.Def_SingularityLab_C2ProofContext_Geometry_C2ChartNullDirections
import Definitions.hex_d0.hex_b3.Def_SingularityLab_C2ProofContext_Geometry_C2CompactChartBall
import Definitions.hex_ef.hex_af.Def_SingularityLab_C2ProofContext_Geometry_C2CompactNormalDirections
import Definitions.hex_24.hex_d6.Def_SingularityLab_C2ProofContext_Geometry_C2CompactNullDevelopment
import Definitions.hex_68.hex_dd.Def_SingularityLab_C2ProofContext_Geometry_C2CompactProp
import Definitions.hex_cd.hex_67.Def_SingularityLab_C2ProofContext_Geometry_C2ConjDefs
import Definitions.hex_f9.hex_0f.Def_SingularityLab_C2ProofContext_Geometry_C2ConjIndex
import Definitions.hex_24.hex_0e.Def_SingularityLab_C2ProofContext_Geometry_C2DirectionSphereBundle
import Definitions.hex_03.hex_5d.Def_SingularityLab_C2ProofContext_Geometry_C2EmbeddedCarrierShrink
import Definitions.hex_d7.hex_f1.Def_SingularityLab_C2ProofContext_Geometry_C2EmbeddedChartRead
import Definitions.hex_93.hex_9e.Def_SingularityLab_C2ProofContext_Geometry_C2EmbeddedTangent
import Definitions.hex_9d.hex_23.Def_SingularityLab_C2ProofContext_Geometry_C2ExpDefs
import Definitions.hex_24.hex_b6.Def_SingularityLab_C2ProofContext_Geometry_C2ExpansionFrameInvariant
import Definitions.hex_8e.hex_2f.Def_SingularityLab_C2ProofContext_Geometry_C2FixedScaleFocalInput
import Definitions.hex_ea.hex_ef.Def_SingularityLab_C2ProofContext_Geometry_C2FixedScaleNormalData
import Definitions.hex_36.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
import Definitions.hex_5f.hex_72.Def_SingularityLab_C2ProofContext_Geometry_C2GlobalDirectionScale
import Definitions.hex_0f.hex_4a.Def_SingularityLab_C2ProofContext_Geometry_C2GlobalSurfaceExpansion
import Definitions.hex_7f.hex_e5.Def_SingularityLab_C2ProofContext_Geometry_C2HPDefs
import Definitions.hex_87.hex_e0.Def_SingularityLab_C2ProofContext_Geometry_C2LocalExpansionRead
import Definitions.hex_f4.hex_25.Def_SingularityLab_C2ProofContext_Geometry_C2NullDefs
import Definitions.hex_4c.hex_0c.Def_SingularityLab_C2ProofContext_Geometry_C2PastCausalRay
import Definitions.hex_37.hex_d5.Def_SingularityLab_C2ProofContext_Geometry_C2Q3Spec
import Definitions.hex_2c.hex_2c.Def_SingularityLab_C2ProofContext_Geometry_C2RadialDefs
import Definitions.hex_31.hex_eb.Def_SingularityLab_C2ProofContext_Geometry_C2RadialFamily
import Definitions.hex_78.hex_79.Def_SingularityLab_C2ProofContext_Geometry_C2RadialTime
import Definitions.hex_a7.hex_4f.Def_SingularityLab_C2ProofContext_Geometry_C2SelectedNullNormalization
import Definitions.hex_8a.hex_b3.Def_SingularityLab_C2ProofContext_Geometry_C2SelectedNullRayClassification
import Definitions.hex_55.hex_14.Def_SingularityLab_C2ProofContext_Geometry_C2Spacetime
import Definitions.hex_00.hex_65.Def_SingularityLab_C2ProofContext_Geometry_C2TrappedFocalEvent
import Definitions.hex_0e.hex_c0.Def_SingularityLab_C2ProofContext_Geometry_C2UniformChartBall
import Definitions.hex_91.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_ChartCausal
import Definitions.hex_e4.hex_04.Def_SingularityLab_C2ProofContext_Geometry_ChartChange
import Definitions.hex_54.hex_6b.Def_SingularityLab_C2ProofContext_Geometry_Curvature
import Definitions.hex_c9.hex_8a.Def_SingularityLab_C2ProofContext_Geometry_Curve
import Definitions.hex_d0.hex_da.Def_SingularityLab_C2ProofContext_Geometry_ExpMap
import Definitions.hex_99.hex_a3.Def_SingularityLab_C2ProofContext_Geometry_Frame
import Definitions.hex_da.hex_8a.Def_SingularityLab_C2ProofContext_Geometry_GeodesicFlow
import Definitions.hex_27.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita
import Definitions.hex_94.hex_ad.Def_SingularityLab_C2ProofContext_Geometry_LocalCausal
import Definitions.hex_0c.hex_df.Def_SingularityLab_C2ProofContext_Geometry_LocalCausalChart
import Definitions.hex_17.hex_40.Def_SingularityLab_C2ProofContext_Geometry_LocalNormal
import Definitions.hex_f7.hex_32.Def_SingularityLab_C2ProofContext_Geometry_Lorentz
import Definitions.hex_53.hex_c6.Def_SingularityLab_C2ProofContext_Geometry_NullNormalPair
import Definitions.hex_69.hex_1c.Def_SingularityLab_C2ProofContext_Geometry_NullSurface
import Definitions.hex_a7.hex_bd.Def_SingularityLab_C2ProofContext_Geometry_SG22Spec
import Definitions.hex_64.hex_6c.Def_SingularityLab_C2ProofContext_Geometry_SG23Spec
import Definitions.hex_f4.hex_c6.Def_SingularityLab_C2ProofContext_Geometry_SG24Spec
import Definitions.hex_f2.hex_f6.Def_SingularityLab_C2ProofContext_Geometry_SG25Spec
import Definitions.hex_9e.hex_a0.Def_SingularityLab_C2ProofContext_Geometry_SG26Spec
import Definitions.hex_92.hex_5b.Def_SingularityLab_C2ProofContext_Geometry_SG27Spec
import Definitions.hex_5e.hex_a0.Def_SingularityLab_C2ProofContext_Geometry_SG28Sat
import Definitions.hex_d7.hex_99.Def_SingularityLab_C2ProofContext_Geometry_SG28Spec
import Definitions.hex_1e.hex_47.Def_SingularityLab_C2ProofContext_Geometry_SG29Reparam
import Definitions.hex_a8.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_SG29Spec
import Definitions.hex_a6.hex_03.Def_SingularityLab_C2ProofContext_Geometry_SG30Spec
import Definitions.hex_66.hex_fb.Def_SingularityLab_C2ProofContext_Geometry_SG31Spec
import Definitions.hex_c7.hex_ec.Def_SingularityLab_C2ProofContext_Geometry_SG32Bridge
import Definitions.hex_52.hex_d0.Def_SingularityLab_C2ProofContext_Geometry_SG32Spec
import Definitions.hex_4e.hex_63.Def_SingularityLab_C2ProofContext_Geometry_SG33Spec
import Definitions.hex_da.hex_ab.Def_SingularityLab_C2ProofContext_Geometry_SG34Spec
import Definitions.hex_de.hex_89.Def_SingularityLab_C2ProofContext_Geometry_SG35Spec
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_43.hex_1f.Def_SingularityLab_C2ProofContext_MatrixODE_PlateauAverage
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Definitions.hex_3b.hex_8f.Def_SingularityLab_C2ProofContext_MatrixODE_TidalVanish
import Theorems.hex_40.hex_d0.Thm_SingularityLab_Geometry_FormAlg_exists_orthonormal_of_posDef
import Theorems.hex_17.hex_23.Thm_SingularityLab_Geometry_LorentzMetricC2_surfaceGramRead_standard_nondegenerate_of_orthonormal
import Theorems.hex_a8.hex_ed.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_C2EmbeddedFutureTrappedSurface_continuous_fixedScaleExpansion
import Theorems.hex_4c.hex_4b.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_C2EmbeddedFutureTrappedSurface_fixedScaleNormalGeo_maximal_future_null
import Theorems.hex_ac.hex_53.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_C2EmbeddedFutureTrappedSurface_isCompact_normalDirections
import Theorems.hex_2e.hex_f6.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_C2EmbeddedFutureTrappedSurface_normalDirections_nonempty
import Theorems.hex_0b.hex_80.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_IsJacobiAlong_eqOn_two
import Theorems.hex_fa.hex_dd.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_IsSpacetimeGeodesic_gA_vel_const
import Theorems.hex_bf.hex_a5.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_jacobi_local_solvable
import Theorems.hex_27.hex_6a.Thm_SingularityLab_Geometry_SG32Spec_exists_adaptedFrame
import Theorems.hex_47.hex_12.Thm_SingularityLab_Geometry_SG34Spec_trappedFocalIndexPackage
import Theorems.hex_ad.hex_cf.Thm_SingularityLab_Geometry_glue_exists

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
namespace SingularityLab.Geometry
end SingularityLab.Geometry
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.Analysis.LocalFlowData
end SingularityLab.Analysis.LocalFlowData
namespace SingularityLab.Geometry.C1Along
end SingularityLab.Geometry.C1Along
namespace SingularityLab.Geometry.C2AtlasScaleCover
end SingularityLab.Geometry.C2AtlasScaleCover
namespace SingularityLab.Geometry.C2ChartBall
end SingularityLab.Geometry.C2ChartBall
namespace SingularityLab.Geometry.C2EmbeddedCarrierChart
end SingularityLab.Geometry.C2EmbeddedCarrierChart
namespace SingularityLab.Geometry.FormAlg
end SingularityLab.Geometry.FormAlg
namespace SingularityLab.Geometry.HalfSpace
end SingularityLab.Geometry.HalfSpace
namespace SingularityLab.Geometry.IsLorentzian
end SingularityLab.Geometry.IsLorentzian
namespace SingularityLab.Geometry.LorentzMetric
end SingularityLab.Geometry.LorentzMetric
namespace SingularityLab.Geometry.LorentzMetricC2
end SingularityLab.Geometry.LorentzMetricC2
namespace SingularityLab.Geometry.LorentzSpacetime
end SingularityLab.Geometry.LorentzSpacetime
namespace SingularityLab.Geometry.LorentzSpacetimeC2
end SingularityLab.Geometry.LorentzSpacetimeC2
namespace SingularityLab.Geometry.Minkowski
end SingularityLab.Geometry.Minkowski
namespace SingularityLab.Geometry.PW
end SingularityLab.Geometry.PW
namespace SingularityLab.Geometry.PWC2
end SingularityLab.Geometry.PWC2
namespace SingularityLab.Geometry.PlaneWave
end SingularityLab.Geometry.PlaneWave
namespace SingularityLab.Geometry.SG22Spec
end SingularityLab.Geometry.SG22Spec
namespace SingularityLab.Geometry.SG23Spec
end SingularityLab.Geometry.SG23Spec
namespace SingularityLab.Geometry.SG24Spec
end SingularityLab.Geometry.SG24Spec
namespace SingularityLab.Geometry.SG25Spec
end SingularityLab.Geometry.SG25Spec
namespace SingularityLab.Geometry.SG26Spec
end SingularityLab.Geometry.SG26Spec
namespace SingularityLab.Geometry.SG27Cone
end SingularityLab.Geometry.SG27Cone
namespace SingularityLab.Geometry.SG27Spec
end SingularityLab.Geometry.SG27Spec
namespace SingularityLab.Geometry.SG28Spec
end SingularityLab.Geometry.SG28Spec
namespace SingularityLab.Geometry.SG29RSpec
end SingularityLab.Geometry.SG29RSpec
namespace SingularityLab.Geometry.SG29Spec
end SingularityLab.Geometry.SG29Spec
namespace SingularityLab.Geometry.SG30Spec
end SingularityLab.Geometry.SG30Spec
namespace SingularityLab.Geometry.SG31Spec
end SingularityLab.Geometry.SG31Spec
namespace SingularityLab.Geometry.SG32Spec
end SingularityLab.Geometry.SG32Spec
namespace SingularityLab.Geometry.SG33Spec
end SingularityLab.Geometry.SG33Spec
namespace SingularityLab.Geometry.SG34Spec
end SingularityLab.Geometry.SG34Spec
namespace SingularityLab.Geometry.SG35Spec
end SingularityLab.Geometry.SG35Spec
namespace SingularityLab.Geometry.StrictC2
end SingularityLab.Geometry.StrictC2
namespace SingularityLab.Geometry.TwoChart
end SingularityLab.Geometry.TwoChart
namespace SingularityLab.MatrixODE.ForwardHalfPlateauAverage
end SingularityLab.MatrixODE.ForwardHalfPlateauAverage
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
namespace SingularityLab.MatrixODE.PlateauAverageNonneg
end SingularityLab.MatrixODE.PlateauAverageNonneg
namespace SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage
end SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage
namespace SingularityLab.Geometry.C2AtlasScaleCover.mk
end SingularityLab.Geometry.C2AtlasScaleCover.mk
namespace SingularityLab.Geometry.C2EmbeddedCarrierChart.mk
end SingularityLab.Geometry.C2EmbeddedCarrierChart.mk
namespace SingularityLab.Geometry.LorentzMetric.ChartMap
end SingularityLab.Geometry.LorentzMetric.ChartMap
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
namespace SingularityLab.Geometry.LorentzMetric.IsFocalTensor
end SingularityLab.Geometry.LorentzMetric.IsFocalTensor
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesic
end SingularityLab.Geometry.LorentzMetric.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
end SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
namespace SingularityLab.Geometry.LorentzMetric.IsJacobiField
end SingularityLab.Geometry.LorentzMetric.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetric.IsNullFrame
end SingularityLab.Geometry.LorentzMetric.IsNullFrame
namespace SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
end SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
namespace SingularityLab.Geometry.LorentzMetric.IsVariation
end SingularityLab.Geometry.LorentzMetric.IsVariation
namespace SingularityLab.Geometry.LorentzMetric.NullNormalPatch
end SingularityLab.Geometry.LorentzMetric.NullNormalPatch
namespace SingularityLab.Geometry.LorentzMetric.UNData
end SingularityLab.Geometry.LorentzMetric.UNData
namespace SingularityLab.Geometry.LorentzMetric.mk
end SingularityLab.Geometry.LorentzMetric.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
namespace SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow
end SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow
namespace SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
end SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
end SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetricC2.mk
end SingularityLab.Geometry.LorentzMetricC2.mk
namespace SingularityLab.Geometry.LorentzSpacetime.AllInextCausalGeodesicsConjugate
end SingularityLab.Geometry.LorentzSpacetime.AllInextCausalGeodesicsConjugate
namespace SingularityLab.Geometry.LorentzSpacetime.C1At
end SingularityLab.Geometry.LorentzSpacetime.C1At
namespace SingularityLab.Geometry.LorentzSpacetime.CCone
end SingularityLab.Geometry.LorentzSpacetime.CCone
namespace SingularityLab.Geometry.LorentzSpacetime.CLIn
end SingularityLab.Geometry.LorentzSpacetime.CLIn
namespace SingularityLab.Geometry.LorentzSpacetime.Caus
end SingularityLab.Geometry.LorentzSpacetime.Caus
namespace SingularityLab.Geometry.LorentzSpacetime.CausLen
end SingularityLab.Geometry.LorentzSpacetime.CausLen
namespace SingularityLab.Geometry.LorentzSpacetime.CausalCover
end SingularityLab.Geometry.LorentzSpacetime.CausalCover
namespace SingularityLab.Geometry.LorentzSpacetime.Chain
end SingularityLab.Geometry.LorentzSpacetime.Chain
namespace SingularityLab.Geometry.LorentzSpacetime.ChartC
end SingularityLab.Geometry.LorentzSpacetime.ChartC
namespace SingularityLab.Geometry.LorentzSpacetime.ChartPiece
end SingularityLab.Geometry.LorentzSpacetime.ChartPiece
namespace SingularityLab.Geometry.LorentzSpacetime.ChartT
end SingularityLab.Geometry.LorentzSpacetime.ChartT
namespace SingularityLab.Geometry.LorentzSpacetime.Chron
end SingularityLab.Geometry.LorentzSpacetime.Chron
namespace SingularityLab.Geometry.LorentzSpacetime.GSeg
end SingularityLab.Geometry.LorentzSpacetime.GSeg
namespace SingularityLab.Geometry.LorentzSpacetime.HyperData
end SingularityLab.Geometry.LorentzSpacetime.HyperData
namespace SingularityLab.Geometry.LorentzSpacetime.HypersurfacePatch
end SingularityLab.Geometry.LorentzSpacetime.HypersurfacePatch
namespace SingularityLab.Geometry.LorentzSpacetime.IsAchronal
end SingularityLab.Geometry.LorentzSpacetime.IsAchronal
namespace SingularityLab.Geometry.LorentzSpacetime.IsCausalCurve
end SingularityLab.Geometry.LorentzSpacetime.IsCausalCurve
namespace SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete
end SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete
namespace SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsMaximalSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsMaximalSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsPastInextCausal
end SingularityLab.Geometry.LorentzSpacetime.IsPastInextCausal
namespace SingularityLab.Geometry.LorentzSpacetime.IsPastInextTimelike
end SingularityLab.Geometry.LorentzSpacetime.IsPastInextTimelike
namespace SingularityLab.Geometry.LorentzSpacetime.IsPiece
end SingularityLab.Geometry.LorentzSpacetime.IsPiece
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.IsTimelikeCurve
end SingularityLab.Geometry.LorentzSpacetime.IsTimelikeCurve
namespace SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetime.JacobiAt
end SingularityLab.Geometry.LorentzSpacetime.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetime.LCChart
end SingularityLab.Geometry.LorentzSpacetime.LCChart
namespace SingularityLab.Geometry.LorentzSpacetime.NoPastEnd
end SingularityLab.Geometry.LorentzSpacetime.NoPastEnd
namespace SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage
end SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage
namespace SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence
end SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence
namespace SingularityLab.Geometry.LorentzSpacetime.PW
end SingularityLab.Geometry.LorentzSpacetime.PW
namespace SingularityLab.Geometry.LorentzSpacetime.ParallelAt
end SingularityLab.Geometry.LorentzSpacetime.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetime.PastRay
end SingularityLab.Geometry.LorentzSpacetime.PastRay
namespace SingularityLab.Geometry.LorentzSpacetime.RicciConvergence
end SingularityLab.Geometry.LorentzSpacetime.RicciConvergence
namespace SingularityLab.Geometry.LorentzSpacetime.ScreenData
end SingularityLab.Geometry.LorentzSpacetime.ScreenData
namespace SingularityLab.Geometry.LorentzSpacetime.StronglyCausalAt
end SingularityLab.Geometry.LorentzSpacetime.StronglyCausalAt
namespace SingularityLab.Geometry.LorentzSpacetime.TCone
end SingularityLab.Geometry.LorentzSpacetime.TCone
namespace SingularityLab.Geometry.LorentzSpacetime.TL
end SingularityLab.Geometry.LorentzSpacetime.TL
namespace SingularityLab.Geometry.LorentzSpacetime.TLs
end SingularityLab.Geometry.LorentzSpacetime.TLs
namespace SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage
end SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage
namespace SingularityLab.Geometry.LorentzSpacetime.TimelikeRicciConvergence
end SingularityLab.Geometry.LorentzSpacetime.TimelikeRicciConvergence
namespace SingularityLab.Geometry.LorentzSpacetime.mk
end SingularityLab.Geometry.LorentzSpacetime.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
end SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Caus
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Caus
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Chron
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Chron
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2CompactSurfaceSupport
end SingularityLab.Geometry.LorentzSpacetimeC2.C2CompactSurfaceSupport
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedCompactSpacelikeHypersurface
end SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedCompactSpacelikeHypersurface
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedFutureTrappedSurface
end SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedFutureTrappedSurface
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate
end SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCore
end SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCore
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCoreComplete
end SingularityLab.Geometry.LorentzSpacetimeC2.C2HPGlobalCoreComplete
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart
end SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2NullCongruenceFamily
end SingularityLab.Geometry.LorentzSpacetimeC2.C2NullCongruenceFamily
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Q4CompactnessData
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Q4CompactnessData
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch
end SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureNullPair
end SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureNullPair
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureTrappedPoint
end SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureTrappedPoint
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedFocalDichotomy
end SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedFocalDichotomy
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedSurfaceData
end SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedSurfaceData
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CausIn
end SingularityLab.Geometry.LorentzSpacetimeC2.CausIn
namespace SingularityLab.Geometry.LorentzSpacetimeC2.ChronIn
end SingularityLab.Geometry.LorentzSpacetimeC2.ChronIn
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureCausalC2
end SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureCausalC2
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureTimelikeC2
end SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureTimelikeC2
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt
end SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.LocRep
end SingularityLab.Geometry.LorentzSpacetimeC2.LocRep
namespace SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
end SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece
namespace SingularityLab.Geometry.LorentzSpacetimeC2.coneC
end SingularityLab.Geometry.LorentzSpacetimeC2.coneC
namespace SingularityLab.Geometry.LorentzSpacetimeC2.coneT
end SingularityLab.Geometry.LorentzSpacetimeC2.coneT
namespace SingularityLab.Geometry.LorentzSpacetimeC2.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.mk
namespace SingularityLab.Geometry.SG32Spec.IsNullNormalSurfaceAt
end SingularityLab.Geometry.SG32Spec.IsNullNormalSurfaceAt
namespace SingularityLab.Geometry.TwoChart.Carrier
end SingularityLab.Geometry.TwoChart.Carrier
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
end SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.mk
end SingularityLab.Geometry.LorentzMetric.ChartMap.mk
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
namespace SingularityLab.Geometry.LorentzMetric.NullNormalPatch.mk
end SingularityLab.Geometry.LorentzMetric.NullNormalPatch.mk
namespace SingularityLab.Geometry.LorentzMetric.UNData.mk
end SingularityLab.Geometry.LorentzMetric.UNData.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
namespace SingularityLab.Geometry.LorentzSpacetime.CausalCover.mk
end SingularityLab.Geometry.LorentzSpacetime.CausalCover.mk
namespace SingularityLab.Geometry.LorentzSpacetime.Chain.mk
end SingularityLab.Geometry.LorentzSpacetime.Chain.mk
namespace SingularityLab.Geometry.LorentzSpacetime.GSeg.mk
end SingularityLab.Geometry.LorentzSpacetime.GSeg.mk
namespace SingularityLab.Geometry.LorentzSpacetime.LCChart.mk
end SingularityLab.Geometry.LorentzSpacetime.LCChart.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundarySuffixDevelopment.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2CompactSurfaceSupport.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2CompactSurfaceSupport.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedCompactSpacelikeHypersurface.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedCompactSpacelikeHypersurface.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedFutureTrappedSurface.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedFutureTrappedSurface.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2FocalTimeCertificate.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2NullCongruenceFamily.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2NullCongruenceFamily.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Q4CompactnessData.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Q4CompactnessData.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2RegularCarrierPatch.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureNullPair.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureNullPair.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureTrappedPoint.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2SelectedFutureTrappedPoint.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedSurfaceData.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2TrappedSurfaceData.mk
namespace SingularityLab.Geometry.TwoChart.Carrier.mk
end SingularityLab.Geometry.TwoChart.Carrier.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization.mk

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]





namespace LorentzMetricC2

variable [FiniteDimensional ℝ E] {M : LorentzMetricC2 E}

/-- `covD` depends only on the eventual germ of the vector field. -/
private theorem covD_congr {γ V₁ V₂ : ℝ → E} {t : ℝ} (hV : V₁ =ᶠ[𝓝 t] V₂) :
    M.covD γ V₁ t = M.covD γ V₂ t := by
  simp only [covD, hV.deriv_eq, hV.self_of_nhds]

namespace ChartMapC3

variable (C : M.ChartMapC3) {y : E}





















end ChartMapC3

end LorentzMetricC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold



section Glue





variable {α β : Type*}



end Glue





variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable {M : LorentzMetric E}













end LorentzMetric

end SingularityLab.Geometry

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable {M : LorentzMetric E}



end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

private theorem rep_congr {e : OpenPartialHomeomorph X E} {γ : ℝ → X} {V W : ℝ → E} {t : ℝ}
    (h : V =ᶠ[𝓝 t] W) : rep e γ V =ᶠ[𝓝 t] rep e γ W :=
  h.mono fun s hs => by simp only [rep, hs]



namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)
























































end LorentzSpacetime

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2



end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

























private theorem covDA_congr {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (h : V =ᶠ[𝓝 t] W) :
    S.covDA γ V t = S.covDA γ W t :=
  LorentzMetricC2.covD_congr (rep_congr h)

private theorem covDA_eventuallyEq {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (h : V =ᶠ[𝓝 t] W) :
    S.covDA γ V =ᶠ[𝓝 t] S.covDA γ W :=
  h.eventuallyEq_nhds.mono fun _ hs => S.covDA_congr hs

private theorem alongDiffAt_congr {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (h : V =ᶠ[𝓝 t] W)
    (hV : AlongDiffAt γ V t) : AlongDiffAt γ W t :=
  hV.congr_of_eventuallyEq (rep_congr h).symm





































private theorem JacobiAt.congr {γ : ℝ → X} {J J' : ℝ → E} {t : ℝ} (h : J =ᶠ[𝓝 t] J')
    (hJ : S.JacobiAt γ J t) : S.JacobiAt γ J' t := by
  have hc := S.covDA_eventuallyEq (γ := γ) h
  refine ⟨⟨alongDiffAt_congr h hJ.1.1, alongDiffAt_congr hc hJ.1.2⟩, ?_⟩
  rw [← S.covDA_congr hc, show S.riemA γ J' (vel γ) (vel γ) t = S.riemA γ J (vel γ) (vel γ) t by
    simp only [riemA, h.self_of_nhds]]
  exact hJ.2







private theorem IsJacobiAlong.eqOn {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {K : Set ℝ} (hKo : IsOpen K) (hKc : IsPreconnected K) (hKI : K ⊆ I) {J₁ J₂ : ℝ → E}
    (h₁ : S.IsJacobiAlong γ J₁ K) (h₂ : S.IsJacobiAlong γ J₂ K) {s : ℝ} (hs : s ∈ K)
    (hJ : J₁ s = J₂ s) (hP : S.covDA γ J₁ s = S.covDA γ J₂ s) : EqOn J₁ J₂ K :=
  fun _ hr => (SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.eqOn_two S hγ hKo hKc hKI h₁ h₂ hs hJ hP hr).1



/-- **Jacobi fields along a space-time geodesic on its whole interval** with arbitrary initial data
`(J(t₀), D_tJ(t₀))`. -/
private theorem exists_jacobiAlong {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) (j p : E) : ∃ J, S.IsJacobiAlong γ J I ∧ J t₀ = j ∧ S.covDA γ J t₀ = p := by
  obtain ⟨J, hJ, h0⟩ := glue_exists hγ.2.1 (S.JacobiAt γ) (fun J t => (J t, S.covDA γ J t))
    (fun h hJ => JacobiAt.congr S h hJ)
    (fun h => by simp only [h.self_of_nhds, S.covDA_congr h])
    (fun t ht => S.jacobi_local_solvable hγ t ht)
    (fun hKo hKc hKI hJ₁ hJ₂ s hs h0 => IsJacobiAlong.eqOn S hγ hKo hKc hKI hJ₁ hJ₂ hs
      (congrArg Prod.fst h0) (congrArg Prod.snd h0)) ht₀ (j, p)
  exact ⟨J, hJ, congrArg Prod.fst h0, congrArg Prod.snd h0⟩





end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace FormAlg

variable {b : E →L[ℝ] E →L[ℝ] ℝ} {d : ℕ}







variable {T k l : E} {e : Fin d → E}









end FormAlg

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {d : ℕ} {x T k l : E} {e : Fin d → E}

private theorem isSymmForm_g (hx : x ∈ M.U) : IsSymmForm (M.g x) := (M.lorentz x hx).1







end LorentzMetricC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable {M : LorentzMetricC2 E}





end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)









private theorem maxGeo_spec (p : X) (v : E) (t₀ : ℝ) :
    t₀ ∈ S.maxDom p v t₀ ∧ S.maxGeo p v t₀ t₀ = p ∧ vel (E := E) (S.maxGeo p v t₀) t₀ = v ∧
    S.IsMaximalSpacetimeGeodesic (S.maxGeo p v t₀) (S.maxDom p v t₀) ∧
    ∀ (γ' : ℝ → X) (J : Set ℝ), S.IsSpacetimeGeodesic γ' J → t₀ ∈ J → γ' t₀ = p →
      vel (E := E) γ' t₀ = v → J ⊆ S.maxDom p v t₀ ∧ EqOn γ' (S.maxGeo p v t₀) J :=
  (Classical.choose_spec (Classical.choose_spec (S.exists_maximal_spacetimeGeodesic p v t₀))).2





end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG32Spec

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE SG31Spec LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

variable (S : LorentzSpacetimeC2 E X) {d : ℕ} {σ : (Fin d → ℝ) → X} {ℓ : (Fin d → ℝ) → E}
  {u₀ : Fin d → ℝ}





































private theorem normalGeo_spec :
    (0 : ℝ) ∈ normalDom S σ ℓ u₀ ∧ normalGeo S σ ℓ u₀ 0 = σ u₀ ∧
      vel (E := E) (normalGeo S σ ℓ u₀) 0 = ℓ u₀ ∧
      S.IsMaximalSpacetimeGeodesic (normalGeo S σ ℓ u₀) (normalDom S σ ℓ u₀) :=
  let hm := S.maxGeo_spec (σ u₀) (ℓ u₀) 0
  ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩

private theorem normalGeo_geod : S.IsSpacetimeGeodesic (normalGeo S σ ℓ u₀) (normalDom S σ ℓ u₀) :=
  (normalGeo_spec S).2.2.2.1

private theorem met_normalGeo_zero :
    (S.met (normalGeo S σ ℓ u₀ 0)).g (chartAt E (normalGeo S σ ℓ u₀ 0) (normalGeo S σ ℓ u₀ 0)) =
      gBase S σ u₀ := by
  rw [(normalGeo_spec S).2.1]; rfl

private theorem gA_zero (V W : ℝ → E) :
    S.gA (normalGeo S σ ℓ u₀) V W 0 = gBase S σ u₀ (V 0) (W 0) := by
  simp only [LorentzSpacetimeC2.gA]; rw [met_normalGeo_zero]







private theorem normalGeo_null (h : IsNullNormalSurfaceAt S σ ℓ u₀) {t : ℝ}
    (ht : t ∈ normalDom S σ ℓ u₀) :
    S.gA (normalGeo S σ ℓ u₀) (vel (normalGeo S σ ℓ u₀)) (vel (normalGeo S σ ℓ u₀)) t = 0 := by
  rw [(normalGeo_geod S).gA_vel_const S ht (normalGeo_spec S).1, gA_zero,
    (normalGeo_spec S).2.2.1]
  exact gBase_ell_ell S h





private theorem exists_orthonormalTangent (h : IsNullNormalSurfaceAt S σ ℓ u₀) :
    ∃ u, IsOrthonormalTangent S σ u₀ u := by
  classical
  let D := fderiv ℝ (surfRead (E := E) σ u₀) u₀
  let W : Submodule ℝ E := LinearMap.range (D : (Fin d → ℝ) →ₗ[ℝ] E)
  have hWpos : ∀ w ∈ W, w ≠ 0 → 0 < gBase S σ u₀ w w := by
    rintro w ⟨v, rfl⟩ hw
    exact h.2.2.2.1 v (fun hv => hw (by simp [hv]))
  have hWdim : Module.finrank ℝ W = d := by
    rw [LinearMap.finrank_range_of_inj (surfTan_injective S h), Module.finrank_fin_fun]
  obtain ⟨fe, hfeW, hfe⟩ := FormAlg.exists_orthonormal_of_posDef
    ((S.met (σ u₀)).isSymmForm_g (S.met_mem_U (σ u₀))) W hWpos hWdim
  choose u hu using fun j => (hfeW j : fe j ∈ LinearMap.range (D : (Fin d → ℝ) →ₗ[ℝ] E))
  refine ⟨u, fun a b => ?_⟩
  have ha : surfTan σ u₀ (u a) = fe a := by simpa [surfTan, D] using hu a
  have hb : surfTan σ u₀ (u b) = fe b := by simpa [surfTan, D] using hu b
  rw [ha, hb]
  exact hfe a b







/-- **G2.** -/
private theorem adaptedNullFrame : AdaptedNullFrame S := by
  intro d hdim σ ℓ u₀ h
  obtain ⟨h0, hγ0, hv0, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  refine ⟨h0, hγ0, hv0, hmax, fun t ht => normalGeo_null S h ht, exists_orthonormalTangent S h,
    fun u hu => ⟨exists_adaptedFrame S hdim h hu, ?_⟩⟩
  choose J hJ using fun a => S.exists_jacobiAlong hmax.1 h0 (surfTan σ u₀ (u a))
    (nullWeingarten S σ ℓ u₀ (u a))
  exact ⟨J, fun a => (hJ a).1, fun a => (hJ a).2.1, fun a => (hJ a).2.2⟩

















end SG32Spec

end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- The finite upper endpoint of a bounded actual maximal affine domain is not attained. -/
private theorem c2_finite_upper_end {G : ℝ → X} {D : Set ℝ}
    (hG : S.IsMaximalSpacetimeGeodesic G D) (hD : BddAbove D) :
    ∃ T : ℝ, IsLUB D T ∧ ∀ t ∈ D, t < T := by
  refine ⟨sSup D, isLUB_csSup hG.1.2.2.1 hD, fun t ht => ?_⟩
  refine lt_of_le_of_ne (le_csSup hD ht) fun heq => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hG.1.1 t ht
  have hd : dist (t + ε / 2) t < ε := by
    rw [Real.dist_eq, show t + ε / 2 - t = ε / 2 by ring, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hb := le_csSup hD (hball hd)
  linarith





end LorentzSpacetimeC2
end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set SG31Spec SG32Spec SG34Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}





/-- SG34's proved package yields the typed focal-time/affine dichotomy. -/
private theorem c2_trapped_focal_dichotomy
    (d : ℕ) [NeZero d] (hdim : Module.finrank ℝ E = d + 1 + 1) (hdpos : 0 < d)
    (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ : Fin d → ℝ) (u : Fin d → Fin d → ℝ)
    (hσ : SG32Spec.IsNullNormalSurfaceAt S σ ℓ u₀)
    (hu : SG32Spec.IsOrthonormalTangent S σ u₀ u)
    (hθ : SG32Spec.nullExpansion S σ ℓ u₀ u < 0)
    (hRic : ∀ t ∈ normalDom S σ ℓ u₀, 0 ≤ t →
      0 ≤ S.ricA (normalGeo S σ ℓ u₀) t)
    (J : Fin d → ℝ → E)
    (hJ : SG32Spec.IsSurfaceJacobi S σ ℓ u₀ u J) :
    C2TrappedFocalDichotomy (S := S) d σ ℓ u₀ u J := by
  obtain ⟨n, e, hframe, hanchor, hbranch⟩ :=
    SG34Spec.trappedFocalIndexPackage S d hdim hdpos σ ℓ u₀ u hσ hu hθ hRic J hJ
  rcases hbranch with hfocus | haffine
  · rcases hfocus with ⟨t₁, ht₁D, ht₁pos, ht₁bound, ht₁seg, hdata, c, hc, β,
      hcomb, hzero, hexists, hneg⟩
    exact C2TrappedFocalDichotomy.focal (S := S)
      ⟨n, e, hframe, hanchor, t₁, ht₁D, ht₁pos, ht₁bound, ht₁seg, hdata,
        c, hc, β, hcomb, hzero, hexists, hneg⟩
  · exact C2TrappedFocalDichotomy.affine (S := S) haffine





end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology SG32Spec Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E)













private theorem surfaceExpansionRead_of_gram_eq_one {φ : (Fin 2 → ℝ) → E}
    {b : Fin 2 → Fin 2 → ℝ} {u : Fin 2 → ℝ}
    (hG : M.surfaceGramRead φ b u = 1) (n : E) :
    M.surfaceExpansionRead φ b u n =
      -(M.surfaceSecondRead φ b u n 0 0 + M.surfaceSecondRead φ b u n 1 1) := by
  dsimp only [surfaceExpansionRead]
  rw [hG]
  norm_num [Matrix.one_apply]

end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace SG32Spec

variable (S : LorentzSpacetimeC2 E X) {σ : (Fin 2 → ℝ) → X}
  {ell : (Fin 2 → ℝ) → E} {u₀ : Fin 2 → ℝ} {b : Fin 2 → Fin 2 → ℝ}

private theorem surfaceGramRead_eq_one (hb : IsOrthonormalTangent S σ u₀ b) :
    (S.met (σ u₀)).surfaceGramRead (surfRead (E := E) σ u₀) b u₀ = 1 := by
  ext i j
  exact hb i j

/-- The local inverse-Gram expression is the actual SG32 expansion at an orthonormal surface
point. This uses the proved Weingarten identity, not derivatives of a normalized field. -/
private theorem surfaceExpansionRead_eq_nullExpansion (hell : IsNullNormalSurfaceAt S σ ell u₀)
    (hb : IsOrthonormalTangent S σ u₀ b) :
    (S.met (σ u₀)).surfaceExpansionRead (surfRead (E := E) σ u₀) b u₀ (ell u₀) =
      nullExpansion S σ ell u₀ b := by
  rw [(S.met (σ u₀)).surfaceExpansionRead_of_gram_eq_one (surfaceGramRead_eq_one S hb)]
  simp only [nullExpansion, Matrix.trace, Matrix.diag, Fin.sum_univ_two, chiMat,
    chiForm_eq S hell]
  change -(nullSecondFF S σ ell u₀ (b 0) (b 0) + nullSecondFF S σ ell u₀ (b 1) (b 1)) =
    -nullSecondFF S σ ell u₀ (b 0) (b 0) + -nullSecondFF S σ ell u₀ (b 1) (b 1)
  ring





end SG32Spec
end SingularityLab.Geometry

end

section



set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology Matrix ContinuousLinearMap











private theorem c2Det2_congruence (U G : C2Mat2) :
    c2Det2 (c2Congruence2 U G) = c2Det2 U ^ 2 * c2Det2 G := by
  dsimp [c2Det2, c2Congruence2]
  ring

private theorem c2Mixed2_congruence (U G H : C2Mat2) :
    c2Mixed2 (c2Congruence2 U G) (c2Congruence2 U H) =
      c2Det2 U ^ 2 * c2Mixed2 G H := by
  dsimp [c2Mixed2, c2Congruence2, c2Det2]
  ring

/-- Algebraic invariance; no nonsingular-Gram premise is needed for this identity.
The nonzero-Gram premise used for continuity is proved separately from spacelikeness. -/
private theorem c2ExpansionTrace_congruence (U G H : C2Mat2) (hU : c2Det2 U ≠ 0) :
    c2ExpansionTrace (c2Congruence2 U G) (c2Congruence2 U H) = c2ExpansionTrace G H := by
  dsimp only [c2ExpansionTrace]
  rw [c2Mixed2_congruence, c2Det2_congruence, ← mul_neg]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hU)







private theorem c2TransformFrame_standard (b : Fin 2 → Fin 2 → ℝ) :
    c2TransformFrame c2StandardFrame (c2FrameMatrix b) = b := by
  funext i j
  fin_cases j <;> simp [c2TransformFrame, c2StandardFrame, c2FrameMatrix]





variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
namespace LorentzMetricC2
variable (M : LorentzMetricC2 E)

private theorem surfaceGramRead_transform (φ : (Fin 2 → ℝ) → E)
    (b : Fin 2 → Fin 2 → ℝ) (U : C2Mat2) (u : Fin 2 → ℝ) :
    M.surfaceGramRead φ (c2TransformFrame b U) u =
      c2Congruence2 U (M.surfaceGramRead φ b u) := by
  ext i j
  simp only [surfaceGramRead, c2TransformFrame, c2Congruence2,
    map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

private theorem surfaceSecondRead_transform (φ : (Fin 2 → ℝ) → E)
    (b : Fin 2 → Fin 2 → ℝ) (U : C2Mat2) (u : Fin 2 → ℝ) (n : E) :
    M.surfaceSecondRead φ (c2TransformFrame b U) u n =
      c2Congruence2 U (M.surfaceSecondRead φ b u n) := by
  ext i j
  simp only [surfaceSecondRead, c2TransformFrame, c2Congruence2,
    map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- Every actual invertible parameter-frame change preserves expansion. -/
private theorem surfaceExpansionRead_transform (φ : (Fin 2 → ℝ) → E)
    (b : Fin 2 → Fin 2 → ℝ) (U : C2Mat2) (u : Fin 2 → ℝ) (n : E)
    (hU : c2Det2 U ≠ 0) :
    M.surfaceExpansionRead φ (c2TransformFrame b U) u n =
      M.surfaceExpansionRead φ b u n := by
  change c2ExpansionTrace (M.surfaceGramRead φ (c2TransformFrame b U) u)
    (M.surfaceSecondRead φ (c2TransformFrame b U) u n) =
      c2ExpansionTrace (M.surfaceGramRead φ b u) (M.surfaceSecondRead φ b u n)
  rw [M.surfaceGramRead_transform, M.surfaceSecondRead_transform]
  exact c2ExpansionTrace_congruence U _ _ hU



private theorem surfaceExpansionRead_frame (φ : (Fin 2 → ℝ) → E)
    (b : Fin 2 → Fin 2 → ℝ) (u : Fin 2 → ℝ) (n : E)
    (hb : c2Det2 (c2FrameMatrix b) ≠ 0) :
    M.surfaceExpansionRead φ b u n = M.surfaceExpansionRead φ c2StandardFrame u n := by
  rw [← M.surfaceExpansionRead_transform φ c2StandardFrame (c2FrameMatrix b) u n hb,
    c2TransformFrame_standard]







end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace SG32Spec
variable (S : LorentzSpacetimeC2 E X) {σ : (Fin 2 → ℝ) → X}
  {ell : (Fin 2 → ℝ) → E} {u₀ : Fin 2 → ℝ} {b : Fin 2 → Fin 2 → ℝ}

/-- The fixed coordinate-frame reading agrees with actual SG32 expansion for every actual
orthonormal frame and genuine C¹ local null normal field. -/
private theorem surfaceExpansionRead_standard_eq_nullExpansion
    (hell : IsNullNormalSurfaceAt S σ ell u₀) (hb : IsOrthonormalTangent S σ u₀ b) :
    (S.met (σ u₀)).surfaceExpansionRead (surfRead (E := E) σ u₀)
      c2StandardFrame u₀ (ell u₀) = nullExpansion S σ ell u₀ b := by
  have hframe := (S.met (σ u₀)).surfaceGramRead_standard_nondegenerate_of_orthonormal
    (surfRead (E := E) σ u₀) b u₀ (surfaceGramRead_eq_one S hb)
  rw [← (S.met (σ u₀)).surfaceExpansionRead_frame _ b _ _ hframe.1]
  exact surfaceExpansionRead_eq_nullExpansion S hell hb

end SG32Spec
end SingularityLab.Geometry

end

section



set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology SG32Spec Matrix ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}





private theorem C2EmbeddedFutureTrappedSurface.fixedScaleExpansionPoint_spec
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (q : S.c2NormalDirectionSet D.carrier) :
    let P := D.fixedScaleExpansionPoint hdim q;
    P.σ P.u₀ = q.1.proj ∧ Nonempty (C2EmbeddedCarrierChart D.carrier P.σ P.u₀) ∧
      ∃ ell : (Fin 2 → ℝ) → E, IsNullNormalSurfaceAt S P.σ ell P.u₀ ∧
        ell P.u₀ = ((D.fixedScaleNormalMap q).2 : E) ∧
        S.IsFutureVecC2 (P.σ P.u₀) (ell P.u₀) ∧ nullExpansion S P.σ ell P.u₀ P.frame < 0 :=
  Classical.choose_spec (D.fixedScale_normal_extension hdim q)



private theorem C2EmbeddedFutureTrappedSurface.fixedScaleExpansion_neg
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (q : S.c2NormalDirectionSet D.carrier) : D.fixedScaleExpansion hdim q < 0 := by
  obtain ⟨hp, hC, ell, hell, hval, hf, hneg⟩ := D.fixedScaleExpansionPoint_spec hdim q
  change (S.met _).surfaceExpansionRead _ c2StandardFrame _ _ < 0
  rw [← hval, surfaceExpansionRead_standard_eq_nullExpansion S hell
    (D.fixedScaleExpansionPoint hdim q).orthonormal]
  exact hneg











/-- Strictly negative actual expansion on the proved compact nonempty normal-direction total
space has a single positive quantitative margin in the fixed global affine scale. -/
private theorem C2EmbeddedFutureTrappedSurface.exists_uniform_fixedScaleExpansion_margin
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : S.c2NormalDirectionSet D.carrier,
      D.fixedScaleExpansion hdim q ≤ -ε := by
  have : CompactSpace (S.c2NormalDirectionSet D.carrier) :=
    isCompact_iff_compactSpace.mp D.isCompact_normalDirections
  obtain ⟨q, hq⟩ := D.normalDirections_nonempty
  have hnonempty : (Set.univ : Set (S.c2NormalDirectionSet D.carrier)).Nonempty :=
    ⟨⟨q, hq⟩, Set.mem_univ _⟩
  obtain ⟨qmax, _, hmax⟩ := isCompact_univ.exists_isMaxOn hnonempty
    (D.continuous_fixedScaleExpansion hdim).continuousOn
  refine ⟨-(D.fixedScaleExpansion hdim qmax), neg_pos.mpr (D.fixedScaleExpansion_neg hdim qmax), ?_⟩
  intro q
  simpa only [neg_neg, Set.mem_ofPred_eq] using hmax (Set.mem_univ q)

end LorentzSpacetimeC2
end SingularityLab.Geometry

end

section



set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology SG32Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/-- A single ε and bound 2/ε apply to every actual normal ray in the constructed global scale.
The affine alternative is a real finite unachieved LUB of that ray's actual maximal domain.
The focal alternative retains the actual SG34 focal/index certificate. This does not assert
that a focal point itself yields a timelike path or a global causal contradiction. -/
private theorem C2EmbeddedFutureTrappedSurface.__p2m_sourceProof_279e2c7c8c0b4f63
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (hRic : S.C2RicciConvergence) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : S.c2NormalDirectionSet D.carrier,
      let P := D.fixedScaleExpansionPoint hdim q;
      ∃ (ell : (Fin 2 → ℝ) → E) (J : Fin 2 → ℝ → E),
        IsNullNormalSurfaceAt S P.σ ell P.u₀ ∧
        ell P.u₀ = ((D.fixedScaleNormalMap q).2 : E) ∧
        IsSurfaceJacobi S P.σ ell P.u₀ P.frame J ∧
        normalGeo S P.σ ell P.u₀ = D.fixedScaleNormalGeo q ∧
        normalDom S P.σ ell P.u₀ = D.fixedScaleNormalDom q ∧
        ((∃ F : C2FocalTimeCertificate (S := S) 2 P.σ ell P.u₀ P.frame J,
            F.t₁ ≤ 2 / ε) ∨
          ∃ T : ℝ, IsLUB (D.fixedScaleNormalDom q) T ∧
            (∀ t ∈ D.fixedScaleNormalDom q, t < T) ∧ T ≤ 2 / ε) := by
  obtain ⟨ε, hε, hmargin⟩ := D.exists_uniform_fixedScaleExpansion_margin hdim
  refine ⟨ε, hε, fun q => ?_⟩
  let P := D.fixedScaleExpansionPoint hdim q
  obtain ⟨hp, hC, ell, hell, hval, hf, hneg⟩ := D.fixedScaleExpansionPoint_spec hdim q
  change P.σ P.u₀ = q.1.proj at hp
  change ell P.u₀ = ((D.fixedScaleNormalMap q).2 : E) at hval
  have hgeo : normalGeo S P.σ ell P.u₀ = D.fixedScaleNormalGeo q := by
    simp only [normalGeo, fixedScaleNormalGeo, hp, hval]
  have hdom : normalDom S P.σ ell P.u₀ = D.fixedScaleNormalDom q := by
    simp only [normalDom, fixedScaleNormalDom, hp, hval]
  have hθ : nullExpansion S P.σ ell P.u₀ P.frame = D.fixedScaleExpansion hdim q := by
    change _ = (S.met (P.σ P.u₀)).surfaceExpansionRead
      (surfRead (E := E) P.σ P.u₀) c2StandardFrame P.u₀ _
    rw [← hval, surfaceExpansionRead_standard_eq_nullExpansion S hell P.orthonormal]
  have hbound : 2 / -nullExpansion S P.σ ell P.u₀ P.frame ≤ 2 / ε :=
    div_le_div_of_nonneg_left (by norm_num) hε (by rw [hθ]; linarith [hmargin q])
  have hd : Module.finrank ℝ E = 2 + 1 + 1 := by omega
  have hframe := adaptedNullFrame S 2 hd P.σ ell P.u₀ hell
  obtain ⟨J, hJ⟩ := (hframe.2.2.2.2.2.2 P.frame P.orthonormal).2
  have hmax := D.fixedScaleNormalGeo_maximal_future_null hdim q
  have hR : ∀ t ∈ normalDom S P.σ ell P.u₀, 0 ≤ t →
      0 ≤ S.ricA (normalGeo S P.σ ell P.u₀) t := by
    intro t ht _
    rw [hgeo]
    exact hRic _ _ (hmax.2 t (hdom ▸ ht)).1
  refine ⟨ell, J, hell, hval, hJ, hgeo, hdom, ?_⟩
  rcases c2_trapped_focal_dichotomy 2 hd (by norm_num) P.σ ell P.u₀ P.frame
      hell P.orthonormal hneg hR J hJ with F | haffine
  · exact Or.inl ⟨F, F.t₁_bound.trans hbound⟩
  · have hUB : ∀ t ∈ D.fixedScaleNormalDom q, t < 2 / ε := by
      intro t ht
      exact (haffine t (hdom.symm ▸ ht)).trans_le (by simpa using hbound)
    obtain ⟨T, hT, hTstrict⟩ := c2_finite_upper_end hmax.1
      ⟨2 / ε, fun t ht => (hUB t ht).le⟩
    exact Or.inr ⟨T, hT, hTstrict, hT.2 (fun t ht => (hUB t ht).le)⟩



end LorentzSpacetimeC2
end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedFutureTrappedSurface.__p2m_sourceProof_279e2c7c8c0b4f63) := @SingularityLab.Geometry.LorentzSpacetimeC2.C2EmbeddedFutureTrappedSurface.__p2m_sourceProof_279e2c7c8c0b4f63
