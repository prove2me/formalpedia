-- Prove2me | solution 1 for SingularityLab.Geometry.c2_finite_canonical_families
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:44:31.2796+00:00
-- url     : https://prove2.me/submissions/6d218025-5673-44ba-bad7-cc1b5fb65919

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
import Definitions.hex_22.hex_db.Def_SingularityLab_C2ProofContext_Geometry_C2ChartCorrectionPhase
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
import Definitions.hex_7f.hex_e5.Def_SingularityLab_C2ProofContext_Geometry_C2HPDefs
import Definitions.hex_87.hex_e0.Def_SingularityLab_C2ProofContext_Geometry_C2LocalExpansionRead
import Definitions.hex_7c.hex_c7.Def_SingularityLab_C2ProofContext_Geometry_C2NonlinearChartSplice
import Definitions.hex_83.hex_a8.Def_SingularityLab_C2ProofContext_Geometry_C2NonlinearJunctionRepair
import Definitions.hex_f4.hex_25.Def_SingularityLab_C2ProofContext_Geometry_C2NullDefs
import Definitions.hex_4c.hex_0c.Def_SingularityLab_C2ProofContext_Geometry_C2PastCausalRay
import Definitions.hex_4a.hex_94.Def_SingularityLab_C2ProofContext_Geometry_C2PostFocalAssemblyHelpers
import Definitions.hex_37.hex_d5.Def_SingularityLab_C2ProofContext_Geometry_C2Q3Spec
import Definitions.hex_2c.hex_2c.Def_SingularityLab_C2ProofContext_Geometry_C2RadialDefs
import Definitions.hex_31.hex_eb.Def_SingularityLab_C2ProofContext_Geometry_C2RadialFamily
import Definitions.hex_78.hex_79.Def_SingularityLab_C2ProofContext_Geometry_C2RadialTime
import Definitions.hex_a7.hex_4f.Def_SingularityLab_C2ProofContext_Geometry_C2SelectedNullNormalization
import Definitions.hex_8a.hex_b3.Def_SingularityLab_C2ProofContext_Geometry_C2SelectedNullRayClassification
import Definitions.hex_55.hex_14.Def_SingularityLab_C2ProofContext_Geometry_C2Spacetime
import Definitions.hex_18.hex_4e.Def_SingularityLab_C2ProofContext_Geometry_C2ThreeBlockGrid
import Definitions.hex_5e.hex_21.Def_SingularityLab_C2ProofContext_Geometry_C2ThreeBlockRaw
import Definitions.hex_00.hex_65.Def_SingularityLab_C2ProofContext_Geometry_C2TrappedFocalEvent
import Definitions.hex_0e.hex_c0.Def_SingularityLab_C2ProofContext_Geometry_C2UniformChartBall
import Definitions.hex_1b.hex_3b.Def_SingularityLab_C2ProofContext_Geometry_C2UniformChartRepair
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
import Definitions.hex_a8.hex_20.Def_SingularityLab_C2ProofContext_Geometry_SG35Chart
import Definitions.hex_71.hex_cd.Def_SingularityLab_C2ProofContext_Geometry_SG35Head
import Definitions.hex_de.hex_89.Def_SingularityLab_C2ProofContext_Geometry_SG35Spec
import Definitions.hex_5c.hex_a2.Def_SingularityLab_C2ProofContext_Geometry_SG36Spec
import Definitions.hex_a1.hex_07.Def_SingularityLab_C2ProofContext_Geometry_SG38Spec
import Definitions.hex_50.hex_89.Def_SingularityLab_C2ProofContext_Geometry_SG39Main
import Definitions.hex_02.hex_ab.Def_SingularityLab_C2ProofContext_Geometry_SG39Spec
import Definitions.hex_01.hex_4d.Def_SingularityLab_C2ProofContext_Geometry_SG40Spec
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_43.hex_1f.Def_SingularityLab_C2ProofContext_MatrixODE_PlateauAverage
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Definitions.hex_3b.hex_8f.Def_SingularityLab_C2ProofContext_MatrixODE_TidalVanish
import Theorems.hex_6b.hex_ac.Thm_SingularityLab_Geometry_c2ThreeBlockChart_actual_sources
import Theorems.hex_7b.hex_88.Thm_SingularityLab_Geometry_c2ThreeBlockTime_strict_cells
import Theorems.hex_c3.hex_94.Thm_SingularityLab_Geometry_c2_head_cell_construction
import Theorems.hex_48.hex_7a.Thm_SingularityLab_Geometry_c2_radial_cell_construction
import Theorems.hex_01.hex_8e.Thm_SingularityLab_Geometry_c2_surface_negative_coefficient_primitive
import Theorems.hex_10.hex_e5.Thm_SingularityLab_Geometry_c2_three_block_profile_restrict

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
namespace SingularityLab.Geometry.SG35Chart
end SingularityLab.Geometry.SG35Chart
namespace SingularityLab.Geometry.SG35Spec
end SingularityLab.Geometry.SG35Spec
namespace SingularityLab.Geometry.SG36Spec
end SingularityLab.Geometry.SG36Spec
namespace SingularityLab.Geometry.SG37Spec
end SingularityLab.Geometry.SG37Spec
namespace SingularityLab.Geometry.SG38Spec
end SingularityLab.Geometry.SG38Spec
namespace SingularityLab.Geometry.SG39Spec
end SingularityLab.Geometry.SG39Spec
namespace SingularityLab.Geometry.SG40Spec
end SingularityLab.Geometry.SG40Spec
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
namespace SingularityLab.Geometry.SG40Spec.GluedData
end SingularityLab.Geometry.SG40Spec.GluedData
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













































end SG32Spec

end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology



private theorem c2ClampedNode_eq {N : ℕ} (j : Fin (N + 1)) : c2ClampedNode N j.val = j := by
  apply Fin.ext
  exact min_eq_left (Nat.le_of_lt_succ j.isLt)







private theorem c2ThreeBlockTime_zero {N₁ N₂ : ℕ} (u : Fin (N₁ + 1) → ℝ)
    (v : Fin (N₂ + 1) → ℝ) : c2ThreeBlockTime u v 0 = 0 := by
  simp [c2ThreeBlockTime]

private theorem c2ThreeBlockTime_first_node {N₁ N₂ : ℕ} (u : Fin (N₁ + 1) → ℝ)
    (v : Fin (N₂ + 1) → ℝ) (j : Fin (N₁ + 1)) :
    c2ThreeBlockTime u v (j.val + 1) = u j := by
  have hne : j.val + 1 ≠ 0 := by omega
  have hle : j.val + 1 ≤ N₁ + 1 := by omega
  have hsub : j.val + 1 - 1 = j.val := by omega
  simp only [c2ThreeBlockTime, if_neg hne, if_pos hle, hsub, c2ClampedNode_eq]

private theorem c2ThreeBlockTime_second_node {N₁ N₂ : ℕ} (u : Fin (N₁ + 1) → ℝ)
    (v : Fin (N₂ + 1) → ℝ) (hjoin : u (Fin.last N₁) = v 0)
    (j : Fin (N₂ + 1)) :
    c2ThreeBlockTime u v (N₁ + 1 + j.val) = v j := by
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    simpa only [Fin.val_zero, Nat.add_zero, Fin.val_last] using
      (c2ThreeBlockTime_first_node u v (Fin.last N₁)).trans hjoin
  · have hne : N₁ + 1 + j.val ≠ 0 := by omega
    have hgt : ¬ N₁ + 1 + j.val ≤ N₁ + 1 := by omega
    have hsub : N₁ + 1 + j.val - (N₁ + 1) = j.val := by omega
    simp only [c2ThreeBlockTime, if_neg hne, if_neg hgt, hsub, c2ClampedNode_eq]





private theorem c2ThreeBlockTime_endpoints {N₁ N₂ : ℕ} (u : Fin (N₁ + 1) → ℝ)
    (v : Fin (N₂ + 1) → ℝ) {τ t₁ b : ℝ}
    (hu0 : u 0 = τ) (hu1 : u (Fin.last N₁) = t₁)
    (hv0 : v 0 = t₁) (hv1 : v (Fin.last N₂) = b) :
    c2ThreeBlockTime u v 0 = 0 ∧ c2ThreeBlockTime u v 1 = τ ∧
      c2ThreeBlockTime u v (N₁ + 1) = t₁ ∧
      c2ThreeBlockTime u v (N₁ + 1 + N₂) = b := by
  have hj : u (Fin.last N₁) = v 0 := hu1.trans hv0.symm
  exact ⟨c2ThreeBlockTime_zero u v, (c2ThreeBlockTime_first_node u v 0).trans hu0,
    (c2ThreeBlockTime_first_node u v (Fin.last N₁)).trans hu1,
    (c2ThreeBlockTime_second_node u v hj (Fin.last N₂)).trans hv1⟩



variable {E : Type*} [NormedAddCommGroup E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]





end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

namespace SingularityLab.Geometry

open Set Filter Topology MeasureTheory
open SG32Spec SG34Spec SG35Spec SG38Spec SG39Spec SG40Spec LorentzSpacetimeC2

private theorem c2_nat_strict_grid_bounds {N : ℕ} {T : ℕ → ℝ}
    (hstep : ∀ i < N, T i < T (i + 1)) :
    ∀ i ≤ N, T 0 ≤ T i ∧ T i ≤ T N := by
  let t : Fin (N + 1) → ℝ := fun i => T i.val
  have ht : StrictMono t := Fin.strictMono_iff_lt_succ.2 (fun i => hstep i.val i.isLt)
  intro i hi
  let j : Fin (N + 1) := ⟨i, by omega⟩
  exact ⟨ht.monotone (show (0 : Fin (N + 1)) ≤ j from bot_le), ht.monotone (Fin.le_last j)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]



/-- Genuine SG39 negative-index data construct the global ν and ALL cell-local scalar
inputs needed by head/radial constructors, on the actual flattened strict grid. -/
private theorem c2_surface_three_block_primitive (S : LorentzSpacetimeC2 E X)
    {d N₁ N₂ : ℕ} (σ : (Fin d → ℝ) → X) (ell : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ)
    (hσ : IsNullNormalSurfaceAt S σ ell u₀)
    (V₁ V₂ : ℝ → E) (τ t₁ b : ℝ)
    (hV₁ : C1Along (normalGeo S σ ell u₀) V₁ (normalDom S σ ell u₀))
    (hV₂ : C1Along (normalGeo S σ ell u₀) V₂ (normalDom S σ ell u₀))
    (hτ : 0 < τ) (hτt : τ < t₁) (hbt : t₁ < b) (hbD : b ∈ normalDom S σ ell u₀)
    (hV0 : V₁ 0 = surfTan σ u₀ w) (hV12 : V₁ t₁ = V₂ t₁) (hV2b : V₂ b = 0)
    (hsrc : ∀ t ∈ Icc 0 τ, normalGeo S σ ell u₀ t ∈ (chartAt E (σ u₀)).source)
    (hSI : surfaceIndex S σ ell u₀ w V₁ V₂ t₁ b < 0)
    (u : Fin (N₁ + 1) → ℝ) (v : Fin (N₂ + 1) → ℝ)
    (hu : StrictMono u) (hv : StrictMono v)
    (hu0 : u 0 = τ) (hu1 : u (Fin.last N₁) = t₁)
    (hv0 : v 0 = t₁) (hv1 : v (Fin.last N₂) = b) :
    let Q := famSecond S (surfFam S σ ell u₀ w V₁ V₂ τ t₁)
    let avg := 2 * surfaceIndex S σ ell u₀ w V₁ V₂ t₁ b / b
    let T := c2ThreeBlockTime u v
    let R := c2ThreeBlockRaw (fun s t => headVar S σ ell u₀ w V₁ τ s t)
      (radialFam S (normalGeo S σ ell u₀) V₁) (radialFam S (normalGeo S σ ell u₀) V₂) N₁
    ∃ ν : ℝ → ℝ, avg < 0 ∧ ν 0 = 0 ∧ ν b = 0 ∧ ContinuousOn ν (Icc 0 b) ∧
      (∀ t : ℝ, ν t = 1 / 4 * ∫ x in (0 : ℝ)..t, (Q x - avg)) ∧
      ∀ i < N₁ + 1 + N₂,
        (∀ t ∈ Ioo (T i) (T (i + 1)), Q t = famSecond S (R i) t) ∧
        ∀ t ∈ Icc (T i) (T (i + 1)),
          ν t = ν (T i) + 1 / 4 * ∫ x in (T i)..t, (Q x - avg) := by
  obtain ⟨-, hQH, hQ₁, hQ₂, ν, hνformula, havg, hν0, hνb, hνc, hνsub⟩ :=
    c2_surface_negative_coefficient_primitive S σ ell u₀ w hσ V₁ V₂ τ t₁ b
      hV₁ hV₂ hτ hτt hbt hbD hV0 hV12 hV2b hsrc hSI
  refine ⟨ν, havg, hν0, hνb, hνc, hνformula, ?_⟩
  exact c2_three_block_profile_restrict S
    (fun s t => headVar S σ ell u₀ w V₁ τ s t)
    (radialFam S (normalGeo S σ ell u₀) V₁) (radialFam S (normalGeo S σ ell u₀) V₂)
    u v hu hv hτ hu0 hu1 hv0 hv1 hQH hQ₁ hQ₂ hνsub

end SingularityLab.Geometry

end

section




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace SingularityLab.Geometry

open Set Filter Topology MeasureTheory
open SG32Spec SG34Spec SG35Spec SG38Spec SG39Spec SG40Spec LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- Convert the derived actual chart phase bound back to actual family density. -/
private theorem c2_famDensity_le_of_actual_chart_phase (S : LorentzSpacetimeC2 E X)
    {C : ℝ → ℝ → X} {s t q : ℝ} {v : E} {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (hsrc : C s t ∈ e.source)
    (hc : ContinuousAt (C s) t) (hd : HasDerivAt (fun r => e (C s r)) v t)
    (hq : (S.metric e he).g (e (C s t)) v v ≤ q) : famDensity S C s t ≤ q := by
  have hdiff := curveDiffAt_of_chart hc he hsrc hd.differentiableAt
  show S.gA (C s) (vel (C s)) (vel (C s)) t ≤ q
  rw [S.gA_vel_chart hdiff he hsrc, hd.deriv]
  exact hq

/-- ONE actual global primitive simultaneously constructs all canonical cell families.
The coefficient/profile facts for each cell are derived from SG39 and actual grid positions.
All quantitative source/C⁰/C¹/density facts are produced by the proved cell constructors. -/
private theorem __p2m_sourceProof_405fa39853299aac (S : LorentzSpacetimeC2 E X)
    {d k N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (σ : (Fin d → ℝ) → X) (ell : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ)
    (hσ : IsNullNormalSurfaceAt S σ ell u₀)
    {n : ℝ → E} {screen : Fin k → ℝ → E}
    (F : S.IsNullFrameAlong (normalGeo S σ ell u₀) n screen (normalDom S σ ell u₀))
    (V₁ V₂ : ℝ → E) (τ t₁ b : ℝ)
    (hV₁ : C1Along (normalGeo S σ ell u₀) V₁ (normalDom S σ ell u₀))
    (hV₂ : C1Along (normalGeo S σ ell u₀) V₂ (normalDom S σ ell u₀))
    (hs₁ : ∀ t ∈ normalDom S σ ell u₀, S.gA (normalGeo S σ ell u₀) V₁ (vel (normalGeo S σ ell u₀)) t = 0)
    (hs₂ : ∀ t ∈ normalDom S σ ell u₀, S.gA (normalGeo S σ ell u₀) V₂ (vel (normalGeo S σ ell u₀)) t = 0)
    (hτ : 0 < τ) (hτt : τ < t₁) (hbt : t₁ < b) (hbD : b ∈ normalDom S σ ell u₀)
    (hV0 : V₁ 0 = surfTan σ u₀ w) (hV12 : V₁ t₁ = V₂ t₁) (hV2b : V₂ b = 0)
    (hsrc₀ : ∀ t ∈ Icc 0 τ, normalGeo S σ ell u₀ t ∈ (chartAt E (σ u₀)).source)
    (hSI : surfaceIndex S σ ell u₀ w V₁ V₂ t₁ b < 0)
    (u : Fin (N₁ + 1) → ℝ) (v : Fin (N₂ + 1) → ℝ) (hu : StrictMono u) (hv : StrictMono v)
    (hu0 : u 0 = τ) (hu1 : u (Fin.last N₁) = t₁) (hv0 : v 0 = t₁) (hv1 : v (Fin.last N₂) = b)
    (e₁ : Fin N₁ → OpenPartialHomeomorph X E) (e₂ : Fin N₂ → OpenPartialHomeomorph X E)
    (hsrc₁ : ∀ j : Fin N₁, e₁ j ∈ atlas E X ∧
      ∀ t ∈ Icc (u j.castSucc) (u j.succ), normalGeo S σ ell u₀ t ∈ (e₁ j).source)
    (hsrc₂ : ∀ j : Fin N₂, e₂ j ∈ atlas E X ∧
      ∀ t ∈ Icc (v j.castSucc) (v j.succ), normalGeo S σ ell u₀ t ∈ (e₂ j).source) :
    let γ := normalGeo S σ ell u₀
    let Q := famSecond S (surfFam S σ ell u₀ w V₁ V₂ τ t₁)
    let avg := 2 * surfaceIndex S σ ell u₀ w V₁ V₂ t₁ b / b
    let ν : ℝ → ℝ := fun t => 1 / 4 * ∫ x in (0 : ℝ)..t, (Q x - avg)
    let T := c2ThreeBlockTime u v
    let e := c2ThreeBlockChart hN₁ hN₂ (chartAt E (σ u₀)) e₁ e₂
    let R := c2ThreeBlockRaw (fun s t => headVar S σ ell u₀ w V₁ τ s t)
      (radialFam S γ V₁) (radialFam S γ V₂) N₁
    avg < 0 ∧ ν 0 = 0 ∧ ν b = 0 ∧ ContinuousOn ν (Icc 0 b) ∧
    ∃ (Le : ℕ → ℝ → E) (νe : ℕ → ℝ → ℝ) (ρ : ℕ → ℝ),
      ∀ i < N₁ + 1 + N₂,
        ContDiff ℝ 1 (Le i) ∧ EqOn (Le i) (rep (e i) γ n) (Icc (T i) (T (i + 1))) ∧
        ContDiff ℝ 1 (νe i) ∧ EqOn (νe i) ν (Icc (T i) (T (i + 1))) ∧ 0 < ρ i ∧
        let C : ℝ → ℝ → X := chartCorr (e i) (R i) (νe i) (Le i)
        let velC : ℝ → ℝ → E := fun s t => c2ChartCorrVelocity (e i) (R i) (νe i) (Le i) (s, t)
        (∀ s : ℝ, |s| ≤ ρ i → ∀ t ∈ Icc (T i) (T (i + 1)), C s t ∈ (e i).source) ∧
        ContinuousOn (fun p : ℝ × ℝ => (e i) (C p.1 p.2)) (Icc (-(ρ i)) (ρ i) ×ˢ Icc (T i) (T (i + 1))) ∧
        ContinuousOn (fun p : ℝ × ℝ => velC p.1 p.2) (Icc (-(ρ i)) (ρ i) ×ˢ Icc (T i) (T (i + 1))) ∧
        (∀ t ∈ Icc (T i) (T (i + 1)), (R i) 0 =ᶠ[𝓝 t] γ ∧ C 0 t = γ t ∧
          ContinuousAt (fun p : ℝ × ℝ => C p.1 p.2) (0, t) ∧
          ContinuousAt (fun p : ℝ × ℝ => (e i) (C p.1 p.2)) (0, t) ∧
          ContinuousAt (fun p : ℝ × ℝ => velC p.1 p.2) (0, t)) ∧
        (∀ s : ℝ, |s| < ρ i → ∀ t ∈ Icc (T i) (T (i + 1)),
          HasDerivAt (fun r => (e i) (C s r)) (velC s t) t ∧
          ContDiffAt ℝ 1 (fun r => (e i) (C s r)) t ∧ C1CurveAt (E := E) (C s) t ∧
          famDensity S (fun s t => C s t) s t ≤ -(-avg / 4) * s ^ 2) ∧
        (i = 0 → ∀ s : ℝ, |s| < ρ i → C s 0 = σ (u₀ + s • w)) := by
  let γ := normalGeo S σ ell u₀
  let Q := famSecond S (surfFam S σ ell u₀ w V₁ V₂ τ t₁)
  let avg := 2 * surfaceIndex S σ ell u₀ w V₁ V₂ t₁ b / b
  let ν : ℝ → ℝ := fun t => 1 / 4 * ∫ x in (0 : ℝ)..t, (Q x - avg)
  let T := c2ThreeBlockTime u v
  let e := c2ThreeBlockChart hN₁ hN₂ (chartAt E (σ u₀)) e₁ e₂
  let R := c2ThreeBlockRaw (fun s t => headVar S σ ell u₀ w V₁ τ s t)
    (radialFam S γ V₁) (radialFam S γ V₂) N₁
  let N := N₁ + 1 + N₂
  obtain ⟨ν', havg, hν0, hνb, hνc, hformula, hscalar⟩ :=
    c2_surface_three_block_primitive S σ ell u₀ w hσ V₁ V₂ τ t₁ b
      hV₁ hV₂ hτ hτt hbt hbD hV0 hV12 hV2b hsrc₀ hSI u v hu hv hu0 hu1 hv0 hv1
  have hν' : ν' = ν := funext hformula
  subst ν'
  change ∀ i < N,
    (∀ t ∈ Ioo (T i) (T (i + 1)), Q t = famSecond S (R i) t) ∧
    (∀ t ∈ Icc (T i) (T (i + 1)),
      ν t = ν (T i) + 1 / 4 * ∫ x in (T i)..t, (Q x - avg)) at hscalar
  have hj : u (Fin.last N₁) = v 0 := hu1.trans hv0.symm
  have hend := c2ThreeBlockTime_endpoints u v hu0 hu1 hv0 hv1
  have hstep : ∀ i < N, T i < T (i + 1) :=
    c2ThreeBlockTime_strict_cells u v hu hv hj (by rw [hu0]; exact hτ)
  have hcell := c2ThreeBlockChart_actual_sources (γ := γ) hN₁ hN₂ u v hj
    (chartAt E (σ u₀)) e₁ e₂ (chart_mem_atlas E (σ u₀))
    (by simpa only [hu0] using hsrc₀) hsrc₁ hsrc₂
  obtain ⟨h0D, -, -, -⟩ := normalGeo_spec S (σ := σ) (ℓ := ell) (u₀ := u₀)
  have hfull : Icc 0 b ⊆ normalDom S σ ell u₀ := F.geod.2.1.Icc_subset h0D hbD
  have hI : ∀ i < N, Icc (T i) (T (i + 1)) ⊆ normalDom S σ ell u₀ := by
    intro i hi t ht
    have hlo : 0 ≤ T i := by
      simpa only [T, N, hend.1] using (c2_nat_strict_grid_bounds hstep i hi.le).1
    have hhi : T (i + 1) ≤ b := by
      simpa only [T, N, hend.2.2.2] using (c2_nat_strict_grid_bounds hstep (i + 1) (by omega)).2
    exact hfull ⟨hlo.trans ht.1, ht.2.trans hhi⟩
  let P (i : Fin N) (Li : ℝ → E) (νi : ℝ → ℝ) (ρi : ℝ) : Prop :=
    ContDiff ℝ 1 Li ∧ EqOn Li (rep (e i.val) γ n) (Icc (T i.val) (T (i.val + 1))) ∧
    ContDiff ℝ 1 νi ∧ EqOn νi ν (Icc (T i.val) (T (i.val + 1))) ∧ 0 < ρi ∧
    let C := chartCorr (e i.val) (R i.val) νi Li
    let velC : ℝ → ℝ → E := fun s t => c2ChartCorrVelocity (e i.val) (R i.val) νi Li (s, t)
    (∀ s : ℝ, |s| ≤ ρi → ∀ t ∈ Icc (T i.val) (T (i.val + 1)), C s t ∈ (e i.val).source) ∧
    ContinuousOn (fun p : ℝ × ℝ => (e i.val) (C p.1 p.2)) (Icc (-ρi) ρi ×ˢ Icc (T i.val) (T (i.val + 1))) ∧
    ContinuousOn (fun p : ℝ × ℝ => velC p.1 p.2) (Icc (-ρi) ρi ×ˢ Icc (T i.val) (T (i.val + 1))) ∧
    (∀ t ∈ Icc (T i.val) (T (i.val + 1)), (R i.val) 0 =ᶠ[𝓝 t] γ ∧ C 0 t = γ t ∧
      ContinuousAt (fun p : ℝ × ℝ => C p.1 p.2) (0, t) ∧
      ContinuousAt (fun p : ℝ × ℝ => (e i.val) (C p.1 p.2)) (0, t) ∧
      ContinuousAt (fun p : ℝ × ℝ => velC p.1 p.2) (0, t)) ∧
    (∀ s : ℝ, |s| < ρi → ∀ t ∈ Icc (T i.val) (T (i.val + 1)),
      HasDerivAt (fun r => (e i.val) (C s r)) (velC s t) t ∧
      ContDiffAt ℝ 1 (fun r => (e i.val) (C s r)) t ∧ C1CurveAt (E := E) (C s) t ∧
      famDensity S C s t ≤ -(-avg / 4) * s ^ 2) ∧
    (i.val = 0 → ∀ s : ℝ, |s| < ρi → C s 0 = σ (u₀ + s • w))
  have hex : ∀ i : Fin N, ∃ Li νi ρi, P i Li νi ρi := by
    intro i
    by_cases hi0 : i.val = 0
    · have he0 : e i.val = chartAt E (σ u₀) := by simp [e, c2ThreeBlockChart, hi0]
      have hr0 : R i.val = fun s t => headVar S σ ell u₀ w V₁ τ s t := by
        simp [R, c2ThreeBlockRaw, hi0]
      have ht0 : T i.val = 0 := by rw [hi0]; exact hend.1
      have ht1 : T (i.val + 1) = τ := by rw [hi0]; exact hend.2.1
      have hQH : ∀ t ∈ Ioo 0 τ, Q t = famSecond S (fun s t => headVar S σ ell u₀ w V₁ τ s t) t := by
        simpa only [ht0, ht1, hr0] using (hscalar i.val i.isLt).1
      have hνH : ∀ t ∈ Icc 0 τ, ν t = ν 0 + 1 / 4 * ∫ x in (0 : ℝ)..t, (Q x - avg) := by
        simpa only [ht0, ht1] using (hscalar i.val i.isLt).2
      obtain ⟨Li, νi, ρi, hLi, hLeq, hνi, hνeq, hρi, -, hstart, hsource, hread, hvel, hcentral, hkin⟩ :=
        c2_head_cell_construction S σ ell u₀ w hσ F V₁ V₂ τ t₁ b
          hV₁ hV₂ hτ hτt hbt hbD hV0 hV12 hV2b hsrc₀ hs₁ havg hQH hνH hν0
      refine ⟨Li, νi, ρi, ?_⟩
      dsimp only [P]
      rw [he0, hr0, ht0, ht1]
      refine ⟨hLi, hLeq, hνi, hνeq, hρi, hsource, hread, hvel, hcentral, ?_, fun _ => hstart⟩
      intro s hs t ht
      have hk := hkin s hs t ht
      exact ⟨hk.1, hk.2.1, hk.2.2.1,
        c2_famDensity_le_of_actual_chart_phase S
          (C := chartCorr (chartAt E (σ u₀)) (fun s t => headVar S σ ell u₀ w V₁ τ s t) νi Li)
          (s := s) (t := t) (chart_mem_atlas E (σ u₀))
          (hsource s hs.le t ht) hk.2.2.1.1 hk.1 hk.2.2.2⟩
    · have hradial : ∀ (V : ℝ → E), C1Along γ V (normalDom S σ ell u₀) →
          (∀ t ∈ normalDom S σ ell u₀, S.gA γ V (vel γ) t = 0) →
          R i.val = radialFam S γ V → ∃ Li νi ρi, P i Li νi ρi := by
        intro V hV hsV htag
        have hQrad : ∀ t ∈ Ioo (T i.val) (T (i.val + 1)), Q t = famSecond S (radialFam S γ V) t := by
          simpa only [htag] using (hscalar i.val i.isLt).1
        obtain ⟨Li, νi, ρi, hLi, hLeq, -, hνi, hνeq, hρi, -, hsource, hread, hvel, hcentral, hkin⟩ :=
          c2_radial_cell_construction S F hV hsV (hstep i.val i.isLt) (hI i.val i.isLt)
            (hcell i.val i.isLt).1 (hcell i.val i.isLt).2 havg hQrad (hscalar i.val i.isLt).2
        refine ⟨Li, νi, ρi, ?_⟩
        dsimp only [P]
        rw [htag]
        refine ⟨hLi, hLeq, hνi, hνeq, hρi, hsource, hread, hvel, ?_, ?_, fun hz => (hi0 hz).elim⟩
        · intro t ht
          have hbase : (radialFam S γ V) 0 =ᶠ[𝓝 t] γ := Eventually.of_forall
            (fun r => (S.maxGeo_spec (γ r) (V r) 0).2.1)
          exact ⟨hbase, hcentral t ht⟩
        · intro s hs t ht
          have hk := hkin s hs t ht
          exact ⟨hk.1, hk.2.1, hk.2.2.1,
            c2_famDensity_le_of_actual_chart_phase S
              (C := chartCorr (e i.val) (radialFam S γ V) νi Li) (s := s) (t := t)
              (hcell i.val i.isLt).1
              (hsource s hs.le t ht) hk.2.2.1.1 hk.1 hk.2.2.2⟩
      by_cases hi₁ : i.val ≤ N₁
      · exact hradial V₁ hV₁ hs₁ (by simp only [R, c2ThreeBlockRaw, if_neg hi0, if_pos hi₁])
      · exact hradial V₂ hV₂ hs₂ (by simp only [R, c2ThreeBlockRaw, if_neg hi0, if_neg hi₁])
  classical
  choose Lf νf ρf hPf using hex
  let Le : ℕ → ℝ → E := fun i => if hi : i < N then Lf ⟨i, hi⟩ else fun _ => 0
  let νe : ℕ → ℝ → ℝ := fun i => if hi : i < N then νf ⟨i, hi⟩ else fun _ => 0
  let ρ : ℕ → ℝ := fun i => if hi : i < N then ρf ⟨i, hi⟩ else 0
  refine ⟨havg, hν0, hνb, hνc, Le, νe, ρ, fun i hi => ?_⟩
  have hii : i < N := hi
  change P ⟨i, hii⟩ (Le i) (νe i) (ρ i)
  simpa only [Le, νe, ρ, dif_pos hii] using hPf ⟨i, hii⟩

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.__p2m_sourceProof_405fa39853299aac) := @SingularityLab.Geometry.__p2m_sourceProof_405fa39853299aac
