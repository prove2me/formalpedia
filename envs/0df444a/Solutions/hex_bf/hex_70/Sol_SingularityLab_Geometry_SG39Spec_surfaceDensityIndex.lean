-- Prove2me | solution 1 for SingularityLab.Geometry.SG39Spec.surfaceDensityIndex
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:27:51.105656+00:00
-- url     : https://prove2.me/submissions/769a539f-0246-4fd2-8af5-5ad6dcd07232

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
import Definitions.hex_97.hex_fb.Def_SingularityLab_C2Context_Geometry_C2ExampleDefs
import Definitions.hex_45.hex_df.Def_SingularityLab_C2Context_Geometry_C2FlowDefs
import Definitions.hex_27.hex_2c.Def_SingularityLab_C2Context_Geometry_C2Geodesic
import Definitions.hex_b3.hex_bd.Def_SingularityLab_C2Context_Geometry_C2HalfDefs
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric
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
import Definitions.hex_37.hex_fb.Def_SingularityLab_C2ProofContext_Geometry_C2CausalCone
import Definitions.hex_24.hex_62.Def_SingularityLab_C2ProofContext_Geometry_C2CausalDefs
import Definitions.hex_59.hex_97.Def_SingularityLab_C2ProofContext_Geometry_C2CausalMain
import Definitions.hex_61.hex_66.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPW
import Definitions.hex_04.hex_43.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPiece
import Definitions.hex_95.hex_ec.Def_SingularityLab_C2ProofContext_Geometry_C2CausalRadial
import Definitions.hex_68.hex_dd.Def_SingularityLab_C2ProofContext_Geometry_C2CompactProp
import Definitions.hex_cd.hex_67.Def_SingularityLab_C2ProofContext_Geometry_C2ConjDefs
import Definitions.hex_f9.hex_0f.Def_SingularityLab_C2ProofContext_Geometry_C2ConjIndex
import Definitions.hex_9d.hex_23.Def_SingularityLab_C2ProofContext_Geometry_C2ExpDefs
import Definitions.hex_36.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
import Definitions.hex_f4.hex_25.Def_SingularityLab_C2ProofContext_Geometry_C2NullDefs
import Definitions.hex_2c.hex_2c.Def_SingularityLab_C2ProofContext_Geometry_C2RadialDefs
import Definitions.hex_31.hex_eb.Def_SingularityLab_C2ProofContext_Geometry_C2RadialFamily
import Definitions.hex_78.hex_79.Def_SingularityLab_C2ProofContext_Geometry_C2RadialTime
import Definitions.hex_55.hex_14.Def_SingularityLab_C2ProofContext_Geometry_C2Spacetime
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
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_43.hex_1f.Def_SingularityLab_C2ProofContext_MatrixODE_PlateauAverage
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Definitions.hex_3b.hex_8f.Def_SingularityLab_C2ProofContext_MatrixODE_TidalVanish
import Theorems.hex_27.hex_9d.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_IsSpacetimeGeodesic_covDA_vel
import Theorems.hex_97.hex_9b.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_IsSpacetimeGeodesic_parallel_vel
import Theorems.hex_84.hex_16.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_energyProps
import Theorems.hex_fd.hex_92.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_isSpacetimeGeodesic_const
import Theorems.hex_e5.hex_c2.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radialFamilyProps
import Theorems.hex_67.hex_f7.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radialP_zero
import Theorems.hex_96.hex_b2.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radial_readings_continuousAt
import Theorems.hex_47.hex_42.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radial_uniform
import Theorems.hex_59.hex_15.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radial_variation_at
import Theorems.hex_33.hex_eb.Thm_SingularityLab_Geometry_SG35Spec_integral_congr_Ioo_prime
import Theorems.hex_82.hex_8d.Thm_SingularityLab_Geometry_SG39Spec_head_piece
import Theorems.hex_e9.hex_b2.Thm_SingularityLab_Geometry_SG39Spec_radial_cont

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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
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
namespace SingularityLab.Geometry.TwoChart.Carrier.mk
end SingularityLab.Geometry.TwoChart.Carrier.mk

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E)

/-- **Product rule along a curve** (metric compatibility). -/
private theorem hasDerivAt_g_along {γ V W : ℝ → E} {t : ℝ} (hγU : γ t ∈ M.U)
    (hγ : DifferentiableAt ℝ γ t) (hV : DifferentiableAt ℝ V t) (hW : DifferentiableAt ℝ W t) :
    HasDerivAt (fun s => M.g (γ s) (V s) (W s))
      (M.g (γ t) (M.covD γ V t) (W t) + M.g (γ t) (V t) (M.covD γ W t)) t := by
  have hg : HasDerivAt (fun s => M.g (γ s)) (fderiv ℝ M.g (γ t) (deriv γ t)) t :=
    (M.differentiableAt_g hγU).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  have h := (hg.clm_apply hV.hasDerivAt).clm_apply hW.hasDerivAt
  refine h.congr_deriv ?_
  simp only [covD, map_add, _root_.add_apply]
  rw [M.compat hγU]
  ring



variable {M}





variable (M)







variable {M}







variable (M)



end LorentzMetricC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric



end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]











variable [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

























private theorem rep_chartAt {γ : ℝ → X} {V : ℝ → E} {t : ℝ} :
    rep (chartAt E (γ t)) γ V t = V t := by
  simp [rep, trD_self (mem_chart_source E (γ t))]



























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







/-- **Representative independence of the pairing.** -/
private theorem gA_chart {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    S.gA γ V W t = (S.metric e he).g (e (γ t)) (rep e γ V t) (rep e γ W t) :=
  S.g_trD (chart_mem_atlas E (γ t)) he (mem_chart_source E (γ t)) ht (V t) (W t)







/-- The pairing along `γ` near `t`, written in one fixed chart. -/
private theorem gA_eventuallyEq {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (hγ : ContinuousAt γ t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    S.gA γ V W =ᶠ[𝓝 t] fun s => (S.metric e he).g (e (γ s)) (rep e γ V s) (rep e γ W s) := by
  filter_upwards [eventually_mem_source hγ ht] with s hs
  exact S.gA_chart he hs





/-- **Product rule along `γ`**: `(g(V,W))' = g(D_tV,W) + g(V,D_tW)`. -/
private theorem hasDerivAt_gA {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (hγ : CurveDiffAt (E := E) γ t)
    (hV : AlongDiffAt γ V t) (hW : AlongDiffAt γ W t) :
    HasDerivAt (S.gA γ V W) (S.gA γ (S.covDA γ V) W t + S.gA γ V (S.covDA γ W) t) t := by
  have hc : chartAt E (γ t) ∈ atlas E X := chart_mem_atlas E (γ t)
  have htc : γ t ∈ (chartAt E (γ t)).source := mem_chart_source E (γ t)
  have h := (S.metric _ hc).hasDerivAt_g_along (γ := fun s => chartAt E (γ t) (γ s))
    (S.metric_mem_U hc htc) hγ.2 hV hW
  have h' := h.congr_of_eventuallyEq (S.gA_eventuallyEq hγ.1 hc htc)
  rw [rep_chartAt, rep_chartAt] at h'
  exact h'































































end LorentzSpacetimeC2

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

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]



variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)












/-- **Zero initial velocity**: the radial curve is constant for every `s`. -/
private theorem radialVar_of_zero {γ : ℝ → X} {V : ℝ → E} {t : ℝ} (h : V t = 0) (s : ℝ) :
    S.radialVar γ V s t = γ t ∧ s ∈ S.radialDom γ V t := by
  obtain ⟨-, -, -, -, huniq⟩ := S.maxGeo_spec (γ t) (V t) 0
  have hvel : vel (E := E) (fun _ : ℝ => γ t) 0 = V t := by
    rw [h]; simp only [vel]; exact deriv_const _ _
  obtain ⟨hsub, heq⟩ := huniq (fun _ => γ t) univ (S.isSpacetimeGeodesic_const (γ t))
    (mem_univ _) rfl hvel
  exact ⟨(heq (mem_univ s)).symm, hsub (mem_univ s)⟩

end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ}

private theorem radialSlice_zero : S.radialSlice γ V 0 = γ := by
  funext t
  exact (S.maxGeo_spec (γ t) (V t) 0).2.1





variable (S)





/-- **§3 items 4–5** on a common `LocRep` box. -/
private theorem radialJacobiProps (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) (hη : 0 < η)
    (hLR : Icc L R ⊆ I) (hbox : S.RadialBox γ V η L R) :
    SG23Spec.RadialJacobiProps S γ V η L R := by
  refine ⟨fun t ht s hs => ?_, fun t ht => ⟨?_, S.radialP_zero hγ hV hLR hbox hη ht⟩,
    fun e' he' s hs t ht hsrc => (S.radial_variation_at hγ hV hLR hbox hs ht he' hsrc).2,
    fun e' he' p hp hsrc => S.radial_readings_continuousAt hγ hV hη hLR hbox he' hp hsrc⟩
  · exact (S.radial_variation_at hγ hV hLR hbox hs ht (chart_mem_atlas E _)
      (mem_chart_source E _)).1
  · show vel (S.radialSlice γ V 0) t = vel γ t
    rw [radialSlice_zero]

end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ}



variable (S)







end LorentzSpacetimeC2

end SingularityLab.Geometry

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ}









end LorentzSpacetimeC2

/-- **SG-23 §3–§4 main theorem.** -/
private theorem radialSecondVariation : SG23Spec.RadialSecondVariation (E := E) (X := X) := by
  intro S γ I V a b hγ hab habI hV
  obtain ⟨η, L, R, hη, hLa, hbR, hLR, hbox⟩ := S.radial_uniform hγ hV hab habI
  have hE := S.energyProps hγ hV hη hLR hbox hLa hbR hab
  refine ⟨η, L, R, hη, hLa, hbR, Ioo_subset_Icc_self.trans hLR,
    S.radialFamilyProps hγ hV hη hLR hbox, S.radialJacobiProps hγ hV hη hLR hbox, hE,
    fun hVa hVb => ⟨fun s => ⟨(S.radialVar_of_zero hVa s).1, (S.radialVar_of_zero hVb s).1⟩, ?_⟩⟩
  obtain ⟨δ, -, -, -, hftc, -⟩ := hE.2.2.2.2.2.2.2
  rw [hftc]
  simp [LorentzSpacetimeC2.gA, hVa, hVb]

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




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG35Spec

open ContinuousLinearMap Filter Topology Set SG31Spec SG32Spec SG33Spec SG34Spec LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]



/-- The energy density of a curve only depends on the curve near `t`. -/
private theorem gA_vel_congr (S : LorentzSpacetimeC2 E X) {F G : ℝ → X} {t : ℝ} (h : F =ᶠ[𝓝 t] G) :
    S.gA F (vel F) (vel F) t = S.gA G (vel G) (vel G) t := by
  have ht : F t = G t := h.eq_of_nhds
  have hv : vel (E := E) F t = vel G t := by
    simp only [vel]
    rw [ht]
    exact (h.fun_comp (chartAt E (G t))).deriv_eq
  simp only [LorentzSpacetimeC2.gA]
  rw [hv, ht]

variable {d : ℕ} {σ : (Fin d → ℝ) → X} {ℓ : (Fin d → ℝ) → E} {u₀ : Fin d → ℝ}











end SG35Spec

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG39Spec

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral
open SG31Spec SG32Spec SG33Spec SG34Spec SG35Spec SG36Spec SG38Spec LorentzSpacetimeC2

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]



private theorem coeffs_unique {S : LorentzSpacetimeC2 E X} {c : ℝ → ℝ → X} {t Q₁ Q₂ : ℝ}
    (h : HasFamCoeffs S c t Q₁ Q₂) : famFirst S c t = Q₁ ∧ famSecond S c t = Q₂ := by
  obtain ⟨D₁, h1, h2, h3⟩ := h
  have hev : deriv (fun s => famDensity S c s t) =ᶠ[𝓝 0] D₁ := h1.mono fun s hs => hs.deriv
  exact ⟨by rw [famFirst, hev.eq_of_nhds, h2], by rw [famSecond, hev.deriv_eq, h3.deriv]⟩

private theorem coeffs_congr {S : LorentzSpacetimeC2 E X} {c c' : ℝ → ℝ → X} {t Q₁ Q₂ : ℝ}
    (h : HasFamCoeffs S c t Q₁ Q₂)
    (hc : ∀ᶠ s in 𝓝 (0 : ℝ), famDensity S c' s t = famDensity S c s t) :
    HasFamCoeffs S c' t Q₁ Q₂ := by
  obtain ⟨D₁, h1, h2, h3⟩ := h
  refine ⟨D₁, ?_, h2, h3⟩
  filter_upwards [h1, hc.eventually_nhds] with s hs hcs
  exact hs.congr_of_eventuallyEq hcs















private theorem radialDensityCoeff (S : LorentzSpacetimeC2 E X) : RadialDensityCoeff S := by
  intro γ I V hγ hV t ht
  obtain ⟨ε, hε, hsub⟩ : ∃ ε > 0, Icc (t - ε) (t + ε) ⊆ I := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hγ.1 t ht
    refine ⟨ε / 2, by linarith, fun r hr => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2]
  obtain ⟨η, L, R, hη, hLa, hbR, -, -, -, hE, -⟩ :=
    radialSecondVariation S γ I V (t - ε) (t + ε) hγ (by linarith) hsub hV
  have htLR : t ∈ Ioo L R := ⟨by linarith, by linarith⟩
  obtain ⟨hd, hv, -⟩ := hE
  obtain ⟨hv1, hv2, hv3⟩ := hv t htLR
  refine ⟨hv1, fun s => 2 * SG23Spec.gPU S γ V s t, ?_, hv2, ?_⟩
  · filter_upwards [Ioo_mem_nhds (by linarith : -η < 0) hη] with s hs
    exact (hd t htLR s hs).1
  · have h := (hd t htLR 0 ⟨by linarith, hη⟩).2
    rw [hv3] at h
    exact h

















private theorem hasDerivAt_gAV (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E}
    (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (S.gA γ V (vel γ)) (S.gA γ (S.covDA γ V) (vel γ) t) t := by
  have h := S.hasDerivAt_gA (hγ.curveDiffAt S ht) ((hV t ht).differentiableAt (by norm_num))
    ((hγ.parallel_vel S t ht).1)
  have hz := hγ.covDA_vel S ht
  have h0 : S.gA γ V (S.covDA γ (vel γ)) t = 0 := by
    show (S.met (γ t)).g _ (V t) (S.covDA γ (vel γ) t) = 0
    rw [hz, map_zero]
  rw [h0, add_zero] at h
  exact h

/-- A family agreeing near `t` with the radial family has the radial coefficients. -/
private theorem coeffs_radial_piece (S : LorentzSpacetimeC2 E X) {F : ℝ → ℝ → X} {γ : ℝ → X} {I : Set ℝ}
    {V : ℝ → E} (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) {t : ℝ} (ht : t ∈ I)
    (hF : ∀ s, F s =ᶠ[𝓝 t] fun r => S.radialVar γ V s r) :
    HasFamCoeffs S F t (2 * S.gA γ (S.covDA γ V) (vel γ) t) (2 * S.indexDensity γ V t) :=
  coeffs_congr (radialDensityCoeff S γ I V hγ hV t ht).2
    (Eventually.of_forall fun s => gA_vel_congr S (hF s))







set_option maxHeartbeats 2000000 in
private theorem __p2m_sourceProof_1ab5fde144c3f05b (S : LorentzSpacetimeC2 E X) : SurfaceDensityIndex S := by
  intro d σ ℓ u₀ w hσ V₁ V₂ τ t₁ b hV₁ hV₂ hτ hτt₁ ht₁b hbD hV10 hV1t hV2b hsrc
  set γ := normalGeo S σ ℓ u₀ with hγdef
  set D := normalDom S σ ℓ u₀ with hDdef
  set F := surfFam S σ ℓ u₀ w V₁ V₂ τ t₁ with hFdef
  obtain ⟨h0D, hγ0, hv0, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  have hγ : S.IsSpacetimeGeodesic γ D := hmax.1
  have hIccD : Icc 0 b ⊆ D := hγ.2.1.Icc_subset h0D hbD
  have hτD : τ ∈ D := hIccD ⟨hτ.le, by linarith⟩
  obtain ⟨hd, hdH, hdC, hP0, hPτ, hHead⟩ :=
    head_piece S σ ℓ u₀ w hσ V₁ τ hV₁ hV10 hτ hτD hsrc
  -- the pieces of the glued family
  have hFh : ∀ s, ∀ t ∈ Ioo 0 τ, F s =ᶠ[𝓝 t] fun r => headVar S σ ℓ u₀ w V₁ τ s r :=
    fun s t ht => by
      filter_upwards [Iio_mem_nhds ht.2] with r hr
      show surfStartVar S σ ℓ u₀ w V₁ V₂ τ t₁ s r = _
      rw [surfStartVar, if_pos (Set.mem_Iio.1 hr).le]
  have hF1 : ∀ s, ∀ t ∈ Ioo τ t₁, F s =ᶠ[𝓝 t] fun r => S.radialVar γ V₁ s r := fun s t ht => by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    show surfStartVar S σ ℓ u₀ w V₁ V₂ τ t₁ s r = _
    rw [surfStartVar, if_neg (not_le.2 hr.1), if_pos hr.2.le]
  have hF2 : ∀ s, ∀ t ∈ Ioo t₁ b, F s =ᶠ[𝓝 t] fun r => S.radialVar γ V₂ s r := fun s t ht => by
    filter_upwards [Ioi_mem_nhds ht.1] with r hr
    have hr' : t₁ < r := hr
    show surfStartVar S σ ℓ u₀ w V₁ V₂ τ t₁ s r = _
    rw [surfStartVar, if_neg (not_le.2 (lt_trans hτt₁ hr')), if_neg (not_le.2 hr')]
  have hDh : ∀ t ∈ Ioo 0 τ, t ∈ D := fun t ht => hIccD ⟨ht.1.le, by linarith [ht.2]⟩
  have hD1 : ∀ t ∈ Ioo τ t₁, t ∈ D := fun t ht => hIccD ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hD2 : ∀ t ∈ Ioo t₁ b, t ∈ D := fun t ht => hIccD ⟨by linarith [ht.1], ht.2.le⟩
  have cH : ∀ t ∈ Ioo 0 τ, HasFamCoeffs S F t
      (2 * S.gA γ (S.covDA γ V₁) (vel γ) t) (2 * (S.indexDensity γ V₁ t + hd t)) :=
    fun t ht => coeffs_congr (hHead t ht) (Eventually.of_forall fun s => gA_vel_congr S (hFh s t ht))
  have cR1 : ∀ t ∈ Ioo τ t₁, HasFamCoeffs S F t
      (2 * S.gA γ (S.covDA γ V₁) (vel γ) t) (2 * S.indexDensity γ V₁ t) :=
    fun t ht => coeffs_radial_piece S hγ hV₁ (hD1 t ht) fun s => hF1 s t ht
  have cR2 : ∀ t ∈ Ioo t₁ b, HasFamCoeffs S F t
      (2 * S.gA γ (S.covDA γ V₂) (vel γ) t) (2 * S.indexDensity γ V₂ t) :=
    fun t ht => coeffs_radial_piece S hγ hV₂ (hD2 t ht) fun s => hF2 s t ht
  have hdd : ∀ t ∈ Ioo 0 τ, deriv (headPair S σ ℓ u₀ w V₁ τ) t = hd t :=
    fun t ht => (hdH t (Ioo_subset_Icc_self ht)).deriv
  -- continuity of the coefficient functions on closed pieces
  have cq1 : ∀ t ∈ D, ContinuousAt (S.indexDensity γ V₁) t := fun t ht => (radial_cont S hγ hV₁ ht).1
  have cq2 : ∀ t ∈ D, ContinuousAt (S.indexDensity γ V₂) t := fun t ht => (radial_cont S hγ hV₂ ht).1
  have cp1 : ∀ t ∈ D, ContinuousAt (fun t => S.gA γ (S.covDA γ V₁) (vel γ) t) t :=
    fun t ht => (radial_cont S hγ hV₁ ht).2
  have cp2 : ∀ t ∈ D, ContinuousAt (fun t => S.gA γ (S.covDA γ V₂) (vel γ) t) t :=
    fun t ht => (radial_cont S hγ hV₂ ht).2
  have hsub0 : Icc 0 τ ⊆ D := fun t ht => hIccD ⟨ht.1, by linarith [ht.2]⟩
  have hsub1 : Icc τ t₁ ⊆ D := fun t ht => hIccD ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub2 : Icc t₁ b ⊆ D := fun t ht => hIccD ⟨by linarith [ht.1], ht.2⟩
  have cOn : ∀ {f : ℝ → ℝ} {K : Set ℝ}, K ⊆ D → (∀ t ∈ D, ContinuousAt f t) → ContinuousOn f K :=
    fun hK hf t ht => (hf t (hK ht)).continuousWithinAt
  have gh : ContinuousOn (fun t => 2 * (S.indexDensity γ V₁ t + hd t)) (Icc 0 τ) :=
    continuousOn_const.mul ((cOn hsub0 cq1).add hdC)
  have g1 : ContinuousOn (fun t => 2 * S.indexDensity γ V₁ t) (Icc τ t₁) :=
    continuousOn_const.mul (cOn hsub1 cq1)
  have g2 : ContinuousOn (fun t => 2 * S.indexDensity γ V₂ t) (Icc t₁ b) :=
    continuousOn_const.mul (cOn hsub2 cq2)
  -- `famSecond` / `famFirst` on the pieces
  have qH : ∀ t ∈ Ioo 0 τ, famSecond S F t = 2 * (S.indexDensity γ V₁ t + hd t) :=
    fun t ht => (coeffs_unique (cH t ht)).2
  have q1 : ∀ t ∈ Ioo τ t₁, famSecond S F t = 2 * S.indexDensity γ V₁ t :=
    fun t ht => (coeffs_unique (cR1 t ht)).2
  have q2 : ∀ t ∈ Ioo t₁ b, famSecond S F t = 2 * S.indexDensity γ V₂ t :=
    fun t ht => (coeffs_unique (cR2 t ht)).2
  have pH : ∀ t ∈ Ioo 0 τ, famFirst S F t = 2 * S.gA γ (S.covDA γ V₁) (vel γ) t :=
    fun t ht => (coeffs_unique (cH t ht)).1
  have p1 : ∀ t ∈ Ioo τ t₁, famFirst S F t = 2 * S.gA γ (S.covDA γ V₁) (vel γ) t :=
    fun t ht => (coeffs_unique (cR1 t ht)).1
  have p2 : ∀ t ∈ Ioo t₁ b, famFirst S F t = 2 * S.gA γ (S.covDA γ V₂) (vel γ) t :=
    fun t ht => (coeffs_unique (cR2 t ht)).1
  -- integrals of `famSecond`
  obtain ⟨iH, eH⟩ := SingularityLab.Geometry.SG35Spec.integral_congr_Ioo_prime hτ.le (gh.intervalIntegrable_of_Icc hτ.le) qH
  obtain ⟨i1, e1⟩ := SingularityLab.Geometry.SG35Spec.integral_congr_Ioo_prime hτt₁.le (g1.intervalIntegrable_of_Icc hτt₁.le) q1
  obtain ⟨i2, e2⟩ := SingularityLab.Geometry.SG35Spec.integral_congr_Ioo_prime ht₁b.le (g2.intervalIntegrable_of_Icc ht₁b.le) q2
  have iq0 : IntervalIntegrable (S.indexDensity γ V₁) volume 0 τ :=
    (cOn hsub0 cq1).intervalIntegrable_of_Icc hτ.le
  have iq1 : IntervalIntegrable (S.indexDensity γ V₁) volume τ t₁ :=
    (cOn hsub1 cq1).intervalIntegrable_of_Icc hτt₁.le
  have ihd : IntervalIntegrable hd volume 0 τ := hdC.intervalIntegrable_of_Icc hτ.le
  have hFTC : ∫ t in (0 : ℝ)..τ, hd t = headPair S σ ℓ u₀ w V₁ τ τ - headPair S σ ℓ u₀ w V₁ τ 0 :=
    integral_eq_sub_of_hasDerivAt (fun t ht => hdH t (by rwa [uIcc_of_le hτ.le] at ht)) ihd
  have hχ : chiForm S σ ℓ u₀ w w = -nullSecondFF S σ ℓ u₀ w w := chiForm_eq S hσ w w
  have hH : (∫ t in (0 : ℝ)..τ, famSecond S F t) =
      2 * (S.indexForm γ V₁ 0 τ + chiForm S σ ℓ u₀ w w) := by
    rw [eH, intervalIntegral.integral_const_mul, intervalIntegral.integral_add iq0 ihd, hFTC, hPτ,
      hP0, hχ]
    unfold LorentzSpacetimeC2.indexForm
    ring
  have hR1 : (∫ t in τ..t₁, famSecond S F t) = 2 * S.indexForm γ V₁ τ t₁ := by
    rw [e1, intervalIntegral.integral_const_mul]
    rfl
  have hR2 : (∫ t in t₁..b, famSecond S F t) = 2 * S.indexForm γ V₂ t₁ b := by
    rw [e2, intervalIntegral.integral_const_mul]
    rfl
  have hadd : S.indexForm γ V₁ 0 τ + S.indexForm γ V₁ τ t₁ = S.indexForm γ V₁ 0 t₁ := by
    unfold LorentzSpacetimeC2.indexForm
    exact intervalIntegral.integral_add_adjacent_intervals iq0 iq1
  have iAll : IntervalIntegrable (famSecond S F) volume 0 b := (iH.trans i1).trans i2
  have hAll : (∫ t in (0 : ℝ)..b, famSecond S F t) = 2 * surfaceIndex S σ ℓ u₀ w V₁ V₂ t₁ b := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (iH.trans i1) i2,
      ← intervalIntegral.integral_add_adjacent_intervals iH i1, hH, hR1, hR2]
    simp only [surfaceIndex]
    rw [← hadd]
    ring
  -- integral of `famFirst`
  have gp0 : ContinuousOn (fun t => 2 * S.gA γ (S.covDA γ V₁) (vel γ) t) (Icc 0 τ) :=
    continuousOn_const.mul (cOn hsub0 cp1)
  have gp1 : ContinuousOn (fun t => 2 * S.gA γ (S.covDA γ V₁) (vel γ) t) (Icc τ t₁) :=
    continuousOn_const.mul (cOn hsub1 cp1)
  have gp2 : ContinuousOn (fun t => 2 * S.gA γ (S.covDA γ V₂) (vel γ) t) (Icc t₁ b) :=
    continuousOn_const.mul (cOn hsub2 cp2)
  obtain ⟨-, fH⟩ := SingularityLab.Geometry.SG35Spec.integral_congr_Ioo_prime hτ.le (gp0.intervalIntegrable_of_Icc hτ.le) pH
  obtain ⟨-, f1⟩ := SingularityLab.Geometry.SG35Spec.integral_congr_Ioo_prime hτt₁.le (gp1.intervalIntegrable_of_Icc hτt₁.le) p1
  obtain ⟨-, f2⟩ := SingularityLab.Geometry.SG35Spec.integral_congr_Ioo_prime ht₁b.le (gp2.intervalIntegrable_of_Icc ht₁b.le) p2
  have ftc : ∀ {V : ℝ → E} {a c : ℝ}, C1Along γ V D → a ≤ c → Icc a c ⊆ D →
      ContinuousOn (fun t => S.gA γ (S.covDA γ V) (vel γ) t) (Icc a c) →
      (∫ t in a..c, 2 * S.gA γ (S.covDA γ V) (vel γ) t) =
        2 * (S.gA γ V (vel γ) c - S.gA γ V (vel γ) a) := by
    intro V a c hV hac hsub hcont
    rw [intervalIntegral.integral_const_mul, integral_eq_sub_of_hasDerivAt
      (fun t ht => hasDerivAt_gAV S hγ hV (hsub (by rwa [uIcc_of_le hac] at ht)))
      (hcont.intervalIntegrable_of_Icc hac)]
  have iF0 : IntervalIntegrable (famFirst S F) volume 0 τ :=
    (SingularityLab.Geometry.SG35Spec.integral_congr_Ioo_prime hτ.le (gp0.intervalIntegrable_of_Icc hτ.le) pH).1
  have iF1 : IntervalIntegrable (famFirst S F) volume τ t₁ :=
    (SingularityLab.Geometry.SG35Spec.integral_congr_Ioo_prime hτt₁.le (gp1.intervalIntegrable_of_Icc hτt₁.le) p1).1
  have iF2 : IntervalIntegrable (famFirst S F) volume t₁ b :=
    (SingularityLab.Geometry.SG35Spec.integral_congr_Ioo_prime ht₁b.le (gp2.intervalIntegrable_of_Icc ht₁b.le) p2).1
  have hnorm : S.gA γ V₁ (vel γ) 0 = 0 := by
    have h := (hσ.2.2.2.2.1.self_of_nhds).2 w
    have hγ0' : γ 0 = σ u₀ := hγ0
    show (S.met (γ 0)).g (chartAt E (γ 0) (γ 0)) (V₁ 0) (vel γ 0) = 0
    rw [hv0, hV10, hγ0', (S.met (σ u₀)).symm (S.met_mem_U (σ u₀))]
    exact h
  have hend : S.gA γ V₂ (vel γ) b = 0 := by
    show (S.met (γ b)).g _ (V₂ b) (vel γ b) = 0
    rw [hV2b, map_zero, zero_apply]
  have hjoin : S.gA γ V₁ (vel γ) t₁ = S.gA γ V₂ (vel γ) t₁ := by
    show (S.met (γ t₁)).g _ (V₁ t₁) (vel γ t₁) = (S.met (γ t₁)).g _ (V₂ t₁) (vel γ t₁)
    rw [hV1t]
  have hFirst : (∫ t in (0 : ℝ)..b, famFirst S F t) = 0 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (iF0.trans iF1) iF2,
      ← intervalIntegral.integral_add_adjacent_intervals iF0 iF1, fH, f1, f2,
      ftc hV₁ hτ.le hsub0 (cOn hsub0 cp1), ftc hV₁ hτt₁.le hsub1 (cOn hsub1 cp1),
      ftc hV₂ ht₁b.le hsub2 (cOn hsub2 cp2), hnorm, hend, hjoin]
    ring
  refine ⟨fun t ht => ⟨?_, ?_⟩, cR1, cR2, hP0, hPτ, ?_, ?_, ?_, iAll, hH, hAll, hFirst⟩
  · rw [hdd t ht]; exact hdH t (Ioo_subset_Icc_self ht)
  · rw [hdd t ht]; exact cH t ht
  · exact (gh.mono Ioo_subset_Icc_self).congr fun t ht => qH t ht
  · exact (g1.mono Ioo_subset_Icc_self).congr fun t ht => q1 t ht
  · exact (g2.mono Ioo_subset_Icc_self).congr fun t ht => q2 t ht







end General

end SG39Spec

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.SG39Spec.__p2m_sourceProof_1ab5fde144c3f05b) := @SingularityLab.Geometry.SG39Spec.__p2m_sourceProof_1ab5fde144c3f05b
