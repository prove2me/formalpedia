-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BesselExpansion.weighted_uniform_rotated_of_expansion_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:18:21.578579+00:00
-- url     : https://prove2.me/submissions/80c46f1b-2253-49e4-9b36-77d04d83f832

import Definitions.hex_65.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_UniformTheoremBOfLocalFrame
import Definitions.hex_05.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_TopLevelBesselOfHypothesis
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_fa.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_TBBTie
import Theorems.hex_57.hex_56.Thm_Formalism_L2_SG_Pf_BesselExpansion_theoremBLocal_of_energy
import Theorems.hex_c2.hex_0c.Thm_Formalism_L2_SG_Pf_BesselExpansion_uniformTheoremB_of_local_frame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BesselExpansion
open MeasureTheory Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.BesselShellMomentBounds Formalism.MainNotions.BigCellDensity
open scoped InnerProductSpace
namespace Formalism.L2.SG.Pf.BesselExpansion
theorem _root_.solution (hNS : NScale1) (hE : EnergyTie) (h : TheoremBLocalExpansion) : Formalism.MainNotions.RotatedPoints.WeightedBoundRotatedUniform := uniformTheoremB_of_local_frame (theoremBLocal_of_energy hNS hE h)
end Formalism.L2.SG.Pf.BesselExpansion
