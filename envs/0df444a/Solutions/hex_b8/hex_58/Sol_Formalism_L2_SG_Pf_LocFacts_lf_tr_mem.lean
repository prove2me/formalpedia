-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocFacts.lf_tr_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:36:50.391363+00:00
-- url     : https://prove2.me/submissions/c2f06b79-831a-4c9a-bcef-80ce33f1daf1

import Mathlib
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_5a.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_RingInverseAlgebraMap
import Definitions.hex_d6.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_TrDual
import Definitions.hex_3f.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_LGSmall
import Definitions.hex_31.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_T2SpaceOfNonarchimedeanLocalField
import Definitions.hex_7c.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_DApprox
import Definitions.hex_e4.hex_52.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocLatSat
import Definitions.hex_fa.hex_96.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocLatEq
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_25.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_DensInertDisplayHolds
import Definitions.hex_be.hex_0d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TrDualLoc
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Theorems.hex_e3.hex_62.Thm_Formalism_L2_SG_Pf_LocFacts_lf_tr_eq
import Theorems.hex_6a.hex_47.Thm_Formalism_L2_SG_Pf_LocFacts_lf_cj_mem
import Theorems.hex_dc.hex_e2.Thm_Formalism_L2_SG_Pf_LocFacts_lf_int_of_alg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.LocFacts
open PI.CntNotIntW
variable {D : D7}
attribute [local instance] LocCP.factRes
variable (p : PlF D)
namespace Formalism.L2.SG.Pf.LocFacts
theorem _root_.solution (y : (D.s.atP p).Ep) (hy : y ∈ (D.s.atP p).O) :
    Algebra.trace (D.s.atP p).Fp (D.s.atP p).Ep y ∈ 𝒪[(D.s.atP p).Fp] := by
  apply lf_int_of_alg
  rw [lf_tr_eq]
  exact add_mem hy (lf_cj_mem p y hy)
end Formalism.L2.SG.Pf.LocFacts
