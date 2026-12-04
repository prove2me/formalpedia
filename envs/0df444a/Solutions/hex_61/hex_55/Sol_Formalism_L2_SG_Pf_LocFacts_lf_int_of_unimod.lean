-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocFacts.lf_int_of_unimod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:11:47.288887+00:00
-- url     : https://prove2.me/submissions/42cc1a14-d257-4579-a692-c31970f790fe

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
import Theorems.hex_ef.hex_9d.Thm_Formalism_L2_SG_Pf_LocFacts_lf_hO
import Theorems.hex_a0.hex_ef.Thm_Formalism_L2_SG_Pf_LocFacts_lf_mem_hdual
import Theorems.hex_a2.hex_98.Thm_PI_CntNotIntW_iE_mem_O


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
variable {D : D7}
variable (Z : LocDat D) (p : PlF D)
namespace Formalism.L2.SG.Pf.LocFacts
theorem _root_.solution {Λ : Submodule (𝓞 D.host.E) (VS D).V} (hU : Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT Λ)
    {a b : (VS D).V} (ha : a ∈ Λ) (hb : b ∈ Λ) :
    LocFacts₂ Z.M p (baseChange₂ D p a) (baseChange₂ D p b) ∈ (Z.M p).L.O := by
  rw [baseChangeAt_form Z.M p (Z.hcj p), brS]
  have ha' : a ∈ Formalism.E.hdual (VS D).hT Λ := by
    have : Formalism.HermitianLatticesTheory.dual (VS D).hT Λ = Λ := hU
    rw [← this] at ha
    exact ha
  obtain ⟨o, ho⟩ := Submodule.mem_one.1 ((lf_mem_hdual).1 ha' b hb)
  rw [← ho, lf_hO Z p]
  exact PI.CntNotIntW.iE_mem_O D p o
end Formalism.L2.SG.Pf.LocFacts
