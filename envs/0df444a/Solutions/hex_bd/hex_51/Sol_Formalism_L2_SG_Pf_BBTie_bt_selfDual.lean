-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BBTie.bt_selfDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T17:04:38.58643+00:00
-- url     : https://prove2.me/submissions/1e6dd7ad-e428-4584-9130-d07fec69585a

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Theorems.hex_2f.hex_41.Thm_Formalism_L2_SG_Pf_BBTie_latP_span
import Theorems.hex_ab.hex_42.Thm_Formalism_L2_SG_Pf_BBTie_bt_spanEp_spanE
import Theorems.hex_9d.hex_ee.Thm_Formalism_L2_SG_Pf_BBTie_bt_spanEp_spanO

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
variable (D : D7)
variable {D}
open Formalism.L2.SG.Pf.BBTie
variable (Z : LocDat D)
namespace Formalism.L2.SG.Pf.BBTie
theorem _root_.solution (hDu : LocUnimodC D Z) (p : PlF D) (Λ : Submodule (𝓞 D.host.E) (VS D).V)
    (hL : Submodule.IsLattice D.host.E Λ) (hU : Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT Λ) :
    (locH Z p).IsSelfDual (lattice₂ D Z.M p Λ) := by
  refine ⟨?_, ?_, hDu p Λ hL hU⟩
  · obtain ⟨s, hs⟩ := hL.fg
    rw [← hs, latP_span]
    exact Submodule.fg_span (s.finite_toSet.image _)
  · rw [lattice₂, bt_spanEp_spanO Z p, ← bt_spanEp_spanE p Λ, hL.span_eq_top, Submodule.top_coe, Set.image_univ]
    exact span_baseChange_eq_top p
end Formalism.L2.SG.Pf.BBTie
