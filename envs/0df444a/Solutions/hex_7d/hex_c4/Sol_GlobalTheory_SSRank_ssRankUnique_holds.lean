-- Prove2me | solution 1 for GlobalTheory.SSRank.ssRankUnique_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:30:30.235223+00:00
-- url     : https://prove2.me/submissions/86ff645c-2352-4550-8e20-997b33b7582a

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleConstituentRanksUniqueOfCharpoly
import Theorems.hex_7c.hex_42.Thm_GlobalTheory_SSRank_main
import Theorems.hex_d0.hex_fd.Thm_GlobalTheory_SSRank_cpL_liftL
import Theorems.hex_01.hex_8c.Thm_GlobalTheory_SSRank_fst_liftL
import Theorems.hex_c9.hex_bc.Thm_GlobalTheory_SSRank_irr_liftL
import Theorems.hex_36.hex_1c.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SSRank
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial
attribute [instance] FRep.acg FRep.mod FRep.fd
namespace GlobalTheory.SSRank
theorem _root_.solution : GlobalTheory.StringRepresentationDecomposition.SSRankUnique := by
  intro k _ Γ _ L L' hL hL' h
  have hP := main (liftL L) (liftL L') (irr_liftL L hL) (irr_liftL L' hL') (fun g => by
    rw [cpL_liftL, cpL_liftL]
    exact congrArg _ (h g))
  rw [fst_liftL, fst_liftL] at hP
  exact Multiset.coe_eq_coe.2 hP
end GlobalTheory.SSRank
