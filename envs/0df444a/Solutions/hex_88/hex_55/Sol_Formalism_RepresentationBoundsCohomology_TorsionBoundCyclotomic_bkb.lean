-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.bkb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T22:56:33.324748+00:00
-- url     : https://prove2.me/submissions/7161fd2c-c953-4992-af50-d12bf33e039c

import Definitions.hex_f7.hex_d4.Def_Formalism_WachLatticeTwists_HodgeTateChains_AdicPerturbationFixedFreeAndCoboundary
import Definitions.hex_0f.hex_45.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_TwistKill
import Definitions.hex_ea.hex_af.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_Complete
import Definitions.hex_8a.hex_84.Def_Formalism_WachLatticeTwists_TorsionLengthCounts_SubmoduleLengthBoundStatement
import Definitions.hex_63.hex_71.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_UnitCongruenceGivesPerturbation
import Theorems.hex_2e.hex_cb.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_bkSubspace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : StatBKb := by
  intro O _ _ hO HT HD' HV HV' _ _ _ _ _ _ _ _ _ _ _ _ jT pr pair pT Hf Hf' hann hcomp a
  rw [← bkSubspace O (FractionRing O) hO HV HV' pair Hf Hf' hann (jT a)]
  refine forall₂_congr fun b _ => ?_
  rw [hcomp, Submodule.Quotient.mk_eq_zero, Submodule.mem_one]
  rfl
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
