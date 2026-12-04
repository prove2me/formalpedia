-- Prove2me | solution 1 for P2M_period_ring_base_base___u_9061bce56ced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:21:52.399266+00:00
-- url     : https://prove2.me/submissions/4aaf4e59-f234-43c0-a81a-16f82cefe435

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_df.hex_e1.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_BaseThetaVanishing_BaseThZero
import Theorems.hex_c0.hex_14.Thm_P2M_period_ring_base_BaseB__D_alg_5a9aa4f025bd
import Theorems.hex_02.hex_6d.Thm_period_ring_base_BaseB_tQ_alg
import Theorems.hex_3e.hex_9b.Thm_GroundTheory_PAdicHodge_gal_smul_uBdR_eq
import Theorems.hex_87.hex_9b.Thm_GroundTheory_PAdicHodge_untilt_frobeniusEquiv_symm_epsilon_ne_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
open Topology Filter
open BaseB
variable (l : ℕ) [Fact l.Prime]
namespace period_ring_base
theorem _root_.solution : ∀ g : GQ l, σD g (uQ l) = uQ l + qQ l (κ g) * tQ l := by
  intro g
  show σD g (algebraMap (BdRp l) (BdR l) (uBdR l)) = _
  rw [σD_alg, gal_smul_uBdR_eq untilt_epsilon untilt_frobeniusEquiv_symm_epsilon_ne_one (toBot g), map_add,
    map_mul, tQ_alg]
  rfl
end period_ring_base
