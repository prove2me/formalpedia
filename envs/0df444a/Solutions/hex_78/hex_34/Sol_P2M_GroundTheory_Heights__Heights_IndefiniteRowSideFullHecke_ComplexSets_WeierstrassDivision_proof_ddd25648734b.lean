-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_WeierstrassDivision_proof_ddd25648734b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T03:31:23.157386+00:00
-- url     : https://prove2.me/submissions/02203bfd-9e3f-4024-84fa-e20583659eb7

import Mathlib
import Definitions.hex_4b.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StGermWeierstrassDivision
import Definitions.hex_9a.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StGermWeierstrassPreparation
import Definitions.hex_0b.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StWeierstrassPolynomialDivision
import Definitions.hex_1c.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PGermWeierstrassDivision

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
open Topology Filter
noncomputable section
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
namespace WeierstrassDivision
theorem _root_.solution (hP : WeierstrassPreparation.Statement)
    (hD : WeierstrassPolynomialDivision.Statement) : WeierstrassDivision.Statement := by
  intro σ _ d f g hf hg hord
  obtain ⟨e, c, he, he0, hc, hc0, hfe⟩ := hP σ d f hf hord
  obtain ⟨q, a, hq, ha, hgq⟩ := hD σ d c g hc hc0 hg
  refine ⟨fun x => q x / e x, a, hq.div he he0, ha, ?_⟩
  filter_upwards [hfe, hgq, he.continuousAt.eventually_ne he0] with x hfx hgx hex
  rw [hgx, hfx, div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ hex]
end WeierstrassDivision
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
