-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LatticeLemmas_LocalChange_equiv_52a1f221aaa6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T23:39:27.065938+00:00
-- url     : https://prove2.me/submissions/f10d7a1e-4ab6-4810-b582-7deb7f1fd716

import Mathlib
import Definitions.hex_8c.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_Statements
import Definitions.hex_d9.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLocalChange
import Definitions.hex_ca.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_LatticeOfLocalisationsHyps
import Definitions.hex_12.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_LocalChangeOfVectorSpace
import Theorems.hex_4c.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LatticeLemmas_LocalChange_kleimanNef_field_of_alt_620a843bea6f
import Theorems.hex_dd.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LatticeLemmas_LocalChange_localChange_of_vectorSpace_4e56f6e012c8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LatticeLemmas
open NumberField NumberField.ComplexEmbedding TensorProduct IsDedekindDomain
  GroundTheory.Heights₂.Heights.ComplexAt
universe u v
noncomputable section
set_option linter.unusedSectionVars false
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LatticeLemmas
namespace LocalChange
private theorem p2mOriginalCandidate :
    GroundTheory.Heights₂.Heights.LatticeLemmas.LocalChange.Statement.{u, max u v} ↔
      LocalChange.Statement.{u} :=
  ⟨LocalChange.localChange_of_vectorSpace, LocalChange.kleimanNef_field_of_alt⟩

private def p2mClaim.{p2mu_1, p2mu_2} : Prop := type_of% (@p2mOriginalCandidate.{p2mu_1, p2mu_2})
theorem _root_.solution.{p2mu_1, p2mu_2} : p2mClaim.{p2mu_1, p2mu_2} := @p2mOriginalCandidate.{p2mu_1, p2mu_2}

end LocalChange
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LatticeLemmas
