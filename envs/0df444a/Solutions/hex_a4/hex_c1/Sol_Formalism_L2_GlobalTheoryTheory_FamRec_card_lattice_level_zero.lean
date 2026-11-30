-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.card_lattice_level_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:44:20.840636+00:00
-- url     : https://prove2.me/submissions/5fb17f02-3ae1-479a-9af6-9efb76a83a3e

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution : CardLat0 := by
  intro D u
  have h := (D.fm u).emb_basis 0
  have h1 := finrank_span_eq_card h.1
  rw [h.2, (D.fm u).Fi_zero] at h1
  exact h1.symm
end Formalism.L2.GlobalTheoryTheory.FamRec
