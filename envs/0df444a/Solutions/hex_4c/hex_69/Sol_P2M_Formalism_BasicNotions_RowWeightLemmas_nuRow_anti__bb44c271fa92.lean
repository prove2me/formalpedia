-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_RowWeightLemmas_nuRow_anti__bb44c271fa92
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:47:54.088197+00:00
-- url     : https://prove2.me/submissions/b809f4fa-e6d6-4e18-b1b8-75c664ed267c

import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Theorems.hex_53.hex_21.Thm_Formalism_BasicNotions_RowWeightLemmas_nuRow_anti

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.RowWeightLemmas
namespace Formalism.BasicNotions.RowWeightLemmas
theorem _root_.solution (D : D7) (u : D.what₂.Word) (i : ℕ) (hi : i < D.R.m) (τ : D.what₂.Tau) (r r' : ℕ) (h : r' ≤ r)
    (hr : r < D.R.N i) : DV.nuRow D u (i + 1) τ r ≤ DV.nuRow D u (i + 1) τ r' := by
  induction r, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact le_trans (nuRow_anti D u i hi τ n hr) (ih (by omega))
end Formalism.BasicNotions.RowWeightLemmas
