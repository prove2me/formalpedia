-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.Princ.top_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:21:50.178579+00:00
-- url     : https://prove2.me/submissions/2b101773-bd33-4619-80f4-e34f29e8eac8

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Theorems.hex_aa.hex_e7.Thm_GlobalTheory_Mem_Col2_Princ_lev_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Matrix
open GlobalTheory.Mem.Col2.Princ
variable (X : Fields) (Pr : Primes X) (R : Ranks) (u : Pr.Word)
namespace GlobalTheory.Mem.Col2.Princ
theorem _root_.solution : (top X Pr R).Ok where
  idx _ P := absurd P.2 (Finset.notMem_empty _)
  root _ P := absurd P.2 (Finset.notMem_empty _)
  levG_top h hh := ⟨1, (map_one _).trans (congrArg Subtype.val (lev_eq_one X Pr ⟨h, hh⟩)).symm⟩
  levQ_last P := absurd P.2 (Finset.notMem_empty _)
  levQ_ini P := absurd P.2 (Finset.notMem_empty _)
  pref_off _ _ h _ e := absurd e h
  pref_top _ _ h := h rfl
end GlobalTheory.Mem.Col2.Princ
