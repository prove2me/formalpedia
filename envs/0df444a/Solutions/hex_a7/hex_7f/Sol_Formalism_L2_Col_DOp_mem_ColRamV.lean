-- Prove2me | solution 1 for Formalism.L2.Col.DOp_mem_ColRamV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:07:21.215248+00:00
-- url     : https://prove2.me/submissions/5f91bee1-a17d-414d-9262-f9941d5e6b69

import Mathlib
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Theorems.hex_e3.hex_5e.Thm_Formalism_L2_Col_DaOp_mem_ColRamV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
namespace Formalism.L2.Col
theorem _root_.solution (u : Pr.Word) (j : ℕ) (P : {P // P ∈ Pr.vT u}) {φ : ColV W Ch u j}
    (hφ : φ ∈ ColRamV W Ch u j) : DOp W Ch u j P φ ∈ ColRamV W Ch u j :=
  DaOp_mem_ColRamV W Ch u j P 1 hφ
end Formalism.L2.Col
