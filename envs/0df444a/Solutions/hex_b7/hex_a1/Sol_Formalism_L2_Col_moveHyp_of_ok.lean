-- Prove2me | solution 1 for Formalism.L2.Col.moveHyp_of_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T07:06:56.96586+00:00
-- url     : https://prove2.me/submissions/616ba92a-facf-4dfa-b733-b3b5a8ad0ea8

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_d1.hex_e4.Thm_Formalism_L2_Col_decoFin_mem_of_mem_divs
import Theorems.hex_7a.hex_1a.Thm_Formalism_L2_Col_conj_piT_notMem
import Theorems.hex_f8.hex_d5.Thm_Formalism_L2_Col_T_mem
import Theorems.hex_c8.hex_27.Thm_Formalism_L2_Col_T_notMem_vGs
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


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
open Formalism.HermitianLatticesTheory
variable {X : Fields} {Pr : Primes X}
namespace Formalism.L2.Col
theorem _root_.solution (hPr : Pr.Ok) (u : Pr.Word) (P : Pr.vT u) : MoveHyp (Pr.vT u) Pr.vGs P := by
  have hpi : Pr.piT u ∈ P.1.asIdeal := decoFin_mem_of_mem_divs P.2
  have hc := conj_piT_notMem hPr u P
  have hTP := T_mem hPr u P
  have hTc : (Pr.T u : 𝓞 X.E) ∈ (conjPrime₂ P.1).asIdeal := by
    rw [mem_conjP, map_natCast]
    exact hTP
  refine ⟨?_, ?_, ?_⟩
  · intro h
    apply hc
    rw [← mem_conjP, h]
    exact hpi
  · intro Q h
    apply hc
    rw [← mem_conjP, ← h]
    exact decoFin_mem_of_mem_divs Q.2
  · intro w
    exact ⟨fun h => T_notMem_vGs hPr u w (by rw [h]; exact hTP),
      fun h => T_notMem_vGs hPr u w (by rw [h]; exact hTc)⟩
end Formalism.L2.Col
