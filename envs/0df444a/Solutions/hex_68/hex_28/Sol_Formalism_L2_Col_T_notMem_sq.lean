-- Prove2me | solution 1 for Formalism.L2.Col.T_notMem_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T07:01:32.865159+00:00
-- url     : https://prove2.me/submissions/23d55eb4-ce5a-46a7-b1a3-4f2cafa48109

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_d1.hex_e4.Thm_Formalism_L2_Col_decoFin_mem_of_mem_divs
import Theorems.hex_7a.hex_1a.Thm_Formalism_L2_Col_conj_piT_notMem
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
theorem _root_.solution (hPr : Pr.Ok) (u : Pr.Word) (P : Pr.vT u)
    (h : Pr.piT u ∉ P.1.asIdeal ^ 2) : (Pr.T u : 𝓞 X.E) ∉ P.1.asIdeal ^ 2 := by
  intro hT
  apply h
  have hpi : Pr.piT u ∈ P.1.asIdeal := decoFin_mem_of_mem_divs P.2
  have hc := conj_piT_notMem hPr u P
  obtain ⟨t, p, hp, htp⟩ := P.1.isMaximal.exists_inv hc
  have htp' : t * X.conjO (Pr.piT u) + p = 1 := htp
  have e : Pr.piT u = t * (Pr.T u : 𝓞 X.E) + p * Pr.piT u := by
    rw [← hPr.piT_norm u]
    linear_combination (-Pr.piT u) * htp'
  rw [e]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ hT) ?_
  rw [sq]
  exact Ideal.mul_mem_mul hp hpi
end Formalism.L2.Col
