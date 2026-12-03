-- Prove2me | solution 1 for Formalism.L2.Col.conj_piT_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T06:59:49.342883+00:00
-- url     : https://prove2.me/submissions/9180025b-c9d3-46dc-a89b-7e577892ef7a

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_d1.hex_e4.Thm_Formalism_L2_Col_decoFin_mem_of_mem_divs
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
theorem _root_.solution (hPr : Pr.Ok) (u : Pr.Word) (P : Pr.vT u) :
    cO X.E (Pr.piT u) ∉ P.1.asIdeal := by
  intro h
  obtain ⟨a, b, hab⟩ := hPr.piT_cop u
  have h1 : Pr.piT u ∈ P.1.asIdeal := decoFin_mem_of_mem_divs P.2
  apply P.1.isPrime.ne_top
  rw [Ideal.eq_top_iff_one, ← hab]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h)
end Formalism.L2.Col
