-- Prove2me | solution 1 for Formalism.L2.Col.finrank_MramV_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:14:23.646933+00:00
-- url     : https://prove2.me/submissions/72b73609-7956-4619-894b-7e6146e1cea4

import Mathlib
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_5d.hex_09.Def_Formalism_LocalToGlobal_Columns_RamifiedOperatorsNonvacuous
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Theorems.hex_cc.hex_03.Thm_Formalism_L2_Col_exists_finrank_Mf_Mram
import Theorems.hex_15.hex_4c.Thm_Formalism_L2_Col_Fields_Ok_f_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hbig : 2 * X.f * R.k < Pr.g 0 - 1) (u : Pr.Word) :
    finrank X.K (MramV W Ch u) < finrank X.K (MfV W Ch u) := by
  obtain ⟨d0, h0, h1, h2⟩ := exists_finrank_Mf_Mram W Ch hX hPr hbig u
  rw [h1, h2]
  have hT := (hPr.T_prime u).two_le
  exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by omega) hX.f_pos.ne') h0
end Formalism.L2.Col
