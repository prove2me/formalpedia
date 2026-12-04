-- Prove2me | solution 1 for Formalism.L2.Col.Primes.Ok.two_lt_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:13:31.883325+00:00
-- url     : https://prove2.me/submissions/1894ae09-2314-4afd-9d5a-f621def45322

import Mathlib
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_5d.hex_09.Def_Formalism_LocalToGlobal_Columns_RamifiedOperatorsNonvacuous
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Theorems.hex_a1.hex_cc.Thm_Formalism_L2_Col_Primes_Ok_T_modEq
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm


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
variable {X : Fields} {Pr : Primes X}
namespace Formalism.L2.Col
namespace Primes.Ok
theorem _root_.solution (hPr : Pr.Ok) (u : Pr.Word) : 2 < Pr.T u := by
  by_contra hcon
  have h2 : Pr.T u = 2 := le_antisymm (not_lt.mp hcon) (hPr.T_prime u).two_le
  have h3 := hPr.T_modEq u
  rw [h2] at h3
  have h4 : Pr.cond * (Pr.g 0 * Pr.g 1) ^ 2 ∣ 2 - 1 := (Nat.modEq_iff_dvd' (by norm_num)).1 h3.symm
  have h5 : Pr.g 0 ∣ 1 :=
    dvd_trans (dvd_trans (Dvd.intro _ rfl) (dvd_trans (dvd_pow_self _ (by norm_num)) (Dvd.intro_left _ rfl))) h4
  exact (hPr.g_prime 0).one_lt.ne' (Nat.dvd_one.1 h5)
end Primes.Ok
end Formalism.L2.Col
