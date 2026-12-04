-- Prove2me | solution 1 for Formalism.L2.Col.Primes.Ok.T_modEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:01:02.332845+00:00
-- url     : https://prove2.me/submissions/db2232f7-dbdc-4a2d-a471-6ee3d1658f9a

import Mathlib
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_5d.hex_09.Def_Formalism_LocalToGlobal_Columns_RamifiedOperatorsNonvacuous
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Theorems.hex_ab.hex_78.Thm_Formalism_L2_Col_Primes_natCast_dvd_intCast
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
theorem _root_.solution (hPr : Pr.Ok) (u : Pr.Word) : Pr.T u ≡ 1 [MOD Pr.cond * (Pr.g 0 * Pr.g 1) ^ 2] := by
  obtain ⟨y, hy⟩ := hPr.piT_cong u
  have h1 : Pr.piT u = 1 + ((Pr.cond * (Pr.g 0 * Pr.g 1) ^ 2 : ℕ) : 𝓞 X.E) * y := by
    rw [← hy]
    ring
  have h2 : X.conjO (Pr.piT u) = 1 + ((Pr.cond * (Pr.g 0 * Pr.g 1) ^ 2 : ℕ) : 𝓞 X.E) * X.conjO y := by
    rw [h1, map_add, map_one, map_mul, map_natCast]
  have h3 : ((Pr.cond * (Pr.g 0 * Pr.g 1) ^ 2 : ℕ) : 𝓞 X.E) ∣ ((((Pr.T u : ℕ) : ℤ) - 1 : ℤ) : 𝓞 X.E) := by
    refine ⟨y + X.conjO y + ((Pr.cond * (Pr.g 0 * Pr.g 1) ^ 2 : ℕ) : 𝓞 X.E) * (y * X.conjO y), ?_⟩
    rw [Int.cast_sub, Int.cast_one, Int.cast_natCast, ← hPr.piT_norm u, h2]
    nth_rewrite 1 [h1]
    ring
  have h4 := Primes.natCast_dvd_intCast h3
  exact (Nat.modEq_iff_dvd.2 h4).symm
end Primes.Ok
end Formalism.L2.Col
