-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.jacobi_neg_of_one_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:10:24.734548+00:00
-- url     : https://prove2.me/submissions/50298307-29b9-4221-b6dd-4d6acfc34320

import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_2c.hex_2c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleNewtypesIdempotentZero
import Definitions.hex_64.hex_62.Def_Formalism_SharpRestriction_InertJacobiLevels_GenSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField
namespace Formalism.MainNotions.Inhab
theorem _root_.solution {a g : ℕ} (ha : Odd a) (h4 : g % 4 = 1) (hg : g ≡ 1 [MOD a]) :
    jacobiSym (-(a : ℤ)) g = 1 := by
  have hodd : Odd g := Nat.odd_iff.2 (by omega)
  have h1 : jacobiSym (g : ℤ) a = 1 := by
    have : (g : ℤ) % a = 1 % a := by
      have h2 : g % a = 1 % a := hg
      have h3 : ((g % a : ℕ) : ℤ) = ((1 % a : ℕ) : ℤ) := by rw [h2]
      push_cast at h3
      exact h3
    rw [jacobiSym.mod_left' this, jacobiSym.one_left]
  rw [jacobiSym.neg _ hodd, ZMod.χ₄_nat_one_mod_four h4, one_mul,
    ← jacobiSym.quadratic_reciprocity_one_mod_four h4 ha, h1]
end Formalism.MainNotions.Inhab
