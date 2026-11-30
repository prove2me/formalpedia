-- Prove2me | solution 1 for UpperTheory.N.Cyc.Ks_lcm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:23:17.573477+00:00
-- url     : https://prove2.me/submissions/b4d744f2-7e49-4378-937f-4b1e07bfe5fc

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_5f.hex_4e.Def_Development_AutomorphicArithmetic_ResidueCharacters_FiniteRoots
import Theorems.hex_9e.hex_58.Thm_UpperTheory_N_Cyc_Ks_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Polynomial
open UpperTheory UpperTheory.N UpperTheory.N.Cyc
variable {l : ℕ} [Fact l.Prime]
namespace UpperTheory.N.Cyc
theorem _root_.solution {N : ℕ} (hN : 0 < N) :
    Ks (Kc l (Nat.lcm l N) (lcm_pos hN)) (max 1 (N.factorization l)) = (Kc l (Nat.lcm l N) (lcm_pos hN)).1 := by
  have hp : l.Prime := Fact.out
  have hf : (Nat.lcm l N).factorization l = max 1 (N.factorization l) := by
    rw [Nat.factorization_lcm hp.ne_zero hN.ne', Finsupp.sup_apply, hp.factorization_self]
  refine Ks_eq (M' := ordCompl[l] (Nat.lcm l N)) _ ?_ (Nat.not_dvd_ordCompl hp (lcm_pos hN).ne')
  rw [← hf, Nat.ordProj_mul_ordCompl_eq_self]
end UpperTheory.N.Cyc
