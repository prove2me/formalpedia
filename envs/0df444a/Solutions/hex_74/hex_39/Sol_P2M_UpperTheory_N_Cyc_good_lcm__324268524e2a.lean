-- Prove2me | solution 1 for P2M_UpperTheory_N_Cyc_good_lcm__324268524e2a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T17:05:56.834548+00:00
-- url     : https://prove2.me/submissions/b29c9057-0005-41aa-82bc-17778ade4dd9

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_5f.hex_4e.Def_Development_AutomorphicArithmetic_ResidueCharacters_FiniteRoots
import Theorems.hex_44.hex_71.Thm_UpperTheory_N_Cyc_map_mem
import Theorems.hex_a3.hex_82.Thm_UpperTheory_N_Cyc_Ks_lcm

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
theorem _root_.solution {N : ℕ} (hN : 0 < N) (h2 : l = 2 → 4 ∣ N) (LL : FinExt l)
    (hLL : ∀ x : Om l, x ^ Nat.lcm l N = 1 → x ∈ LL.1) :
    Good (Kc l (Nat.lcm l N) (lcm_pos hN)) (max 1 (N.factorization l)) LL := by
  refine ⟨le_max_left _ _, fun e => le_max_of_le_right ?_, (Ks_lcm hN).ge, fun τ x => ?_⟩
  · exact ((Fact.out : l.Prime).pow_dvd_iff_le_factorization hN.ne').1 (by rw [e]; exact h2 e)
  · have e2 : τ.liftNormal (Om l) (x : Om l) = τ x := AlgHom.liftNormal_commutes τ (Om l) x
    rw [← e2]
    exact map_mem _ _ hLL _ _ ((Ks_lcm hN).le x.2)
end UpperTheory.N.Cyc
