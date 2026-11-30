-- Prove2me | solution 1 for GroundTheory.ProfCoh.eulerChar_res_eq_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:43:15.173976+00:00
-- url     : https://prove2.me/submissions/2f61bec8-a118-4c3b-8d29-18cbb5020acf

import Mathlib
import Definitions.hex_68.hex_eb.Def_GroundTheory_ProfiniteCohomology_EulerChar
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_d8.hex_61.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_MainCoind
import Theorems.hex_58.hex_83.Thm_GroundTheory_ProfCoh_eulerChar_coind_res_eq_pow
import Theorems.hex_a5.hex_7f.Thm_GroundTheory_ProfCoh_eulerChar_res_eq_eulerChar_coind


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G]
namespace GroundTheory.ProfCoh
theorem _root_.solution {P : ℕ → Prop} (hPdvd : ∀ m n, m ∣ n → P n → P m)
    (hPmul : ∀ m n, P m → P n → P (m * n)) (hG : HasFiniteCohomology k G P) (H : OpenSubgroup G)
    [(H : Subgroup G).Normal] [IsCyclic (G ⧸ (H : Subgroup G))] {p a : ℕ} [Fact p.Prime]
    (hcard : Nat.card (G ⧸ (H : Subgroup G)) = p ^ a) (M : Rep.{u} k G) [IsDiscreteRep M]
    [Finite M] (hM : P (Nat.card M)) (hpM : ∀ m : M, p • m = 0) :
    eulerChar (Rep.res (H : Subgroup G).subtype M) = eulerChar M ^ (p ^ a) := by
  rw [eulerChar_res_eq_eulerChar_coind H M]
  exact eulerChar_coind_res_eq_pow hPdvd hPmul hG H hcard M hM hpM
end GroundTheory.ProfCoh
