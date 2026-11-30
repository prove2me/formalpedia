-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.posOf_even
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:13:58.975084+00:00
-- url     : https://prove2.me/submissions/a9c6d519-d469-4b37-9fd7-7db3499e06c0

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
import Theorems.hex_c8.hex_8d.Thm_Formalism_MainNotions_SelectionLemmas_Pf_posOf_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution {n' : ℕ} [NeZero n'] (he : Even n') (x : ℤ) : Even (posOf n' x).val ↔ Even x := by
  have hv := posOf_val n' x
  obtain ⟨k, hk⟩ := he
  have hn : (n' : ℤ) = k + k := by exact_mod_cast hk
  rw [hn] at hv
  have h2 : x % ((k : ℤ) + k) % 2 = x % 2 := Int.emod_emod_of_dvd x ⟨(k : ℤ), by ring⟩
  rw [Nat.even_iff, Int.even_iff]
  generalize x % ((k : ℤ) + k) = y at *
  generalize (posOf n' x).val = v at *
  omega
end Formalism.MainNotions.SelectionLemmas.Pf
