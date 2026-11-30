-- Prove2me | solution 1 for GlobalTheory.SqrtUnram.sqrt_neg_prime_mem_Kur
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:35:26.671139+00:00
-- url     : https://prove2.me/submissions/1915038e-cd4f-4974-82f4-2ba3d1e8188a

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_5d.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemKsOfKur
import Definitions.hex_5e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SqrtNegPrimeMemKur
import Theorems.hex_46.hex_8f.Thm_GlobalTheory_MemN_SelfGood_root_mem_Kur
import Theorems.hex_23.hex_7b.Thm_GlobalTheory_MemN_SelfGood_sqrt_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.N
open scoped Pointwise
open GlobalTheory GlobalTheory.SqrtUnram
namespace GlobalTheory.SqrtUnram
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (q : ℕ), q.Prime → q % 4 = 3 → l ≠ q →
    ∀ x : PadicAlgCl l, x ^ 2 = -(q : PadicAlgCl l) → x ∈ Loc.MaximalUnramifiedExtension l := by
  intro l _ q hq h4 hne x hx
  exact GlobalTheory.MemN.SelfGood.sqrt_mem q hq h4 _
    (fun z hz => GlobalTheory.MemN.SelfGood.root_mem_Kur hq.pos
      (fun hd => hne ((Nat.prime_dvd_prime_iff_eq Fact.out hq).1 hd)) hz) x hx
end GlobalTheory.SqrtUnram
