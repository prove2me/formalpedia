-- Prove2me | solution 1 for UpperTheory.Mu.nu_eq_zero_of_not_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T17:10:53.447684+00:00
-- url     : https://prove2.me/submissions/3ec46a60-755a-45d1-84c5-f91538a4f890

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_63.hex_f9.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_NuLe
import Definitions.hex_aa.hex_b0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_NuQDUnit
import Definitions.hex_83.hex_5f.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_SumFactorizationMulLogLe
import Definitions.hex_a1.hex_e1.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_WDvdQS
import Definitions.hex_97.hex_c9.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_SplitNotDvd
import Definitions.hex_66.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_NuRecord
import Theorems.hex_19.hex_69.Thm_UpperTheory_Mu_tr_odd
import Theorems.hex_3d.hex_9b.Thm_UpperTheory_Mu_nu_eq_zero_of_qd
import Theorems.hex_25.hex_fb.Thm_UpperTheory_Mu_nuLe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions KStar.Tree
open UpperTheory UpperTheory.Mu
variable {R : Ranks} (H : Host R)
variable (Ω : Type) [Field Ω] [Algebra H.E Ω] [IsAlgClosure H.E Ω]
namespace UpperTheory.Mu
theorem _root_.solution (l : ℕ) [Fact l.Prime] (h : ¬ l ∣ H.QS) : nuOf l (cyc l H.E Ω) (R.t * R.r) = 0 := by
  by_cases hqd : l = H.q ∨ l = H.d
  · exact nu_eq_zero_of_qd H Ω l hqd
  · push_neg at hqd
    have hle := nuLe _ H.toHostRaw l Ω (R.t * R.r) (tr_odd R) hqd.1 hqd.2
    rw [if_neg h, Nat.factorization_eq_zero_of_not_dvd h] at hle
    omega
end UpperTheory.Mu
