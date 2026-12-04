-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.one_mod_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:00:48.336154+00:00
-- url     : https://prove2.me/submissions/bb191f3c-c723-46b7-84fc-6ce8a3ffd0b5

import Definitions.hex_49.hex_26.Def_Formalism_SharpRestriction_InertJacobiLevels_PrimeSupply
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_47.hex_0c.Def_Formalism_CyclotomicNorms_IrreducibilityOfGoodTuple
import Definitions.hex_8a.hex_95.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldMemLevelOfCoprime
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_d2.hex_b4.Thm_Formalism_HC_HostRaw_d_dvd_condN
import Theorems.hex_e6.hex_50.Thm_Formalism_HC_HostRaw_d_mod_four
import Theorems.hex_87.hex_9e.Thm_Formalism_HC_HostRaw_ne_d_of_not_dvd
import Theorems.hex_d0.hex_79.Thm_Formalism_HC_HostRaw_ne_q_of_not_dvd
import Theorems.hex_9f.hex_0f.Thm_Formalism_HC_HostRaw_ne_two_of_not_dvd
import Theorems.hex_06.hex_f0.Thm_Formalism_HC_HostRaw_notMem_small_of_not_dvd
import Theorems.hex_d6.hex_c4.Thm_Formalism_HC_HostRaw_q_dvd_condN
import Theorems.hex_98.hex_88.Thm_Formalism_HC_HostRaw_q_mod_four
import Theorems.hex_a5.hex_47.Thm_Formalism_HC_HostRaw_sixteen_dvd_condN
import Theorems.hex_49.hex_77.Thm_Formalism_MainNotions_Inhab_jacobi_neg_of_one_mod
import Theorems.hex_f1.hex_80.Thm_P2M_Formalism_BasicNotions_Examples__d_mod_four_1233fd76b4f7
import Theorems.hex_d2.hex_ae.Thm_P2M_Formalism_BasicNotions_Examples__q_mod_four_7b9642381ec2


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
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField IsDedekindDomain
open scoped Pointwise
namespace Formalism.MainNotions.Inhab
theorem _root_.solution {φ : Formalism.HC.Frame} (H : Formalism.HC.HostRaw φ) {g : ℕ} (h1 : 1 < g) (hg : g ≡ 1 [MOD H.condN]) :
    ¬ g ∣ H.condN ∧ g ∉ H.small ∧ g ≠ 2 ∧ g ≠ H.q ∧ g ≠ H.d ∧ jacobiSym (-(H.q : ℤ)) g = 1 ∧
      jacobiSym (-(H.d : ℤ)) g = 1 := by
  have h4 : g ≡ 1 [MOD 4] := hg.of_dvd ((by norm_num : 4 ∣ 16).trans H.sixteen_dvd_condN)
  have h4' : g % 4 = 1 := h4
  have hN : ¬ g ∣ H.condN := fun h => by
    have : g % g = 1 % g := hg.of_dvd h
    rw [Nat.mod_self, Nat.mod_eq_of_lt h1] at this
    omega
  exact ⟨hN, Formalism.HC.HostRaw.notMem_small_of_not_dvd hN, Formalism.HC.HostRaw.ne_two_of_not_dvd hN,
    Formalism.HC.HostRaw.ne_q_of_not_dvd hN, Formalism.HC.HostRaw.ne_d_of_not_dvd hN,
    jacobi_neg_of_one_mod (Nat.odd_iff.2 (by have := H.q_mod_four; omega)) h4' (hg.of_dvd H.q_dvd_condN),
    jacobi_neg_of_one_mod (Nat.odd_iff.2 (by have := H.d_mod_four; omega)) h4' (hg.of_dvd H.d_dvd_condN)⟩
end Formalism.MainNotions.Inhab
