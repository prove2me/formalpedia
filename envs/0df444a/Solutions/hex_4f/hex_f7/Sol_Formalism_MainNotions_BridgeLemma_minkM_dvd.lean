-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.minkM_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:56:16.980129+00:00
-- url     : https://prove2.me/submissions/7a7341ef-dbd7-4961-b4ee-01bf8b3fb57a

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_c5.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ProductLValuesPolynomialBound
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Theorems.hex_43.hex_b1.Thm_Formalism_MainNotions_BridgeLemma_minkM_term
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (N : ℕ) : NonGenericAndKTwoTheorems.minkM N ∣ (2 * N).factorial := by
  unfold NonGenericAndKTwoTheorems.minkM
  rw [← Int.natCast_dvd_natCast]
  push_cast
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hne
    have hp' := (Finset.mem_filter.1 hp).2
    have hq' := (Finset.mem_filter.1 hq).2
    exact IsCoprime.pow (Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp' hq').2 hne))
  · intro p hp
    have hp' := (Finset.mem_filter.1 hp).2
    have key : p ^ (∑ j ∈ Finset.range (N + 1), N / (p ^ j * (p - 1))) ∣ (2 * N).factorial := by
      rw [hp'.pow_dvd_factorial_iff (b := 2 * N + 2) (lt_of_le_of_lt (Nat.log_le_self _ _) (by omega))]
      calc ∑ j ∈ Finset.range (N + 1), N / (p ^ j * (p - 1))
          ≤ ∑ j ∈ Finset.range (N + 1), 2 * N / p ^ (1 + j) :=
            Finset.sum_le_sum (fun j _ => by rw [add_comm 1 j]; exact minkM_term N p j hp'.two_le)
        _ = ∑ i ∈ Finset.Ico 1 (N + 2), 2 * N / p ^ i := by
            rw [Finset.sum_Ico_eq_sum_range]; rfl
        _ ≤ ∑ i ∈ Finset.Ico 1 (2 * N + 2), 2 * N / p ^ i :=
            Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico le_rfl (by omega))
    exact_mod_cast key
end Formalism.MainNotions.BridgeLemma
