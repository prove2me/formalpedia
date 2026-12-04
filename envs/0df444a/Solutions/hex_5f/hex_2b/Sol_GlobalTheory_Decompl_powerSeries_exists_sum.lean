-- Prove2me | solution 1 for GlobalTheory.Decompl.powerSeries_exists_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T03:21:23.314986+00:00
-- url     : https://prove2.me/submissions/51046077-b880-4c77-af61-1c4c830678c4

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_b1.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NearPiSepCompleteStatement
import Definitions.hex_9d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleComparisonPiAdicFiltrationModEllStatement
import Definitions.hex_3a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleRingImageAddEllPiAdicClosed
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Decompl
open scoped TensorProduct
open GlobalTheory GlobalTheory.Decompl
namespace GlobalTheory.Decompl
theorem _root_.solution {O : Type} [CommRing O] (a : ℕ → PowerSeries O) :
    ∃ s : PowerSeries O, ∀ m, ∃ b,
      s = ∑ i ∈ Finset.range m, PowerSeries.X ^ i * a i + PowerSeries.X ^ m * b := by
  set s : PowerSeries O := PowerSeries.mk fun n =>
    PowerSeries.coeff (R := O) n (∑ i ∈ Finset.range (n + 1), PowerSeries.X ^ i * a i) with hs
  refine ⟨s, fun m => ?_⟩
  have hdvd : PowerSeries.X ^ m ∣ s - ∑ i ∈ Finset.range m, PowerSeries.X ^ i * a i := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    rw [map_sub, hs, PowerSeries.coeff_mk, sub_eq_zero]

    have key : ∀ d, PowerSeries.coeff (R := O) n (∑ i ∈ Finset.range (n + 1 + d), PowerSeries.X ^ i * a i)
        = PowerSeries.coeff (R := O) n (∑ i ∈ Finset.range (n + 1), PowerSeries.X ^ i * a i) := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [show n + 1 + (d + 1) = n + 1 + d + 1 by omega, Finset.sum_range_succ, map_add, ih,
          PowerSeries.coeff_X_pow_mul', if_neg (by omega), add_zero]
    have := key (m - (n + 1))
    rw [show n + 1 + (m - (n + 1)) = m by omega] at this
    exact this.symm
  obtain ⟨b, hb⟩ := hdvd
  exact ⟨b, by rw [← hb]; ring⟩
end GlobalTheory.Decompl
