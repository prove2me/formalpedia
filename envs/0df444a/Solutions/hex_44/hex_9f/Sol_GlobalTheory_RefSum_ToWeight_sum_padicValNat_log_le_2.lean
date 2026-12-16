-- Prove2me | solution 2 for GlobalTheory.RefSum.ToWeight.sum_padicValNat_log_le
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T21:17:56.504799+00:00
-- url     : https://prove2.me/submissions/96b61b6a-12ff-4257-8d90-b3400cbe05d3

import Mathlib
import Definitions.hex_4d.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EightDvdNCol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WedgeNrmLeOfWedgeNormLe
import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_ca.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfMemBadPrimes
import Definitions.hex_ef.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LengthUnitSizeBoundsStatement
import Definitions.hex_99.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReferenceExponentPrimeBoundStatement
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientWeightGapBoundsStatement
import Definitions.hex_82.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReferenceWeightOfTheta
import Theorems.hex_2d.hex_cf.Thm_Formalism_BasicNotions_DGamMink_padicValNat
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory.IndefiniteRowSideFullHecke.DifferentConjugateDefects NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.FlatTw GlobalTheory.SlopeRec GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.RefSum
open GlobalTheory GlobalTheory.RefSum GlobalTheory.RefSum.ToWeight
theorem _root_.solution (N : ℕ) (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    ∑ q ∈ S, (padicValNat q N : ℝ) * Real.log q ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have key : Real.log N = ∑ q ∈ N.primeFactors, (N.factorization q : ℝ) * Real.log q := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN.ne']
    rw [Finsupp.prod, Nat.cast_prod, Real.log_prod]
    · rw [Nat.support_factorization]
      exact Finset.sum_congr rfl fun q _ => by rw [Nat.cast_pow, Real.log_pow]
    · intro q hq
      rw [Nat.support_factorization] at hq
      have : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero
      rw [Nat.cast_pow]; exact pow_ne_zero _ this
  have hf : ∀ q ∈ S, (padicValNat q N : ℝ) * Real.log q = (N.factorization q : ℝ) * Real.log q := by
    intro q hq
    have : Fact q.Prime := ⟨hS q hq⟩
    rw [Nat.factorization_def N (hS q hq)]
  rw [Finset.sum_congr rfl hf, key]
  have hnn : ∀ q ∈ N.primeFactors, 0 ≤ (N.factorization q : ℝ) * Real.log q := fun q _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
  calc ∑ q ∈ S, (N.factorization q : ℝ) * Real.log q
      = ∑ q ∈ S ∩ N.primeFactors, (N.factorization q : ℝ) * Real.log q := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun q hq hq' => ?_
        have : q ∉ N.primeFactors := fun h => hq' (Finset.mem_inter.2 ⟨hq, h⟩)
        rw [Nat.factorization_eq_zero_of_not_dvd ?_]
        · simp
        · intro hd; exact this (Nat.mem_primeFactors.2 ⟨hS q hq, hd, hN.ne'⟩)
    _ ≤ ∑ q ∈ N.primeFactors, (N.factorization q : ℝ) * Real.log q :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun q hq _ => hnn q hq
