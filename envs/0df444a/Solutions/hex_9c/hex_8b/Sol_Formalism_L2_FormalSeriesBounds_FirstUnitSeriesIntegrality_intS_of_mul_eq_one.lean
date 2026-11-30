-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.intS_of_mul_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:49:25.854879+00:00
-- url     : https://prove2.me/submissions/9b038990-fa13-4c9b-9ae1-4347fc8b64fe

import Definitions.hex_5b.hex_9c.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalOfNondegenerateOfUnitSeriesIntegral
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_ca.hex_49.Thm_Formalism_BaseCaseIdentities_OrdGE_neg
import Theorems.hex_fc.hex_59.Thm_Formalism_BaseCaseIdentities_OrdGE_sum
import Theorems.hex_cd.hex_14.Thm_Formalism_L2_FormalSeriesBounds_Agr_add
import Theorems.hex_56.hex_d1.Thm_Formalism_L2_FormalSeriesBounds_InL_add
import Theorems.hex_82.hex_79.Thm_Formalism_L2_FormalSeriesBounds_InL_sum
import Theorems.hex_6f.hex_12.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_one
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_ba.hex_0e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_neg
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_86.hex_db.Thm_ReciprocityTheory_PGsh_Up_MulStable_add
import Theorems.hex_a0.hex_94.Thm_ReciprocityTheory_PGsh_Up_MulStable_sum
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C]
namespace Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
theorem _root_.solution {σ : Type} {V : VF C} {u v : MvPowerSeries σ C} (huv : u * v = 1)
    (hu0 : constantCoeff u = 1) (hu : IntS V u) : IntS V v := by
  have main : ∀ (m : ℕ) (d : σ →₀ ℕ), d.degree = m → V.Ge 0 (coeff d v) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro d hd
      have h1 := congrArg (coeff d) huv
      rw [coeff_mul,
        ← Finset.add_sum_erase _ _ (show ((0 : σ →₀ ℕ), d) ∈ Finset.HasAntidiagonal.antidiagonal d by simp)] at h1
      simp only [coeff_zero_eq_constantCoeff_apply, hu0, one_mul] at h1
      have h2 : coeff d v = coeff d (1 : MvPowerSeries σ C) +
          - ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal d).erase ((0 : σ →₀ ℕ), d), coeff p.1 u * coeff p.2 v := by
        rw [← h1]; ring
      rw [h2]
      refine VF.Ge.add (intS_one d) (VF.Ge.neg (VF.Ge.sum fun p hp => ?_))
      have hp1 : p.1 + p.2 = d := by simpa using (Finset.mem_erase.mp hp).2
      have hp2 : p ≠ (0, d) := (Finset.mem_erase.mp hp).1
      have hdeg : p.1.degree + p.2.degree = d.degree := by rw [← map_add, hp1]
      have hne : p.1 ≠ 0 := by
        intro h0
        apply hp2
        ext1
        · exact h0
        · simpa [h0] using hp1
      have hpos : p.1.degree ≠ 0 := fun h => hne ((Finsupp.degree_eq_zero_iff _).mp h)
      exact (hu _).mul_int (ih p.2.degree (by omega) p.2 rfl)
  exact fun d => main _ d rfl
end Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
