-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocTr.fwd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:59:19.37613+00:00
-- url     : https://prove2.me/submissions/2275d606-a25d-4f8a-b5f7-3565cfa01d9d

import Mathlib
import Definitions.hex_2b.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_CondStd
import Definitions.hex_6d.hex_c9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DiffGenLoc
import Definitions.hex_bb.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocTrDual
import Theorems.hex_7e.hex_0d.Thm_Formalism_L2_SG_Pf_LocTr_isDiffVal_dV
import Theorems.hex_05.hex_a1.Thm_Formalism_L2_SG_Pf_LocTr_single_at
import Theorems.hex_78.hex_22.Thm_Formalism_L2_SG_Pf_LocTr_single_at_ne
import Theorems.hex_0d.hex_51.Thm_Formalism_L2_SG_Pf_LocTr_alg_at
import Theorems.hex_34.hex_55.Thm_Formalism_L2_SG_Pf_LocTr_val_int_le
import Theorems.hex_95.hex_9d.Thm_Formalism_L2_SG_Pf_LocTr_sub_at
import Theorems.hex_d4.hex_fb.Thm_Formalism_L2_SG_Pf_LocTr_mem_intAd
import Theorems.hex_48.hex_ba.Thm_Formalism_L2_SG_Pf_LocTr_val_alg
import Theorems.hex_98.hex_fe.Thm_Formalism_L2_SG_Pf_LocTr_mul_diff_int
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_03.Thm_Formalism_L2_SG_Pf_CondStd_fin_approx
import Theorems.hex_55.hex_8d.Thm_PIW_AdelClassFin_DictRing_val_alg
import Theorems.hex_74.hex_35.Thm_PI_DiffGenLoc_UnitaryGroupMassFormula_val_alg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors WithZero
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocTr
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.L2.SG.Pf.LocTr
theorem _root_.solution (x : Fv F v)
    (hP : ∀ y ∈ v.adicCompletionIntegers F, ∀ q : F,
      singleV F v (x * y) - algebraMap F (Af F) q ∈ Formalism.UG.intAd F → ∃ n : ℤ, Algebra.trace ℚ F q = n) :
    Formalism.L2.SG.LocVol.dV v * x ∈ v.adicCompletionIntegers F := by
  have hD := isDiffVal_dV v
  by_contra hnot
  rw [mem_adicCompletionIntegers, not_le] at hnot
  set δ := Formalism.L2.SG.LocVol.dV v with hδ
  have hδ0 : Valued.v δ ≠ 0 := by rw [Ne, map_eq_zero]; exact hD.1
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [mul_zero, map_zero] at hnot
    exact not_lt.2 zero_le_one hnot
  have hvx0 : Valued.v x ≠ 0 := by rw [Ne, map_eq_zero]; exact hx0
  set a := WithZero.log (Valued.v δ) with ha
  set b := WithZero.log (Valued.v x) with hb
  have hvδ : Valued.v δ = WithZero.exp a := (WithZero.exp_log hδ0).symm
  have hvx : Valued.v x = WithZero.exp b := (WithZero.exp_log hvx0).symm
  have hab : 1 ≤ a + b := by
    rw [map_mul, hvδ, hvx, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hnot
    omega

  obtain ⟨d1, hd1, hd1v⟩ := hD.2.2
  have ha0 : a ≤ 0 := by
    have h1 : Valued.v δ ≤ 1 := by
      rw [← hd1v, val_alg]; exact v.valuation_le_one d1
    rw [hvδ, ← WithZero.exp_zero, WithZero.exp_le_exp] at h1
    exact h1

  obtain ⟨ϖ, hϖ⟩ := v.valuation_exists_uniformizer F
  set W := algebraMap F (v.adicCompletion F) ϖ with hW
  have hvW : Valued.v W = WithZero.exp (-1) := by rw [hW, val_alg, hϖ]
  set t0 : Fv F v := (δ * W)⁻¹ with ht0
  have hvt0 : Valued.v t0 = WithZero.exp (1 - a) := by
    rw [ht0, map_inv₀, map_mul, hvδ, hvW, ← WithZero.exp_add, ← WithZero.exp_neg]
    congr 1; ring
  obtain ⟨qs, hqs⟩ := Formalism.L2.SG.Pf.CondStd.fin_approx (singleV F v t0)
  have hqsv : Valued.v (algebraMap F (v.adicCompletion F) qs) = WithZero.exp (1 - a) := by
    have h := (mem_intAd.1 hqs) v
    rw [sub_at, single_at, alg_at] at h
    have hlt : Valued.v (t0 - algebraMap F (v.adicCompletion F) qs) < Valued.v t0 := by
      refine lt_of_le_of_lt h ?_
      rw [hvt0, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    have e : algebraMap F (v.adicCompletion F) qs = t0 + -(t0 - algebraMap F (v.adicCompletion F) qs) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left, hvt0]
    rwa [Valuation.map_neg]
  have hqsw : ∀ w, w ≠ v → Valued.v (algebraMap F (w.adicCompletion F) qs) ≤ 1 := by
    intro w hw
    have h := (mem_intAd.1 hqs) w
    rw [sub_at, single_at_ne _ _ hw, alg_at, zero_sub, Valuation.map_neg] at h
    exact h

  have hA : ∀ q : F, (∀ w, w ≠ v → Valued.v (algebraMap F (w.adicCompletion F) q) ≤ 1) →
      Valued.v (algebraMap F (v.adicCompletion F) q) ≤ WithZero.exp (1 - a) → ∃ n : ℤ, Algebra.trace ℚ F q = n := by
    intro q hw hv
    set Qv := algebraMap F (v.adicCompletion F) q with hQv
    have hy : Qv / x ∈ v.adicCompletionIntegers F := by
      rw [mem_adicCompletionIntegers, map_div₀, div_le_one₀ (zero_lt_iff.2 hvx0)]
      refine hv.trans ?_
      rw [hvx, WithZero.exp_le_exp]
      omega
    refine hP (Qv / x) hy q ?_
    rw [mul_div_cancel₀ _ hx0]
    refine mem_intAd.2 fun w => ?_
    rw [sub_at]
    by_cases hwv : w = v
    · subst hwv
      have e : (algebraMap F (Af F) q) w = Qv := (alg_at q w).trans rfl
      rw [single_at, e, sub_self, map_zero]
      exact zero_le_one
    · rw [single_at_ne _ _ hwv, alg_at, zero_sub, Valuation.map_neg]
      exact hw w hwv

  have hB : ∀ z : 𝓞 F, ∃ n : ℤ, Algebra.trace ℚ F (qs * algebraMap (𝓞 F) F z) = n := by
    intro z
    apply hA
    · intro w hw
      rw [map_mul, map_mul]
      exact mul_le_one' (hqsw w hw) (val_int_le w z)
    · rw [map_mul, map_mul, hqsv]
      calc WithZero.exp (1 - a) * Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F z))
          ≤ WithZero.exp (1 - a) * 1 := mul_le_mul' le_rfl (val_int_le v z)
        _ = WithZero.exp (1 - a) := mul_one _
  obtain ⟨c, hc⟩ := mul_diff_int qs hB d1 hd1
  have hc1 : Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F c)) ≤ 1 := val_int_le v c
  rw [hc, map_mul, map_mul, hqsv, hd1v, hvδ, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp] at hc1
  omega
end Formalism.L2.SG.Pf.LocTr
