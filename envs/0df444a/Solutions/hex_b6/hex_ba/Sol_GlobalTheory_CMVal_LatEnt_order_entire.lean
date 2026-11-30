-- Prove2me | solution 1 for GlobalTheory.CMVal.LatEnt.order_entire
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:45:40.666513+00:00
-- url     : https://prove2.me/submissions/f6f9b684-5f63-4f25-a264-4e1ed4a7e173

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_06.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableZterm
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformiserIdeleMultiplicativeOnIdealsStatement
import Definitions.hex_aa.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralResidueSystemFiniteAdelesModStatement
import Definitions.hex_a3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnitCongruenceSubgroupRelIndexNeZeroStatement
import Definitions.hex_1f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelicRingClassLatticeOneEqOrderStatement
import Definitions.hex_86.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmRingClassOrderUnitsEqMaxRealSubfieldUnitsStatement
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
import Definitions.hex_bf.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEntireLatticeSumOfHeckeLContinuation
import Theorems.hex_96.hex_e4.Thm_GlobalTheory_CMVal_LatEnt_class_entire
import Theorems.hex_b1.hex_25.Thm_GlobalTheory_CMVal_LatEnt_indicator_hatO_mul
import Theorems.hex_5c.hex_34.Thm_GlobalTheory_CMVal_LatEnt_congr_le_hatOUnits
import Theorems.hex_b0.hex_6a.Thm_GlobalTheory_CMVal_LatEnt_hatOUnits_le_congr
import Theorems.hex_32.hex_1d.Thm_GlobalTheory_CMVal_LatEnt_mem_hatO_of_sub
import Theorems.hex_c3.hex_06.Thm_GlobalTheory_CMVal_LatEnt_qsum_index
import Theorems.hex_4a.hex_cb.Thm_GlobalTheory_CMVal_ObjModel_hatO_integral
import Theorems.hex_e0.hex_59.Thm_GlobalTheory_T_exists_integral_residue_system_finiteAdeles_mod
import Theorems.hex_6e.hex_45.Thm_GlobalTheory_T_integralUnitCongruenceSubgroup_relIndex_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.LatEnt
variable {E : Type} [Field E] [NumberField E] {r : HeightOneSpectrum (𝓞 E) → WithZero (Multiplicative ℤ)} {χ : HChar E}
namespace GlobalTheory.CMVal.LatEnt
theorem _root_.solution (hu : IsUnitary χ) {Λ : ℂ → ℂ} (hΛ : IsHeckeL χ Λ) {c : Ideal (OF E)} (hc : c ≠ ⊥)
    (hχ : ∀ u ∈ hatOUnits c, finPart χ u = 1) :
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧ ∀ s : ℂ, 1 < s.re →
      QSum (hatOUnits c) ({z : (Af E)ˣ | (z : Af E) ∈ hatO c}.indicator (zterm χ s)) (Z s) := by
  classical
  have hN : 0 < Ideal.absNorm c := Nat.pos_of_ne_zero fun h => hc (Ideal.absNorm_eq_zero_iff.1 h)
  have hNc := Ideal.absNorm_mem c
  generalize Ideal.absNorm c = N at hN hNc
  have hle := congr_le_hatOUnits hN hNc
  have hn : (congr (radN E N)).relIndex (hatOUnits c) ≠ 0 :=
    mt (Subgroup.relIndex_eq_zero_of_le_right (hatOUnits_le_congr c)) (GlobalTheory.T.integralUnitCongruenceSubgroup_relIndex_ne_zero E N hN)
  have hn' : (((congr (radN E N)).relIndex (hatOUnits c) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  obtain ⟨R, hR, hR'⟩ := GlobalTheory.T.exists_integral_residue_system_finiteAdeles_mod E N hN
  choose! Z hZ h using fun (a : Af E) (ha : ∀ w, Valued.v (a w) ≤ 1) =>
    class_entire hu hΛ hN (fun u hu => hχ u (hle hu)) ha
  refine ⟨fun s => (((congr (radN E N)).relIndex (hatOUnits c) : ℕ) : ℂ)⁻¹ * ∑ a ∈ R.filter (· ∈ hatO c), Z a s,
    Differentiable.const_mul (Differentiable.fun_sum fun a ha => hZ a (hR a (Finset.mem_filter.1 ha).1)) _, fun s hs => ?_⟩
  rw [qsum_index hle hn (indicator_hatO_mul hχ s), mul_inv_cancel_left₀ hn']
  refine (hasSum_sum fun a ha => h a (hR a (Finset.mem_filter.1 ha).1) s hs).congr_fun fun q => ?_
  by_cases hq : ((q.out : (Af E)ˣ) : Af E) ∈ hatO c
  · obtain ⟨a, ⟨ha, ha'⟩, hun⟩ := hR' _ (ObjModel.hatO_integral hq)
    have hao : a ∈ hatO c := mem_hatO_of_sub hN hNc hq fun w => by rw [Valuation.map_sub_swap]; exact ha' w
    rw [Set.indicator_of_mem (s := {z : (Af E)ˣ | (z : Af E) ∈ hatO c}) hq, Finset.sum_eq_single_of_mem a (Finset.mem_filter.2 ⟨ha, hao⟩)
      fun b hb hne => if_neg fun h => hne (hun b ⟨(Finset.mem_filter.1 hb).1, h⟩), if_pos ha']
  · rw [Set.indicator_of_notMem (s := {z : (Af E)ˣ | (z : Af E) ∈ hatO c}) hq, Finset.sum_eq_zero fun b hb => if_neg fun h =>
      hq (mem_hatO_of_sub hN hNc (Finset.mem_filter.1 hb).2 h)]
end GlobalTheory.CMVal.LatEnt
