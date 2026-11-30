-- Prove2me | solution 1 for GlobalTheory.Honda.OneTerm.coeff_frobOp_sub_hondaSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:08:02.185029+00:00
-- url     : https://prove2.me/submissions/b5c84322-6e77-4dd7-9d72-244f5f590349

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_47.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormSubLeMaxOfUltrametricField
import Definitions.hex_0c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaTypeReductionToOneTerm
import Theorems.hex_2b.hex_93.Thm_GlobalTheory_Honda_OneTerm_coeff_frobOp
import Theorems.hex_fc.hex_dc.Thm_GlobalTheory_Honda_OneTerm_coeff_frobOp_eq_zero
import Theorems.hex_df.hex_28.Thm_GlobalTheory_Honda_OneTerm_pow_apply_coeff_frobOp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda
open GlobalTheory GlobalTheory.Honda GlobalTheory.Honda.OneTerm
variable {K : Type} [NormedField K]
namespace GlobalTheory.Honda.OneTerm
theorem _root_.solution (τ : K →+* K) (l : ℕ) {q : ℕ} (hq : 2 ≤ q) {f : K⟦X⟧} (hf : constantCoeff f = 0)
    (c : ℕ → K) (i n N : ℕ) (hN : n ≤ N) :
    coeff n (frobOp τ q i (C (l : K) * f - hondaSum τ q c f)) =
      (l : K) * coeff n (frobOp τ q i f) -
        ∑ j ∈ Finset.range N, (τ ^ i) (c j) * coeff n (frobOp τ q (i + (j + 1)) f) := by
  have hq0 : q ≠ 0 := by omega
  rw [coeff_frobOp τ hq0]
  by_cases hd : q ^ i ∣ n
  · rw [if_pos hd, coeff_frobOp τ hq0 i f, if_pos hd, map_sub, coeff_C_mul, hondaSum, coeff_mk,
      ← Finset.eventually_constant_sum (N := n / q ^ i) (n := N)
        (fun j hj => by rw [coeff_frobOp_eq_zero τ hq hf (by omega), mul_zero])
        (le_trans (Nat.div_le_self _ _) hN),
      map_sub, map_mul, map_natCast, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, pow_apply_coeff_frobOp τ hq0 f i (j + 1) hd]
  · rw [if_neg hd, coeff_frobOp τ hq0 i f, if_neg hd, mul_zero, Finset.sum_eq_zero, sub_zero]
    intro j _
    rw [coeff_frobOp τ hq0, if_neg, mul_zero]
    exact fun h => hd (dvd_trans (pow_dvd_pow q (Nat.le_add_right _ _)) h)
end GlobalTheory.Honda.OneTerm
