-- Prove2me | solution 1 for PiNormality.ClearedMinor.cheap_cost
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T09:45:41.795475+00:00
-- url     : https://prove2.me/submissions/6ccb1428-1cea-4c73-a9aa-b6e1a6cab897

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Theorems.hex_3f.hex_20.Thm_OAI_PiExponent_Arithmetic_row_log_cost_lower
namespace OAI

namespace PiExponent

open scoped BigOperators

namespace InterpolationMatrix











end InterpolationMatrix

namespace MatrixArithmetic





































theorem ceil_log_weight_pos {q : ℕ} (hq : 2 ≤ q) :
    0 < (⌈Real.log (q : ℝ)⌉₊ : ℝ) := by
  have hqR : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  exact lt_of_lt_of_le (Real.log_pos hqR) (Nat.le_ceil _)





























end MatrixArithmetic

end PiExponent

end OAI

open scoped BigOperators
open OAI.PiExponent

namespace PiNormality.ClearedRows

open InterpolationMatrix





































theorem mem_labels {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (H : ℝ) (a : Fin m →₀ ℕ) :
    a ∈ labels w H ↔ ∑ i, w i * (a i : ℝ) ≤ H := by
  classical
  rw [labels, Finset.mem_map]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact (mem_realWeightedSimplex hw).mp hv
  · intro h
    exact ⟨Finsupp.equivFunOnFinite a, (mem_realWeightedSimplex hw).mpr h,
      Finsupp.equivFunOnFinite.symm_apply_apply a⟩







open MatrixArithmetic



end PiNormality.ClearedRows
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent
open OAI.PiExponent.InterpolationMatrix OAI.PiExponent.MatrixArithmetic
open PiNormality PiNormality.ClearedRows
open PiNormality.ClearedMinor
theorem solution {m K : ℕ} {w0 H U wmin : ℝ} (b : ℕ) (hb : 2 ≤ b)
    (n q : Fin m → ℕ) (hqn : ∀ i, q i = b ^ n i) (hq : ∀ i, 2 ≤ q i)
    (hmin : 0 < wmin) (hwm : ∀ i, wmin ≤ logWeights q i)
    (t : Label K (logWeights q) w0 H) (ht : t ∉ cheap K (logWeights q) w0 H U) :
    ⌈(U - H / wmin) / Real.log b⌉₊ ≤ labelCost n t := by
  classical
  let w := logWeights q
  let a := t.2.1.1
  have hw : ∀ i, 0 < w i := fun i => ceil_log_weight_pos (hq i)
  have hhi : ¬ a ∈ labels w U := fun ha => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
  have hgt := lt_of_not_ge (fun hh => hhi ((mem_labels w hw U a).mpr hh))
  have hinc := (mem_labels w hw H a).mp t.2.1.2
  have hn (i : Fin m) : Real.log (q i) = n i * Real.log b := by
    rw [hqn, Nat.cast_pow, Real.log_pow]
  have hcost : (∑ i, (a i : ℝ) * Real.log (q i)) = (labelCost n t : ℝ) * Real.log b := by
    simp only [labelCost, cost, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [hn]
    dsimp only [a]
    ring
  have hweight := Arithmetic.row_log_cost_lower Finset.univ a q wmin H hmin
    (fun i _ => hwm i) (by simpa [w, logWeights, mul_comm] using hinc)
  have hweight' : (∑ i, w i * (a i : ℝ)) - H / wmin ≤ (labelCost n t : ℝ) * Real.log b := by
    rw [← hcost]
    simpa only [w, logWeights, mul_comm] using hweight
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < b)))).mpr
  linarith
