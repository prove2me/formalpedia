-- Prove2me | solution 1 for GlobalTheory.SiegQ.good_unitPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:09:57.638508+00:00
-- url     : https://prove2.me/submissions/6927e52a-a5b5-4107-9b99-06b73686b9f8

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_44.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelLinearOperations
import Definitions.hex_78.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelMulOfPosLevel
import Definitions.hex_20.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelCoeffAndFunctionUnique
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
import Theorems.hex_92.hex_cb.Thm_GlobalTheory_SiegQ_tc_zero
import Theorems.hex_51.hex_57.Thm_GlobalTheory_SiegQ_tc_congr
import Theorems.hex_ac.hex_09.Thm_GlobalTheory_SiegQ_Good_inv
import Theorems.hex_bb.hex_ff.Thm_GlobalTheory_SiegQ_lin_ne_zero
import Theorems.hex_fc.hex_44.Thm_GlobalTheory_SiegQ_ep_ne_zero
import Theorems.hex_6d.hex_56.Thm_GlobalTheory_SiegQ_ep_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold Topology
open GlobalTheory.Sieg GlobalTheory.QFam Filter
namespace GlobalTheory.SiegQ
variable {R : Subring ℂ}
open scoped UpperHalfPlane MatrixGroups Manifold Topology in
open Filter in
variable {R : Subring ℂ} in
private theorem good_inv_of_ne_zero {F : ℂ → ℂ} (hF : _root_.GlobalTheory.SiegQ.Good R F)
    (h0 : ∀ z : ℂ, ‖z‖ < 1 → F z ≠ 0) (hu : (F 0)⁻¹ ∈ R) :
    _root_.GlobalTheory.SiegQ.Good R (fun z => (F z)⁻¹) := by
  have hd : DifferentiableOn ℂ (fun z => (F z)⁻¹) (Metric.ball 0 1) :=
    hF.1.inv fun z hz => h0 z (by simpa using hz)
  have hF0 : F 0 ≠ 0 := h0 0 (by simp)
  have hprod : _root_.GlobalTheory.SiegQ.tc (fun z => F z * (F z)⁻¹) = fun n => if n = 0 then 1 else 0 := by
    rw [_root_.GlobalTheory.SiegQ.tc_congr (G := fun _ => (1 : ℂ))
      (fun z hz => mul_inv_cancel₀ (h0 z hz)), _root_.GlobalTheory.SiegQ.tc_const]
  have hm := _root_.GlobalTheory.SiegQ.tc_mul hF.1 hd
  rw [hm] at hprod
  refine ⟨hd, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hn := congr_fun hprod n
    unfold _root_.GlobalTheory.QFam.conv at hn
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ'] at hn
    simp only [Nat.sub_zero, _root_.GlobalTheory.SiegQ.tc_zero] at hn
    have hrec : _root_.GlobalTheory.SiegQ.tc (fun z => (F z)⁻¹) n = (F 0)⁻¹ *
        ((if n = 0 then 1 else 0) - ∑ i ∈ Finset.range n, _root_.GlobalTheory.SiegQ.tc F (i + 1) *
          _root_.GlobalTheory.SiegQ.tc (fun z => (F z)⁻¹) (n - (i + 1))) := by
      rw [← hn]
      field_simp
      ring
    rw [hrec]
    refine R.mul_mem hu (R.sub_mem ?_ (R.sum_mem fun i hi => R.mul_mem (hF.2 _) (ih _ ?_)))
    · split_ifs
      · exact R.one_mem
      · exact R.zero_mem
    · have := Finset.mem_range.mp hi
      omega
open scoped UpperHalfPlane MatrixGroups Manifold Topology in
open Filter in
variable {R : Subring ℂ} in
private theorem good_pow' {F : ℂ → ℂ} (hF : _root_.GlobalTheory.SiegQ.Good R F) (n : ℕ) :
    _root_.GlobalTheory.SiegQ.Good R (fun z => F z ^ n) := by
  induction n with
  | zero => simpa using good_const_foundation (R := R) R.one_mem
  | succ n ih => simpa [pow_succ] using good_mul' ih hF
end GlobalTheory.SiegQ
end
end

set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold Topology
open GlobalTheory.Sieg GlobalTheory.QFam Filter
open GlobalTheory GlobalTheory.SiegQ
variable {R : Subring ℂ}
open scoped UpperHalfPlane MatrixGroups Manifold Topology
open Filter
variable {R : Subring ℂ}
namespace GlobalTheory.SiegQ
namespace _root_.GlobalTheory.SiegQ
theorem _root_.solution {c M a : ℕ} (hc : 0 < c) (hM : 0 < M)
    (ha : a < M) {v : ℂ} (hv : ‖v‖ = 1)
    (h1 : v ∈ R) (h2 : v⁻¹ ∈ R) (h3 : a = 0 → (1 - v) ^ (c ^ 2) * (1 - v ^ c)⁻¹ ∈ R)
    (h4 : 0 < a → M ∣ c * a → v ^ c ≠ 1 ∧ (1 - v ^ c)⁻¹ ∈ R) :
    _root_.GlobalTheory.SiegQ.Good R (_root_.GlobalTheory.SiegQ.unitPart c M a v) := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hv
  have hn1 : ‖v‖ ≤ 1 := hv.le
  have hn2 : ‖v⁻¹‖ ≤ 1 := by rw [norm_inv, hv, inv_one]
  have hn3 : ‖v ^ c‖ ≤ 1 := by rw [norm_pow, hv, one_pow]
  have hn4 : ‖(v ^ c)⁻¹‖ ≤ 1 := by rw [norm_inv, norm_pow, hv, one_pow, inv_one]
  have hvc : v ^ c ∈ R := R.pow_mem h1 c
  have hvc' : (v ^ c)⁻¹ ∈ R := by
    rw [← inv_pow]
    exact R.pow_mem h2 c
  have hlt : c * a < (c * a / M + 1) * M := by
    have := Nat.lt_div_mul_add (a := c * a) hM
    rw [add_mul, one_mul]
    omega
  have hE : 0 < (c * a / M + 1) * M - c * a := by omega
  have hep : ∀ {w : ℂ} {e : ℕ}, ‖w‖ ≤ 1 → w ∈ R → 0 < e →
      _root_.GlobalTheory.SiegQ.Good R (_root_.GlobalTheory.SiegQ.ep M w e) :=
    fun hw hwR he =>
      _root_.GlobalTheory.SiegQ.Good.ep hM hw hwR he
  have hepinv : ∀ {w : ℂ} {e : ℕ}, ‖w‖ ≤ 1 → w ∈ R → 0 < e →
      _root_.GlobalTheory.SiegQ.Good R (fun z => (_root_.GlobalTheory.SiegQ.ep M w e z)⁻¹) :=
    fun hw hwR he => good_inv_of_ne_zero (hep hw hwR he)
      (fun z hz => _root_.GlobalTheory.SiegQ.ep_ne_zero hM hw he hz)
      (by rw [_root_.GlobalTheory.SiegQ.ep_zero M _ he, inv_one]; exact R.one_mem)
  have hzpow : (-v) ^ _root_.GlobalTheory.SiegQ.kk c ∈ R := by
    rcases Int.eq_nat_or_neg (_root_.GlobalTheory.SiegQ.kk c) with ⟨n, hn | hn⟩
    · rw [hn, zpow_natCast]
      exact R.pow_mem (R.neg_mem h1) n
    · rw [hn, zpow_neg, zpow_natCast, ← inv_pow, inv_neg]
      exact R.pow_mem (R.neg_mem h2) n
  have hfirst : _root_.GlobalTheory.SiegQ.Good R
      (fun z => (1 - v * z ^ a) ^ (c ^ 2) * (1 - v ^ c * z ^ (c * a))⁻¹) := by
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · simp only [pow_zero, mul_one, mul_zero]
      exact good_const_foundation (h3 rfl)
    · have hca : c * a ≠ 0 := by positivity
      refine good_mul' (good_pow' (good_one_sub_mul_pow h1 a) _)
        (good_inv_of_ne_zero (good_one_sub_mul_pow hvc _)
          (fun z hz => _root_.GlobalTheory.SiegQ.lin_ne_zero hn3 (by positivity) hz) ?_)
      simp [zero_pow hca, R.one_mem]
  have hfin : _root_.GlobalTheory.SiegQ.Good R (fun z => ∏ m ∈ Finset.range (c * a / M),
      -v ^ c * (1 - v ^ c * z ^ (c * a - (m + 1) * M))⁻¹) := by
    refine good_finset_prod _ fun m hm => good_mul' (good_const_foundation (R.neg_mem hvc)) ?_
    rcases Nat.eq_zero_or_pos (c * a - (m + 1) * M) with h0 | h0
    · rw [h0]
      simp only [pow_zero, mul_one]
      have ha0 : 0 < a := by
        rcases Nat.eq_zero_or_pos a with rfl | ha0
        · simp at hm
        · exact ha0
      have hle : (m + 1) * M ≤ c * a := (Nat.le_div_iff_mul_le hM).mp (Finset.mem_range.mp hm)
      have heq : c * a = (m + 1) * M := by omega
      exact good_const_foundation (h4 ha0 ⟨m + 1, by rw [heq, mul_comm]⟩).2
    · refine good_inv_of_ne_zero (good_one_sub_mul_pow hvc _)
        (fun z hz => _root_.GlobalTheory.SiegQ.lin_ne_zero hn3 h0 hz) ?_
      simp [zero_pow h0.ne', R.one_mem]
  unfold _root_.GlobalTheory.SiegQ.unitPart
  refine good_mul' (good_mul' (good_const_foundation hzpow) hfirst) ?_
  refine good_mul' (good_mul' (good_mul' ?_ ?_) (hepinv hn3 hvc (by omega)))
    (good_mul' hfin (hepinv hn4 hvc' hE))
  · exact good_pow' (hep hn1 h1 (by omega)) _
  · exact good_pow' (hep hn2 h2 (by omega)) _
end _root_.GlobalTheory.SiegQ
end GlobalTheory.SiegQ
