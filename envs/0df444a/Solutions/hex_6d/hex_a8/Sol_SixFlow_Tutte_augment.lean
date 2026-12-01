-- Prove2me | solution 1 for SixFlow.Tutte.augment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:54:52.02109+00:00
-- url     : https://prove2.me/submissions/85e8267d-f135-41a3-a413-f915b884d555

module
public import Mathlib
public import Definitions.hex_37.hex_43.Def_ThreeFlowLib_SixFlowTutte
public import Theorems.hex_5e.hex_c3.Thm_SixFlow_Tutte_sum_filter_symm
public import Theorems.hex_ae.hex_b4.Thm_SixFlow_Tutte_sum_count_filter
public import Theorems.hex_73.hex_bc.Thm_SixFlow_Tutte_countP_darts_fst_add

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open SixFlow
open SixFlow.Tutte
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
namespace SixFlow.Tutte
theorem _root_.solution {k : ℕ} {φ : G.Dart → ZMod k} {ψ : G.Dart → ℤ} (hψ : Good k φ ψ)
    (hdvd : ∀ v, (k : ℤ) ∣ ex ψ v) {s t : V} (p : G.Walk s t) (hp : p.IsPath)
    (hpos : ∀ d ∈ p.darts, 0 < ψ d) (hs : 0 < ex ψ s) (ht : ex ψ t < 0) :
    ∃ ψ', Good k φ ψ' ∧ pot ψ' < pot ψ := by
  obtain ⟨ha, hcast, hbd⟩ := hψ
  have hnd : p.darts.Nodup := Walk.darts_nodup_of_support_nodup hp.support_nodup
  have hc1 : ∀ d, p.darts.count d ≤ 1 := List.nodup_iff_count_le_one.mp hnd
  have hst : s ≠ t := by rintro rfl; omega
  set ψ' : G.Dart → ℤ := fun d => ψ d - k * (p.darts.count d : ℤ) + k * (p.darts.count d.symm : ℤ)
    with hψ'
  have hex : ∀ v, ex ψ' v = ex ψ v - k * (if s = v then 1 else 0) + k * (if t = v then 1 else 0) := by
    intro v
    have h1 : ex ψ' v = ex ψ v - k * ∑ d ∈ univ.filter (fun d : G.Dart ↦ d.fst = v),
        (p.darts.count d : ℤ) + k * ∑ d ∈ univ.filter (fun d : G.Dart ↦ d.fst = v),
        (p.darts.count d.symm : ℤ) := by
      simp only [ex, hψ', sum_add_distrib, sum_sub_distrib, mul_sum]
    rw [h1, sum_filter_symm (fun d => (p.darts.count d : ℤ)), sum_count_filter, sum_count_filter]
    have := countP_darts_fst_add p v
    linear_combination -(k : ℤ) * this
  refine ⟨ψ', ⟨fun d => ?_, fun d => ?_, fun d => ?_⟩, ?_⟩
  · show ψ d.symm - k * (p.darts.count d.symm : ℤ) + k * (p.darts.count d.symm.symm : ℤ) =
      -(ψ d - k * (p.darts.count d : ℤ) + k * (p.darts.count d.symm : ℤ))
    rw [Dart.symm_symm, ha]
    ring
  · simp [hψ', hcast]
  · have hd1 := hc1 d
    have hd2 := hc1 d.symm
    have hb := hbd d
    rw [abs_lt] at hb ⊢
    simp only [hψ']
    interval_cases hcd : p.darts.count d <;> interval_cases hcs : p.darts.count d.symm
    · simp; omega
    · have := hpos d.symm (List.count_pos_iff.mp (by omega))
      rw [ha] at this
      simp; omega
    · have := hpos d (List.count_pos_iff.mp (by omega))
      simp; omega
    · have h1 := hpos d (List.count_pos_iff.mp (by omega))
      have h2 := hpos d.symm (List.count_pos_iff.mp (by omega))
      rw [ha] at h2
      omega
  · have hks : (k : ℤ) ≤ ex ψ s := by
      obtain ⟨c, hc⟩ := hdvd s
      rw [hc] at hs ⊢
      have : 0 < c := pos_of_mul_pos_right hs (by positivity)
      nlinarith
    have hkt : ex ψ t ≤ -(k : ℤ) := by
      obtain ⟨c, hc⟩ := hdvd t
      rw [hc] at ht ⊢
      have : c < 0 := neg_of_mul_neg_right ht (by positivity)
      nlinarith
    have hk : (0 : ℤ) < k := by
      rcases (Nat.cast_nonneg k : (0 : ℤ) ≤ k).lt_or_eq with h | h
      · exact h
      · have := hdvd s
        rw [← h, zero_dvd_iff] at this
        omega
    apply sum_lt_sum
    · intro v _
      rw [hex v]
      zify
      by_cases hsv : s = v
      · subst hsv
        rw [if_pos rfl, if_neg (Ne.symm hst)]
        rw [abs_of_nonneg (by omega), abs_of_pos (by omega)]
        omega
      · by_cases htv : t = v
        · subst htv
          rw [if_neg hsv, if_pos rfl]
          rw [abs_of_nonpos (by omega), abs_of_neg (by omega)]
          omega
        · rw [if_neg hsv, if_neg htv]
          simp
    · refine ⟨s, mem_univ _, ?_⟩
      rw [hex s, if_pos rfl, if_neg (Ne.symm hst)]
      zify
      rw [abs_of_nonneg (by omega), abs_of_pos (by omega)]
      omega
end SixFlow.Tutte
