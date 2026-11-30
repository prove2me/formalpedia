-- Prove2me | solution 1 for Montgomery.card_cl_meet_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:35:13.56651+00:00
-- url     : https://prove2.me/submissions/c925c85a-19bf-405f-a3a2-06357ee9681c

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Theorems.hex_49.hex_69.Thm_Montgomery_mem_cl_iff
public import Theorems.hex_5b.hex_27.Thm_Montgomery_card_cl_through_le
public import Theorems.hex_b1.hex_98.Thm_Montgomery_mul_k_erase_le

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution {n : ℕ} {δ : ℝ} (hD : Dense G part n δ) (hδr : δ * r ≤ 1 / 2)
    (J : Finset (Fin r)) (B : Finset V) {β : ℝ} (hβ : 0 ≤ β)
    (hB : ∀ l ∈ J, (#{z ∈ B | part z = l} : ℝ) ≤ β * n) :
    (#{T ∈ cl G part J | ∃ z ∈ T, z ∈ B} : ℝ) ≤ #J * (β * (1 + 2 * δ * r)) * k G part J := by
  have hG := hD.partite
  have hδ0 := hD.δ_nonneg
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h1p : (0 : ℝ) ≤ 1 + 2 * δ * r := by nlinarith [mul_nonneg hδ0 hr0]
  have hcover : {T ∈ cl G part J | ∃ z ∈ T, z ∈ B} ⊆
      J.biUnion fun l => {z ∈ B | part z = l}.biUnion fun z => {T ∈ cl G part J | z ∈ T} := by
    intro T hT
    obtain ⟨hTJ, z, hzT, hzB⟩ := mem_filter.1 hT
    have hTJ' := (mem_cl_iff hG).1 hTJ
    refine mem_biUnion.2 ⟨part z, ?_, mem_biUnion.2 ⟨z, mem_filter.2 ⟨hzB, rfl⟩,
      mem_filter.2 ⟨hTJ, hzT⟩⟩⟩
    rw [← hTJ'.2]
    exact mem_image_of_mem part hzT
  have h2 : ∀ l ∈ J, #({z ∈ B | part z = l}.biUnion fun z => {T ∈ cl G part J | z ∈ T}) ≤
      #{z ∈ B | part z = l} * k G part (J.erase l) := by
    intro l hl
    refine card_biUnion_le.trans ?_
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun z hz => ?_
    have hzl : part z = l := (mem_filter.1 hz).2
    have := card_cl_through_le hG J z (by rw [hzl]; exact hl)
    rwa [hzl] at this
  have h3 : ∀ l ∈ J, (#{z ∈ B | part z = l} : ℝ) * k G part (J.erase l) ≤
      β * (1 + 2 * δ * r) * k G part J := by
    intro l hl
    have hs := mul_k_erase_le hD hδr J hl
    have hk0 : (0 : ℝ) ≤ k G part (J.erase l) := Nat.cast_nonneg _
    calc (#{z ∈ B | part z = l} : ℝ) * k G part (J.erase l)
        ≤ (β * n) * k G part (J.erase l) := mul_le_mul_of_nonneg_right (hB l hl) hk0
      _ = β * (n * k G part (J.erase l)) := by ring
      _ ≤ β * ((1 + 2 * δ * r) * k G part J) := mul_le_mul_of_nonneg_left hs hβ
      _ = _ := by ring
  calc (#{T ∈ cl G part J | ∃ z ∈ T, z ∈ B} : ℝ)
      ≤ ∑ l ∈ J, (#{z ∈ B | part z = l} : ℝ) * k G part (J.erase l) := by
        exact_mod_cast ((card_le_card hcover).trans card_biUnion_le).trans (sum_le_sum h2)
    _ ≤ ∑ _l ∈ J, β * (1 + 2 * δ * r) * (k G part J : ℝ) := sum_le_sum h3
    _ = #J * (β * (1 + 2 * δ * r)) * k G part J := by
        rw [sum_const, nsmul_eq_mul]
        ring
end Montgomery
