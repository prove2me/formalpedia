-- Prove2me | solution 1 for PrimeGaps.greedy_cover
-- status  : ACCEPTED   (prove)
-- author  : @adnan.ahmad
-- created : 2026-12-19T00:50:31.515396+00:00
-- url     : https://prove2.me/submissions/d13d41ba-c6d0-4eb2-9142-31b0b6363dc7

import Definitions.hex_22.hex_4a.Def_AhmadPrecedingGapBasics

set_option autoImplicit false
section
/-! Difference-set transfer and quantitative lower density.
The uniform inequality with a fixed error D implies the stated lower
Banach density without any interchange of limits. -/
namespace PrimeGaps
open Finset
variable {E T : ℕ → Prop} {r q : ℕ}

















/-- If no small cover exists, greedy insertion produces an independent
set of size r. The invariant ensures that the least uncovered point is new
and lies strictly to the right of all earlier points. -/
theorem greedy_cover (h : DeltaStar r E) :
    ∃ F : Finset ℕ, F.card < r ∧ ∀ n, CoversAt E F n := by
  classical
  by_contra! no
  have build (k : ℕ) (hk : k ≤ r) :
      ∃ F : Finset ℕ, F.card = k ∧ Independent E F ∧
        ∀ n, ¬ CoversAt E F n → ∀ f ∈ F, f < n := by
    induction k with
    | zero => exact ⟨∅, rfl, by simp [Independent], by simp⟩
    | succ k ih =>
      obtain ⟨F,hF,hi,hu⟩ := ih (by omega)
      have ex := no F (by omega)
      let m := Nat.find ex
      have hm : ¬ CoversAt E F m := Nat.find_spec ex
      have out : m ∉ F := fun hf => (lt_irrefl m) (hu m hm m hf)
      refine ⟨insert m F, by rw [card_insert_of_notMem out,hF], ?_, ?_⟩
      · intro x hx y hy hxy he
        rcases mem_insert.mp hx with rfl|hx
        · rcases mem_insert.mp hy with rfl | hy
          · omega
          · exact not_lt_of_ge hxy.le (hu _ hm y hy)
        rcases mem_insert.mp hy with rfl|hy
        · exact hm ⟨x,hx,hxy.le,Or.inr he⟩
        · exact hi x hx y hy hxy he
      · intro n hn f hf
        have hno : ¬ CoversAt E F n := by
          rintro ⟨g,hg,hgn,he⟩
          exact hn ⟨g,mem_insert_of_mem hg,hgn,he⟩
        rcases mem_insert.mp hf with rfl | hf
        · have hl := Nat.find_min' ex hno
          exact lt_of_le_of_ne hl (fun he =>
            hn ⟨_,mem_insert_self _ _,he.le,Or.inl he⟩)
        · exact hu n hno f hf
  obtain ⟨F,hF,hi,_⟩ := build r le_rfl
  have hc : (F.image (fun i : ℕ => (i : ℤ))).card = r := by
    rw [card_image_of_injective _ (fun x y e => by omega),hF]
  obtain ⟨x,hx,y,hy,hl,he⟩ := h _ hc
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  rw [show ((v:ℤ) - (u:ℤ)).toNat = v - u by omega] at he
  exact hi u hu v hv (by omega) he














end PrimeGaps
end

theorem solution : ∀ {E : ℕ → Prop} {r : ℕ}, PrimeGaps.DeltaStar r E → ∃ F, F.card < r ∧ ∀ (n : ℕ), PrimeGaps.CoversAt E F n := @PrimeGaps.greedy_cover
