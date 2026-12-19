-- Prove2me | solution 1 for PrimeGaps.density_transfer
-- status  : ACCEPTED   (prove)
-- author  : @adnan.ahmad
-- created : 2026-12-19T00:53:01.401134+00:00
-- url     : https://prove2.me/submissions/283a8189-18ed-4604-90c5-e5f8969a9d59

import Definitions.hex_22.hex_4a.Def_AhmadPrecedingGapBasics
import Theorems.hex_42.hex_91.Thm_PrimeGaps_extraction
import Theorems.hex_ba.hex_c9.Thm_PrimeGaps_greedy_cover

set_option autoImplicit false
section
/-! Common definitions. A finite set of integers has no repeated entries.
Residues are represented by natural numbers from 0 to p - 1. -/
namespace PrimeGaps
open Finset













private theorem card_dilate {q : ℕ} (hq : 0 < q) (s : Finset ℤ) :
    (dilate q s).card = s.card := by
  apply card_image_of_injective
  exact fun _ _ h => mul_left_cancel₀ (show (q : ℤ) ≠ 0 by omega) h

end PrimeGaps
end

section
/-! Extracting 50 admissible offsets from arbitrary integer sets.
The continuation in each step handles every subset of the new size. -/
namespace PrimeGaps
open Finset
variable {s : Finset ℤ} {m n p q : ℕ} {ps : List ℕ}



































private theorem Threshold.pos {r : ℕ} (h : Threshold q r) : 0 < q ∧ 1 < r := by
  unfold Threshold at h
  omega





end PrimeGaps
end

section
/-! Difference-set transfer and quantitative lower density.
The uniform inequality with a fixed error D implies the stated lower
Banach density without any interchange of limits. -/
namespace PrimeGaps
open Finset
variable {E T : ℕ → Prop} {r q : ℕ}









private theorem sub_dilate {x y : ℤ} (q : ℕ) (h : x < y) :
    ((q : ℤ)*y - (q : ℤ)*x).toNat = q * (y-x).toNat := by
  rw [← mul_sub]
  have e : y - x = ((y-x).toNat : ℤ) := by omega
  conv => lhs; rw [e, ← Int.natCast_mul, Int.toNat_natCast]

private theorem transfer (h : Meets 50 T) (thr : Threshold q r) : DeltaStar r (scaled T q) := by
  intro s hs
  obtain ⟨b,hb,hc,ha⟩ := extraction thr hs
  obtain ⟨x,hx,y,hy,hl,hT⟩ := h (dilate q b) ((card_dilate thr.pos.1 b).trans hc) ha
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  have huv : u < v := lt_of_mul_lt_mul_left hl (by exact Int.natCast_nonneg q)
  rw [sub_dilate q huv] at hT
  exact ⟨u,hb hu,v,hb hv,huv,hT⟩









private theorem mem_window {n b L : ℕ} : n ∈ window E b L ↔ (b < n ∧ n ≤ b+L) ∧ E n := by
  classical
  simp only [window, mem_filter, mem_Ioc]

private theorem count_image_add {F W U : Finset ℕ}
    (h : ∀ n ∈ U, ∃ f ∈ F, ∃ w ∈ W, f+w=n) :
    U.card ≤ F.card * W.card := by
  have hs : U ⊆ (F ×ˢ W).image (fun t => t.1 + t.2) := by
    intro n hn
    obtain ⟨f,hf,w,hw,e⟩ := h n hn
    exact mem_image.mpr ⟨(f,w), mem_product.mpr ⟨hf,hw⟩, e⟩
  exact (card_le_card hs).trans (card_image_le.trans (card_product F W).le)

private theorem initial_bound (h : DeltaStar r E) (hr : 1 < r) (N : ℕ) :
    N / (r-1) ≤ (window E 0 N).card := by
  obtain ⟨F,hc,hcov⟩ := greedy_cover h
  have hh : (range (N+1)).card ≤ F.card * (insert 0 (window E 0 N)).card := by
    apply count_image_add
    intro n hn
    have := mem_range.mp hn
    obtain ⟨f,hf,hle,he⟩ := hcov n
    refine ⟨f,hf,n-f,?_,by omega⟩
    rcases he with he | he
    · exact mem_insert.mpr (Or.inl (by omega))
    · by_cases eq : f = n
      · exact mem_insert.mpr (Or.inl (by omega))
      · exact mem_insert.mpr (Or.inr (mem_window.mpr ⟨by omega,he⟩))
  rw [card_range] at hh
  have hi := hh.trans (Nat.mul_le_mul (show F.card ≤ r-1 by omega)
    (card_insert_le 0 (window E 0 N)))
  rw [Nat.mul_comm] at hi
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0 < r-1)).mpr hi)



private theorem uniform_bound (h : DeltaStar r E) : UniformBound E (r-1) := by
  obtain ⟨F,hc,hcov⟩ := greedy_cover h
  obtain ⟨D,hD⟩ := F.exists_nat_subset_range
  refine ⟨D,fun b L => ?_⟩
  have hcnt : (Ioc (b+D) (b+L)).card ≤ F.card * (window E b L).card := by
    apply count_image_add
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    obtain ⟨f,hf,hfn,he⟩ := hcov n
    have hf' := mem_range.mp (hD hf)
    exact ⟨f,hf,n-f,mem_window.mpr ⟨by omega,he.resolve_left (by omega)⟩,by omega⟩
  rw [Nat.card_Ioc] at hcnt
  have hh := hcnt.trans (Nat.mul_le_mul_right _ (show F.card ≤ r-1 by omega))
  omega

theorem density_transfer (h : Meets 50 T) (thr : Threshold q r) :
    DeltaStar r (scaled T q) ∧
    (∀ N, N / (r-1) ≤ (window (scaled T q) 0 N).card) ∧
    UniformBound (scaled T q) (r-1) := by
  have hs := transfer h thr
  exact ⟨hs, initial_bound hs thr.pos.2, uniform_bound hs⟩
end PrimeGaps
end

theorem solution : ∀ {T : ℕ → Prop} {r q : ℕ},
  PrimeGaps.Meets 50 T →
    PrimeGaps.Threshold q r →
      PrimeGaps.DeltaStar r (PrimeGaps.scaled T q) ∧
        (∀ (N : ℕ), N / (r - 1) ≤ (PrimeGaps.window (PrimeGaps.scaled T q) 0 N).card) ∧
          PrimeGaps.UniformBound (PrimeGaps.scaled T q) (r - 1) := @PrimeGaps.density_transfer
