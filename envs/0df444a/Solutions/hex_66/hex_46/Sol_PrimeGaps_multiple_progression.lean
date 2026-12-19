-- Prove2me | solution 1 for PrimeGaps.multiple_progression
-- status  : ACCEPTED   (prove)
-- author  : @adnan.ahmad
-- created : 2026-12-19T00:52:31.779105+00:00
-- url     : https://prove2.me/submissions/40042677-31fc-4ed0-a432-081b4e840e2c

import Definitions.hex_22.hex_4a.Def_AhmadPrecedingGapBasics
import Theorems.hex_b2.hex_18.Thm_PrimeGaps_density_transfer
import Theorems.hex_6f.hex_e5.Thm_PrimeGaps_meets_of_DHL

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






















end PrimeGaps
end

section
/-! The analytic input is *a parameter*. It is the common-leading-coefficient
statement for admissible linear forms, not merely a bounded-gap assertion
for translates of a tuple. The conclusion uses actual consecutive primes. -/
namespace PrimeGaps
open Finset
variable {s : Finset ℤ} {k : ℕ}





















private theorem prime_gap_bounds (hL : DHL 50) {q r : ℕ} (ht : Threshold q r) :
    DeltaStar r (scaled PreGap q) ∧
    (∀ N, N / (r-1) ≤ (window (scaled PreGap q) 0 N).card) ∧
    UniformBound (scaled PreGap q) (r-1) :=
  density_transfer (meets_of_DHL hL) ht

end PrimeGaps
end

section
/-! A direct Ramsey argument gives the progression corollary with
the additional restriction that the first term equals the step. -/
namespace PrimeGaps
open Finset



private theorem AllDiff.restrict {E : ℕ → Prop} {s t : Finset ℤ}
    (h : AllDiff E s) (ht : t ⊆ s) : AllDiff E t :=
  fun x hx y hy => h x (ht hx) y (ht hy)

private theorem AllDiff.prepend {E : ℕ → Prop} {t : Finset ℤ} {a : ℤ}
    (h : AllDiff E t) (ha : ∀ x ∈ t, a < x ∧ E (x-a).toNat) :
    AllDiff E (insert a t) := by
  intro x hx y hy hxy
  rcases mem_insert.mp hx with hx | hx <;> rcases mem_insert.mp hy with hy | hy
  · omega
  · subst x
    exact (ha y hy).2
  · have := (ha x hx).1
    omega
  · exact h x hx y hy hxy

/-- Elementary upper bound on the two-colour Ramsey number. -/
private theorem red_blue (E : ℕ → Prop) (m n : ℕ) (s : Finset ℤ)
    (hs : 2^(m+n) ≤ s.card) :
    (∃ t ⊆ s, t.card = m ∧ AllDiff E t) ∨
    (∃ t ⊆ s, t.card = n ∧ AllDiff (fun d => ¬ E d) t) := by
  classical
  induction m generalizing n s with
  | zero => exact Or.inl ⟨∅,empty_subset _,rfl,by simp [AllDiff]⟩
  | succ m ih =>
    induction n generalizing s with
    | zero => exact Or.inr ⟨∅,empty_subset _,rfl,by simp [AllDiff]⟩
    | succ n jh =>
      have hn : s.Nonempty := card_pos.mp (lt_of_lt_of_le (by exact pow_pos (by decide) _) hs)
      obtain ⟨a,ha,hmin⟩ := s.exists_min_image (fun z => z) hn
      let S := s.erase a
      let R := S.filter (fun y => E (y-a).toNat)
      let B := S \ R
      have rs : R ⊆ S := filter_subset _ _
      have bs : B ⊆ S := sdiff_subset
      have ss : S ⊆ s := erase_subset _ _
      have bigger (y : ℤ) (hy : y ∈ S) : a < y :=
        lt_of_le_of_ne (hmin _ (ss hy)) (mem_erase.mp hy).1.symm
      by_cases big : 2^(m+(n+1)) ≤ R.card
      · rcases ih (n+1) R big with ⟨t,ht,htc,htE⟩ | ⟨t,ht,htc,htE⟩
        · have out : a ∉ t := fun h => (bigger a (rs (ht h))).ne rfl
          exact Or.inl ⟨insert a t, insert_subset ha (ht.trans (rs.trans ss)),
            by rw [card_insert_of_notMem out,htc],
            htE.prepend (fun y hy => ⟨bigger _ (rs (ht hy)),(mem_filter.mp (ht hy)).2⟩)⟩
        · exact Or.inr ⟨t,ht.trans (rs.trans ss),htc,htE⟩
      · have hb : 2^(m+1+n) ≤ B.card := by
          have card : B.card = S.card - R.card := card_sdiff_of_subset rs
          have c : S.card = s.card - 1 := card_erase_of_mem ha
          rw [show m+1+(n+1) = m+(n+1)+1 by omega, pow_succ] at hs
          rw [show m+1+n = m+(n+1) by omega]
          omega
        rcases jh B hb with ⟨t,ht,htc,htE⟩ | ⟨t,ht,htc,htE⟩
        · exact Or.inl ⟨t,ht.trans (bs.trans ss),htc,htE⟩
        · have out : a ∉ t := fun h => (bigger a (bs (ht h))).ne rfl
          refine Or.inr ⟨insert a t, insert_subset ha (ht.trans (bs.trans ss)),
            by rw [card_insert_of_notMem out,htc], htE.prepend ?_⟩
          intro y hy
          have he := mem_sdiff.mp (ht hy)
          exact ⟨bigger _ he.1,fun e => he.2 (mem_filter.mpr ⟨he.1,e⟩)⟩

private theorem scaled_star {r : ℕ} {E : ℕ → Prop} (h : DeltaStar r E) {q : ℕ}
    (hq : 0 < q) : DeltaStar r (scaled E q) := by
  intro s hs
  obtain ⟨x,hx,y,hy,hl,hT⟩ := h (dilate q s) ((card_dilate hq s).trans hs)
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  have huv := lt_of_mul_lt_mul_left hl (Int.natCast_nonneg q)
  rw [sub_dilate q huv] at hT
  exact ⟨u,hu,v,hv,huv,hT⟩

private theorem simultaneous {r : ℕ} {E : ℕ → Prop} (h : DeltaStar r E) (k n : ℕ) :
    ∃ s : Finset ℤ, s.card = n ∧ ∀ j : ℕ, 1 ≤ j → j ≤ k → AllDiff (scaled E j) s := by
  induction k generalizing n with
  | zero =>
    refine ⟨(range n).image (fun i : ℕ => (i:ℤ)),?_,fun j hj h0 => by omega⟩
    rw [card_image_of_injective _ (fun x y e => by omega),card_range]
  | succ k ih =>
    obtain ⟨s,hc,hold⟩ := ih (2^(n+r))
    rcases red_blue (scaled E (k+1)) n r s hc.ge with ⟨t,ht,hc',hnew⟩|⟨t,_,hc',hno⟩
    · refine ⟨t,hc',?_⟩
      intro j hj hle
      rcases lt_or_eq_of_le hle with hl|rfl
      · exact (hold j hj (by omega)).restrict ht
      · exact hnew
    · obtain ⟨x,hx,y,hy,hl,he⟩ := scaled_star h (by omega : 0 < k+1) t hc'
      exact (hno x hx y hy hl he).elim

private theorem initial_multiples {r : ℕ} {E : ℕ → Prop} (h : DeltaStar r E) (k : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ j : ℕ, 1 ≤ j → j ≤ k → E (j*d) := by
  obtain ⟨s,hc,he⟩ := simultaneous h k 2
  obtain ⟨y,hy,x,hx,hne⟩ := Finset.one_lt_card.mp (show 1 < s.card by omega)
  rcases lt_or_gt_of_ne hne with hxy|hxy
  · exact ⟨(x-y).toNat,by omega,fun j hj hk => he j hj hk y hy x hx hxy⟩
  · exact ⟨(y-x).toNat,by omega,fun j hj hk => he j hj hk x hx y hy hxy⟩

/-- For each k there is a positive multiple D of 6 for which all of
D, 2D, ..., kD occur after arbitrarily large prime gaps. -/
theorem multiple_progression (sieve : DHL 50) (k : ℕ) :
    ∃ D : ℕ, 0 < D ∧ 6 ∣ D ∧ ∀ j : ℕ, 1 ≤ j → j ≤ k → PreGap (j*D) := by
  obtain ⟨d,hd,h⟩ := initial_multiples
    (prime_gap_bounds sieve (q:=6) (r:=99) (by unfold Threshold; decide)).1 k
  refine ⟨6*d,by omega,dvd_mul_right _ _,?_⟩
  intro j hj hk
  rw [show j*(6*d) = 6*(j*d) by ring]
  exact h j hj hk

end PrimeGaps
end

theorem solution : PrimeGaps.DHL 50 → ∀ (k : ℕ), ∃ D, 0 < D ∧ 6 ∣ D ∧ ∀ (j : ℕ), 1 ≤ j → j ≤ k → PrimeGaps.PreGap (j * D) := @PrimeGaps.multiple_progression
