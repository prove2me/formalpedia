-- Prove2me | solution 1 for PrimeGaps.isolation
-- status  : ACCEPTED   (prove)
-- author  : @adnan.ahmad
-- created : 2026-12-19T00:52:56.990726+00:00
-- url     : https://prove2.me/submissions/53f4c7eb-98f2-4779-adfa-225bc613c7d2

import Definitions.hex_22.hex_4a.Def_AhmadPrecedingGapBasics
import Theorems.hex_1b.hex_25.Thm_PrimeGaps_screen

set_option autoImplicit false
section
/-! The analytic input is *a parameter*. It is the common-leading-coefficient
statement for admissible linear forms, not merely a bounded-gap assertion
for translates of a tuple. The conclusion uses actual consecutive primes. -/
namespace PrimeGaps
open Finset
variable {s : Finset ℤ} {k : ℕ}











/-- If a finite collection of witnesses works at arbitrarily high levels,
one witness works at arbitrarily high levels. -/
private theorem cofinal_choice {α : Type*} (F : Finset α) (R : α → ℕ → Prop)
    (h : ∀ n : ℕ, ∃ a ∈ F, R a n) :
    ∃ a ∈ F, ∀ b : ℕ, ∃ n ≥ b, R a n := by
  classical
  by_contra! hno
  have bound (T : Finset α) (hs : T ⊆ F) :
      ∃ L : ℕ, ∀ n ≥ L, ∀ a ∈ T, ¬ R a n := by
    induction T using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert x T _ ih =>
      obtain ⟨m,hm⟩ := hno x (hs (mem_insert_self _ _))
      obtain ⟨l,hl⟩ := ih (fun _ hx => hs (mem_insert_of_mem hx))
      refine ⟨max l m,?_⟩
      intro n hn a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact hm n (by omega)
      · exact hl n (by omega) a ha
  obtain ⟨L,hL⟩ := bound F Subset.rfl
  obtain ⟨a,ha,hr⟩ := h L
  exact hL L le_rfl a ha hr



/-- A single fixed prime pattern, simultaneously for every finite margin,
with unboundedly many translates for each margin. -/
theorem isolation (hL : DHL k) (hs : s.card = k) (ha : Admissible s)
    {lo hi : ℤ} (hbounds : ∀ a ∈ s, lo ≤ a ∧ a ≤ hi) :
    ∃ B ⊆ s, B ⊆ Icc lo hi ∧ (∃ u ∈ B, ∃ v ∈ B, u < v) ∧
      ∀ (M : ℕ) (Y : ℤ), ∃ x : ℤ, Y ≤ x ∧ Block B lo hi x M := by
  classical
  let R (B : Finset ℤ) (n : ℕ) := (∃ u ∈ B, ∃ v ∈ B, u < v) ∧
      ∃ x : ℤ, (n:ℤ) ≤ x ∧ Block B lo hi x n
  have solv (n : ℕ) : ∃ B ∈ s.powerset, R B n := by
    let F := Icc (lo-(n:ℤ)) (hi+n) \ s
    obtain ⟨q,b,L,hq,hc,hw⟩ := screen ha F (fun _ he => (mem_sdiff.mp he).2)
    obtain ⟨t,ht,u,hu,v,hv,huv,hpu,hpv⟩ := hL s q b hs hq hc (max 0 (max L (n:ℤ) - b))
    let x := (q:ℤ)*t+b
    have hmul := mul_le_mul_of_nonneg_right (by omega : (1:ℤ) ≤ q) (by omega : 0 ≤ t)
    rw [one_mul] at hmul
    have hx : L ≤ x ∧ (n:ℤ) ≤ x := by unfold x; omega
    let B := s.filter (fun a => ZPrime (x+a))
    refine ⟨B,mem_powerset.mpr (filter_subset _ _),
      ⟨u,mem_filter.mpr ⟨hu,hpu⟩,v,mem_filter.mpr ⟨hv,hpv⟩,huv⟩,x,hx.2,?_⟩
    intro e he1 he2
    constructor
    · intro he
      refine mem_filter.mpr ⟨?_,he⟩
      by_contra hne
      exact hw t hx.1 e (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨he1,he2⟩,hne⟩) he
    · exact fun he => (mem_filter.mp he).2
  obtain ⟨B,hB,hco⟩ := cofinal_choice s.powerset R solv
  obtain ⟨_,_,hpair,_⟩ := hco 0
  refine ⟨B,mem_powerset.mp hB,fun a ha => mem_Icc.mpr (hbounds a (mem_powerset.mp hB ha)),hpair,?_⟩
  intro M Y
  obtain ⟨n,hn,_,x,hx,hbl⟩ := hco (max M Y.toNat)
  refine ⟨x,by omega,?_⟩
  intro e he1 he2
  exact hbl e (by omega) (by omega)







end PrimeGaps
end

theorem solution : ∀ {s : Finset ℤ} {k : ℕ},
  PrimeGaps.DHL k →
    s.card = k →
      PrimeGaps.Admissible s →
        ∀ {lo hi : ℤ},
          (∀ a ∈ s, lo ≤ a ∧ a ≤ hi) →
            ∃ B ⊆ s,
              B ⊆ Finset.Icc lo hi ∧
                (∃ u ∈ B, ∃ v ∈ B, u < v) ∧ ∀ (M : ℕ) (Y : ℤ), ∃ x, Y ≤ x ∧ PrimeGaps.Block B lo hi x M := @PrimeGaps.isolation
