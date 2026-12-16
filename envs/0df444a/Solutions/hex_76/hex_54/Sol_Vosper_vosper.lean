-- Prove2me | solution 1 for Vosper.vosper
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T08:11:46.236198+00:00
-- url     : https://prove2.me/submissions/ac21618c-1457-4831-ae60-5c481b4e2af4

import Mathlib.Combinatorics.Additive.CauchyDavenport
import Definitions.hex_12.hex_18.Def_Vosper

/-! Vosper's theorem in a cyclic group of prime order, via minimal fragments. -/
open Finset Pointwise

namespace Vosper
variable {p : ℕ} [hp : Fact p.Prime] {A B C : Finset (ZMod p)}

private def Critical (A B : Finset (ZMod p)) : Prop :=
  2 ≤ #A ∧ 2 ≤ #B ∧ #(A + B) + 1 = #A + #B ∧ #(A + B) + 2 ≤ p

omit hp in
private lemma flipPair (h : Critical A B) : Critical B A := by
  unfold Critical at *
  rw [add_comm B A, add_comm B.card]
  exact ⟨h.2.1, h.1, h.2.2⟩

private lemma lower (ha : 2 ≤ #A) (hb : 2 ≤ #B) (ht : #(A + B) < p) :
    #A + #B ≤ #(A + B) + 1 := by
  have := ZMod.cauchy_davenport hp.out
    (card_pos.mp (show 0 < #A by omega)) (card_pos.mp (show 0 < #B by omega))
  omega

private def Atom (A B : Finset (ZMod p)) : Prop :=
  Critical A B ∧ ∀ C, Critical A C → #B ≤ #C

private lemma chooseAtom (h : Critical A B) : ∃ C, Atom A C := by
  classical
  let F := univ.filter (Critical A)
  obtain ⟨C,hC,hm⟩ := F.exists_min_image card ⟨B, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  exact ⟨C, (mem_filter.mp hC).2, fun D hd => hm D (mem_filter.mpr ⟨mem_univ _,hd⟩)⟩

-- The negative exterior is another fragment, so it is at least as large as the atom.
private lemma exterior (h : Atom A B) : #B + #(A + B) ≤ p := by
  obtain ⟨⟨ha,hb,he,ht⟩,hm⟩ := h
  let D := -((A + B)ᶜ)
  have hd : #D = p - #(A + B) := by simp [D, card_compl, ZMod.card]
  have sub : A + D ⊆ (-B)ᶜ := by
    intro x hx
    obtain ⟨a,ha',d,hd',rfl⟩ := mem_add.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_neg.mp hd'
    apply mem_compl.mpr
    intro hn
    obtain ⟨b,hb',eq⟩ := mem_neg.mp hn
    apply mem_compl.mp hy
    refine mem_add.mpr ⟨a,ha',b,hb',?_⟩
    rw [← sub_eq_add_neg] at eq
    rw [eq_comm, sub_eq_iff_eq_add] at eq
    rw [eq, add_assoc, add_comm y, ← add_assoc, neg_add_cancel, zero_add]
  have hu := card_le_card sub
  rw [card_compl, ZMod.card, card_neg] at hu
  have hl := lower ha (show 2 ≤ #D by omega) (by omega)
  have := hm D ⟨ha, by omega, by omega, by omega⟩
  omega

omit hp in
private lemma translate (h : Critical A B) (x : ZMod p) : Critical A (B + {x}) := by
  unfold Critical
  rw [← add_assoc, card_add_singleton, card_add_singleton]
  exact h

private lemma overlap (h : Atom A B) (g : Critical A C) (hc : #C = #B)
    (hi : 2 ≤ #(B ∩ C)) : B = C := by
  have hex := exterior h
  obtain ⟨⟨ha,hb,he,ht⟩,hm⟩ := h
  obtain ⟨_,_,ge,gt⟩ := g
  have sub : A + (B ∩ C) ⊆ (A + B) ∩ (A + C) :=
    subset_inter (add_subset_add (Subset.refl _) inter_subset_left)
      (add_subset_add (Subset.refl _) inter_subset_right)
  have hs := card_le_card sub
  have hi' := card_le_card (inter_subset_left (s₁ := A + B) (s₂ := A + C))
  have hl := lower ha hi (by omega)
  have hu := card_union_add_card_inter (A + B) (A + C)
  rw [← add_union] at hu
  have hb' := card_le_card (show B ⊆ B ∪ C from subset_union_left)
  have hl' := lower ha (show 2 ≤ #(B ∪ C) by omega) (by omega)
  have := card_union_add_card_inter B C
  have hm' := hm (B ∩ C) ⟨ha, hi, by omega, by omega⟩
  have eq : B ∩ C = B := eq_of_subset_of_card_le inter_subset_left hm'
  exact eq_of_subset_of_card_le (eq ▸ (show B ∩ C ⊆ C from inter_subset_right)) hc.le


private lemma sparse (h : Atom A B) {x y : ZMod p} (hne : x ≠ y) :
    #((B + {x}) ∩ (B + {y})) ≤ 1 := by
  by_contra! hi
  have hx : Atom A (B + {x}) :=
    ⟨translate h.1 x, by rw [card_add_singleton]; exact h.2⟩
  have eq := overlap hx (translate h.1 y) (by simp) hi
  have he : B + {x,y} = B + {y} := by
    rw [show ({x,y} : Finset (ZMod p)) = {x} ∪ {y} by ext; simp, add_union, eq, union_idempotent]
  obtain ⟨ha,hb,hs,ht⟩ := h.1
  have hl := lower hb (card_pair hne).ge (by rw [he, card_add_singleton]; omega)
  rw [he, card_add_singleton, card_pair hne] at hl
  omega

private lemma twoShifts (h : Atom A B) (g : Critical B C)
    {x y : ZMod p} (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) :
    #B ≤ #C ∧ (#C ≤ #B → B + C ⊆ (B + {x}) ∪ (B + {y})) := by
  have sub : (B + {x}) ∪ (B + {y}) ⊆ B + C :=
    union_subset (add_subset_add (Subset.refl _) (singleton_subset_iff.mpr hx))
      (add_subset_add (Subset.refl _) (singleton_subset_iff.mpr hy))
  have hu := card_union_add_card_inter (B + {x}) (B + {y})
  rw [card_add_singleton, card_add_singleton] at hu
  have hi := sparse h hne
  have hs := card_le_card sub
  have he := g.2.2.1
  exact ⟨by omega, fun hle => (eq_of_subset_of_card_le sub (by omega)).symm.subset⟩

-- Compare the atom with a second atom chosen for it. Two shifts fill the sumset.
private lemma atomTwo (h : Atom A B) : #B = 2 := by
  obtain ⟨C,g⟩ := chooseAtom (flipPair h.1)
  have hb := h.1.2.1
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp hb
  have hcb := (twoShifts g (flipPair g.1) hu hv huv).1
  by_contra hn
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ :=
    two_lt_card.mp (show 2 < #C by
      obtain ⟨a,ha,b,hb',hab⟩ := one_lt_card.mp g.1.2.1
      have := (twoShifts h g.1 ha hb' hab).1
      omega)
  have cover := (twoShifts h g.1 hx hy hxy).2 hcb
  have sub : B + {z} ⊆ ((B + {x}) ∩ (B + {z})) ∪ ((B + {y}) ∩ (B + {z})) := by
    intro w hw
    have hw' := cover (add_subset_add (Subset.refl B) (singleton_subset_iff.mpr hz) hw)
    simp only [mem_union,mem_inter] at *
    exact hw'.imp (fun e => ⟨e,hw⟩) (fun e => ⟨e,hw⟩)
  have bound := (card_le_card sub).trans (card_union_le _ _)
  rw [card_add_singleton] at bound
  have := sparse h hxz
  have := sparse h hyz
  omega



variable {d : ZMod p}

private def grow (S : Finset (ZMod p)) (d : ZMod p) := S ∪ (S + {d})

omit hp in
private lemma step (a d : ZMod p) (n : ℕ) :
    progression a d (n + 1 + 1) = grow (progression a d (n + 1)) d := by
  ext x
  simp only [progression, grow, mem_union, mem_add, mem_singleton, mem_image, mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    cases i with
    | zero => exact Or.inl ⟨0, by omega, rfl⟩
    | succ i =>
      exact Or.inr ⟨_, ⟨i, by omega, rfl⟩, d, rfl, by rw [succ_nsmul, add_assoc]⟩
  · rintro (⟨i,hi,rfl⟩ | ⟨_,⟨i,hi,rfl⟩,_,rfl,rfl⟩)
    · exact ⟨i,by omega,rfl⟩
    · exact ⟨i+1,by omega,by rw [succ_nsmul, add_assoc]⟩

private lemma growth (hd : d ≠ 0) (ha : A.Nonempty) (ht : #A < p) :
    #A < #(grow A d) := by
  have h := ZMod.cauchy_davenport hp.out ha (show ({d,0} : Finset (ZMod p)).Nonempty by simp)
  rw [card_pair hd, show ({d,0} : Finset (ZMod p)) = {d} ∪ {0} by ext; simp,
    add_union, singleton_zero, add_zero, union_comm] at h
  unfold grow
  omega

-- There is just one possible start. Each step removes at least one uncovered term.
private lemma recover (hd : d ≠ 0) (ha : 2 ≤ #A) (ht : #A < p)
    (he : #(grow A d) = #A + 1) : ∃ a, A = progression a d #A := by
  have hu := card_union_add_card_inter A (A + {d})
  rw [card_add_singleton] at hu
  unfold grow at he
  have hs := card_sdiff_add_card_inter A (A + {d})
  obtain ⟨a,hsingle⟩ := card_eq_one.mp (show #(A \ (A + {d})) = 1 by omega)
  have hstart : a ∈ A := (mem_sdiff.mp (hsingle.symm ▸ mem_singleton_self a :
    a ∈ A \ (A + {d}))).1
  have bound (n : ℕ) (hn : n + 1 ≤ #A) :
      #(A \ progression a d (n+1)) + (n+1) ≤ #A := by
    induction n with
    | zero =>
      have hsub : progression a d 1 ⊆ A := by simpa [progression] using hstart
      rw [card_sdiff_of_subset hsub]
      rw [show #(progression a d 1) = 1 by simp [progression]]
      omega
    | succ n ih =>
      specialize ih (by omega)
      let P := progression a d (n+1)
      let R := A \ P
      have hr : #R + (n+1) ≤ #A := ih
      rw [step]
      have sub : A \ grow P d ⊆ R ∩ (R + {d}) := by
        intro x hx
        obtain ⟨hx,hnx⟩ := mem_sdiff.mp hx
        simp only [grow,mem_union,not_or] at hnx
        refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨hx,hnx.1⟩,?_⟩
        have hpred : x ∈ A + {d} := by
          by_contra hno
          have hxa : x ∈ A \ (A + {d}) := mem_sdiff.mpr ⟨hx,hno⟩
          rw [hsingle,mem_singleton] at hxa
          exact hnx.1 (mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp [hxa]⟩)
        obtain ⟨y,hy,z,hz,rfl⟩ := mem_add.mp hpred
        exact add_mem_add (mem_sdiff.mpr ⟨hy,fun h => hnx.2 (add_mem_add h hz)⟩) hz
      have hc := card_le_card sub
      change #(A \ grow P d) + _ ≤ _
      by_cases h : R.Nonempty
      · have hg := growth hd h (by omega)
        unfold grow at hg
        have hi := card_union_add_card_inter R (R + {d})
        rw [card_add_singleton] at hi
        omega
      · rw [not_nonempty_iff_eq_empty.mp h, empty_inter, card_empty] at hc
        omega
  have hlast := bound (#A - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ #A)] at hlast
  have sub : A ⊆ progression a d #A := sdiff_eq_empty_iff_subset.mp
    (card_eq_zero.mp (by omega))
  exact ⟨a, eq_of_subset_of_card_le sub (card_image_le.trans (card_range _).le)⟩


-- Each extra term of the progression costs at least one new sum before saturation.
private lemma accumulated (hd : d ≠ 0) (hb : B.Nonempty) (a : ZMod p) (n : ℕ)
    (ht : #(B + progression a d (n+2)) < p) :
    #(grow B d) + n ≤ #(B + progression a d (n+2)) := by
  induction n with
  | zero =>
    rw [step a d 0, show progression a d 1 = {a} by simp [progression]]
    unfold grow
    rw [add_union, ← add_assoc, add_right_comm B, ← union_add, card_add_singleton, add_zero]
  | succ n ih =>
    let S := B + progression a d (n+2)
    have eq : B + progression a d (n+1+2) = grow S d := by
      rw [step a d (n+1)]
      unfold grow S
      rw [add_union, add_assoc B]
    rw [eq] at ht ⊢
    have hs : #S < p := lt_of_le_of_lt (card_le_card subset_union_left) ht
    have hn : S.Nonempty := by
      obtain ⟨b,hb⟩ := hb
      exact ⟨_, add_mem_add hb (mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩)⟩
    have h := growth hd hn hs
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hs) h)

end Vosper

open Vosper

/-- Vosper's inverse theorem for the nonsaturated equality case of Cauchy–Davenport. -/
theorem solution {p : ℕ} [hp : Fact p.Prime] {A B : Finset (ZMod p)} (ha : 2 ≤ #A) (hb : 2 ≤ #B)
    (he : #(A + B) = #A + #B - 1) (ht : #(A + B) + 2 ≤ p) :
    ∃ d : ZMod p, d ≠ 0 ∧ ∃ a b, A = Vosper.progression a d #A ∧ B = Vosper.progression b d #B := by
  obtain ⟨C,h⟩ := chooseAtom (show Critical A B from ⟨ha,hb,by omega,ht⟩)
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp (atomTwo h)
  let d := y - x
  have hd : d ≠ 0 := sub_ne_zero.mpr hxy.symm
  have eq : A + {x,y} = grow A d + {x} := by
    unfold grow
    rw [union_add, add_assoc, singleton_add_singleton, show d + x = y from sub_add_cancel y x,
      ← add_union, show ({x} ∪ {y} : Finset (ZMod p)) = {x,y} by ext; simp]
  have hc := h.1.2.2.1
  rw [eq,card_add_singleton,card_pair hxy] at hc
  obtain ⟨a,ea⟩ := recover hd ha (by omega) (by omega)
  have hn := card_pos.mp (show 0 < #B by omega)
  have hg := growth hd hn (by omega)
  have eq' : B + progression a d (#A - 2 + 2) = A + B := by
    rw [Nat.sub_add_cancel ha, ← ea, add_comm]
  have hl := accumulated hd hn a (#A - 2) (by rw [eq']; omega)
  rw [eq'] at hl
  obtain ⟨b,eb⟩ := recover hd hb (by omega) (by omega)
  exact ⟨d,hd,a,b,ea,eb⟩



