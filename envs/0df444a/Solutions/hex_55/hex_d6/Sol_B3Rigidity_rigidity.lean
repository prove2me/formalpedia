-- Prove2me | solution 1 for B3Rigidity.rigidity
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T08:17:04.144557+00:00
-- url     : https://prove2.me/submissions/eca76aad-dff4-4fc6-b315-6dae002f3ff1

import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Ring
import Definitions.hex_7b.hex_44.Def_B3Rigidity

/-! A sharp sumset gap for B₃ subsets of the integers. -/
namespace B3Rigidity
open Finset Pointwise


variable {A B C D : Finset ℤ} {x y : ℤ}

private lemma pair (h : IsB3 A) {a b c d : ℤ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (e : a + b = c + d) : a = c ∨ a = d := by
  have := h a ha b hb c hc c hc d hd c hc (by omega)
  omega

private lemma unpack {s : ℤ} (hs : s ∈ A + {x}) : ∃ a ∈ A, a + x = s := by
  simpa only [mem_add, mem_singleton, exists_eq_left] using hs

private lemma sparse (h : IsB3 A) (hne : x ≠ y) :
    #((A + {x}) ∩ (A + {y})) ≤ 1 := by
  apply card_le_one.mpr
  intro s hs t ht
  obtain ⟨a,ha,ea⟩ := unpack (mem_inter.mp hs).1
  obtain ⟨b,hb,eb⟩ := unpack (mem_inter.mp hs).2
  obtain ⟨c,hc,ec⟩ := unpack (mem_inter.mp ht).1
  obtain ⟨d,hd,ed⟩ := unpack (mem_inter.mp ht).2
  have := pair h ha hd hb hc (by omega)
  omega

-- Equivalence with the usual definition, including repeated elements.
private theorem isB3_iff : IsB3 A ↔
    ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ u ∈ A, ∀ v ∈ A, ∀ w ∈ A,
      x + y + z = u + v + w → List.Perm [x,y,z] [u,v,w] := by
  constructor
  · intro h x hx y hy z hz u hu v hv w hw he
    have aux (a b : ℤ) (ha : a ∈ A) (hb : b ∈ A) (e : y + z = a + b) :
        List.Perm [y,z] [a,b] := by
      rcases pair h hy hz ha hb e with rfl | rfl
      · rw [show z = b by omega]
      · rw [show z = a by omega]
        exact .swap _ _ _
    rcases h x hx y hy z hz u hu v hv w hw he with rfl | rfl | rfl
    · exact .cons _ (aux v w hv hw (by omega))
    · exact (.cons _ (aux u w hu hw (by omega)) : List.Perm [x,y,z] [x,u,w]).trans
        (.swap _ _ _)
    · exact (.cons _ (aux u v hu hv (by omega)) : List.Perm [x,y,z] [x,u,v]).trans
        ((List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _)))
  · intro h x hx y hy z hz u hu v hv w hw he
    have hm := (h x hx y hy z hz u hu v hv w hw he).mem_iff.mp
      (show x ∈ [x,y,z] by simp)
    simpa using hm

-- An outside translate meets the entire double sumset in at most one point.
private lemma outside (h : IsB3 A) (hc : C ⊆ A) (hx : x ∉ A) :
    #((A + {x}) ∩ (A + C)) ≤ 1 := by
  apply card_le_one.mpr
  intro s hs t ht
  obtain ⟨a,ha,ea⟩ := unpack (mem_inter.mp hs).1
  obtain ⟨b,hb,c,hc',eb⟩ := mem_add.mp (mem_inter.mp hs).2
  obtain ⟨u,hu,eu⟩ := unpack (mem_inter.mp ht).1
  obtain ⟨v,hv,w,hw,ev⟩ := mem_add.mp (mem_inter.mp ht).2
  have eq := h a ha v hv w (hc hw) u hu b hb c (hc hc') (by omega)
  rcases eq with e | e | e
  · omega
  · exact (hx ((show c = x by omega) ▸ hc hc')).elim
  · exact (hx ((show b = x by omega) ▸ hb)).elim

private lemma insertSum (A C : Finset ℤ) (x : ℤ) :
    A + insert x C = (A + {x}) ∪ (A + C) := by
  rw [← add_union, singleton_union]

-- Adding the translates indexed by a subset of A gives an exact count.
private theorem inside (h : IsB3 A) (hc : C ⊆ A) :
    2 * #(A + C) + #C * #C = 2 * #A * #C + #C := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert x C hx ih =>
    obtain ⟨ha,hs⟩ := insert_subset_iff.mp hc
    specialize ih hs
    have eq : (A + {x}) ∩ (A + C) = C + {x} := by
      ext s
      constructor
      · intro hm
        obtain ⟨a,ha',ea⟩ := unpack (mem_inter.mp hm).1
        obtain ⟨b,hb,c,hc',eb⟩ := mem_add.mp (mem_inter.mp hm).2
        have e := pair h ha ha' hb (hs hc') (by omega)
        have ne : x ≠ c := fun he => hx (he.symm ▸ hc')
        exact mem_add.mpr ⟨c,hc',x,mem_singleton_self _,by omega⟩
      · intro hm
        obtain ⟨c,hc',rfl⟩ := unpack hm
        exact mem_inter.mpr ⟨add_mem_add (hs hc') (mem_singleton_self _),
          by rw [add_comm c x]; exact add_mem_add ha hc'⟩
    have hu := card_union_add_card_inter (A + {x}) (A + C)
    rw [eq,card_add_singleton,card_add_singleton,← insertSum] at hu
    rw [card_insert_of_notMem hx, Nat.mul_add, Nat.mul_one, Nat.add_mul,
        Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega


private lemma otherShifts (h : IsB3 A) (hx : x ∉ D) :
    #((A + {x}) ∩ (A + D)) ≤ #D := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert y D hy ih =>
    simp only [mem_insert, not_or] at hx
    rw [insertSum, inter_union_distrib_left,card_insert_of_notMem hy]
    exact (card_union_le _ _).trans (by have := sparse h hx.1; specialize ih hx.2; omega)

private lemma extend (h : IsB3 A) (hc : C ⊆ A) (hd : ∀ x ∈ D, x ∉ A) :
    2 * #(A + C) + 2 * #A * #D ≤ 2 * #((A + C) ∪ (A + D)) + #D * #D + #D := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert x D hx ih =>
    specialize ih (fun y hy => hd y (mem_insert_of_mem hy))
    have hi : #((A + {x}) ∩ ((A + C) ∪ (A + D))) ≤ 1 + #D := by
      rw [inter_union_distrib_left]
      exact (card_union_le _ _).trans
        (Nat.add_le_add (outside h hc (hd x (mem_insert_self _ _))) (otherShifts h hx))
    have hu := card_union_add_card_inter (A + {x}) ((A + C) ∪ (A + D))
    rw [card_add_singleton] at hu
    rw [insertSum, union_left_comm, card_insert_of_notMem hx]
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
    omega

/-- A refined estimate for a core C inside A and a disjoint remainder D. -/
private theorem core_bound (h : IsB3 A) (hc : C ⊆ A) (hd : ∀ x ∈ D, x ∉ A)
    (hn : #C + #D = #A) :
    #A * (#A + 1) + 2 * #D * #C ≤ 2 * #(A + (C ∪ D)) + 2 * #D := by
  have he := extend h hc hd
  have hi := inside h hc
  rw [add_union]
  have e : #A * (#A + 1) + 2 * #D * #C + #D * #D + #C * #C =
      2 * #A * #C + 2 * #A * #D + #C + #D := by rw [← hn]; ring
  omega

private lemma aligned (h : IsB3 A) (hn : #B = #A) (hne : B ≠ A)
    (hk : 2 ≤ #(B ∩ A)) :
    #A * (#A + 1) / 2 + #A - 2 ≤ #(A + B) := by
  let C := B ∩ A
  let D := B \ C
  have hs : C ⊆ B := inter_subset_left
  have hc : C ⊆ A := inter_subset_right
  have hd : ∀ x ∈ D, x ∉ A := by
    intro x hx ha
    obtain ⟨hb,hx'⟩ := mem_sdiff.mp hx
    exact hx' (mem_inter.mpr ⟨hb,ha⟩)
  have he : #C + #D = #A := by rw [add_comm,card_sdiff_add_card_eq_card hs,hn]
  have hp : 1 ≤ #D := by
    by_contra! hzero
    have eq := eq_of_subset_of_card_le hs (by omega)
    exact hne (eq_of_subset_of_card_le (eq ▸ hc) hn.ge)
  have hl := core_bound h hc hd he
  rw [show C ∪ D = B from union_sdiff_of_subset hs] at hl
  change 2 ≤ #C at hk
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hp
  have e : 2 * #D * #C = 2 * #D + 2 * i * j + 2 * i + 2 * j + 2 := by rw [hi,hj]; ring
  omega

/-- The gap above the triangular minimum for a nontranslate. -/
private theorem rigidity (h : IsB3 A) (hn : #B = #A) (ha : 3 ≤ #A)
    (hnt : ∀ t : ℤ, B ≠ A + {t}) :
    #A * (#A + 1) / 2 + #A - 2 ≤ #(A + B) := by
  by_cases hit : ∃ t : ℤ, 2 ≤ #((B + {t}) ∩ A)
  · obtain ⟨t,ht⟩ := hit
    have ne : B + {t} ≠ A := by
      intro eq
      apply hnt (-t)
      rw [← eq,add_assoc,singleton_add_singleton,add_neg_cancel,singleton_zero,add_zero]
    have hl := aligned h (by rw [card_add_singleton,hn]) ne ht
    rwa [← add_assoc,card_add_singleton] at hl
  · have eq : #(A + B) = #A * #B := by
      apply card_add_iff.mpr
      rintro ⟨a,b⟩ ⟨ha',hb⟩ ⟨c,d⟩ ⟨hc,hd⟩ e
      change a + b = c + d at e
      by_cases he : a = c
      · exact Prod.ext he (show b = d by omega)
      exfalso
      apply hit
      refine ⟨c-b,one_lt_card.mpr ⟨a,mem_inter.mpr ⟨?_,ha'⟩,c,mem_inter.mpr ⟨?_,hc⟩,he⟩⟩
      · exact mem_add.mpr ⟨d,hd,_,mem_singleton_self _,by omega⟩
      · exact mem_add.mpr ⟨b,hb,_,mem_singleton_self _,by omega⟩
    rw [eq,hn,Nat.mul_add,Nat.mul_one]
    have := Nat.mul_le_mul_right #A ha
    omega


/-- Every translate realizes the triangular minimum. -/
private theorem translate_size (h : IsB3 A) (t : ℤ) :
    #(A + (A + {t})) = #A * (#A + 1) / 2 := by
  rw [← add_assoc,card_add_singleton,Nat.mul_add,Nat.mul_one]
  have hi := inside h (Subset.refl A)
  rw [Nat.mul_assoc] at hi
  omega

/-- Replace b by the reflection of b in a. The resulting set attains the gap. -/
private theorem sharp (h : IsB3 A) (ha : 3 ≤ #A) :
    ∃ B : Finset ℤ, #B = #A ∧ (∀ t : ℤ, B ≠ A + {t}) ∧
      #(A + B) = #A * (#A + 1) / 2 + #A - 2 := by
  obtain ⟨a,ha',b,hb,hab⟩ := one_lt_card.mp (show 1 < #A by omega)
  let C := A.erase b
  let x := a + a - b
  have hc : C ⊆ A := erase_subset _ _
  have hx : x ∉ A := by
    intro hm
    have := pair h ha' ha' hm hb (show a + a = x + b by unfold x; omega)
    unfold x at this
    omega
  have hsize : #C + 1 = #A := by unfold C; rw [card_erase_of_mem hb]; omega
  have hmem : a + a ∈ (A + {x}) ∩ (A + C) := by
    refine mem_inter.mpr ⟨?_,add_mem_add ha' (mem_erase.mpr ⟨hab,ha'⟩)⟩
    exact mem_add.mpr ⟨b,hb,x,mem_singleton_self _,by unfold x; omega⟩
  have hl := outside h hc hx
  have hp := card_pos.mpr (show ((A + {x}) ∩ (A + C)).Nonempty from ⟨_,hmem⟩)
  have hu := card_union_add_card_inter (A + {x}) (A + C)
  rw [← insertSum,card_add_singleton] at hu
  have hi := inside h hc
  have e : #A * (#A + 1) + #C * #C = 2 * #A * #C + #C + 2 := by
    rw [← hsize]
    ring
  have eq : #(A + insert x C) = #A * (#A + 1) / 2 + #A - 2 := by omega
  refine ⟨insert x C, by rw [card_insert_of_notMem (fun hm => hx (hc hm)),hsize], ?_, eq⟩
  intro t ht
  rw [ht,translate_size h t] at eq
  omega

end B3Rigidity

open Finset Pointwise in
theorem solution {A B : Finset ℤ} (h : B3Rigidity.IsB3 A) (hn : #B = #A) (ha : 3 ≤ #A)
    (hnt : ∀ t : ℤ, B ≠ A + {t}) :
    #A * (#A + 1) / 2 + #A - 2 ≤ #(A + B) :=
  B3Rigidity.rigidity h hn ha hnt
