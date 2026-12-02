-- Prove2me | solution 1 for CompetitiveChores.IndivisibleRounding.theorem_35
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-01T17:02:06.51259+00:00
-- url     : https://prove2.me/submissions/1a7c0946-8672-43c0-a809-b757a40feecc

import Definitions.hex_21.hex_33.Def_CompetitiveChores_IndivisibleRounding_Indivisible
import Mathlib
import Definitions.hex_d0.hex_03.Def_CombOpt_Circulation_IsSolution38
import Definitions.hex_0b.hex_24.Def_CombOpt_Circulation_delta
import Definitions.hex_f3.hex_da.Def_CombOpt_Circulation_IsIntegralVector

open Finset CombOpt.Circulation
namespace GaleConstruction
noncomputable section
variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Trim a nonnegative vector to any smaller prescribed total, without division. -/
private theorem trim {I : Type*} [DecidableEq I] (S : Finset I) (a : I → K) (ha : ∀ i, 0 ≤ a i)
    (t : K) (ht : 0 ≤ t) (hs : t ≤ ∑ i ∈ S, a i) :
    ∃ b : I → K, (∀ i, 0 ≤ b i ∧ b i ≤ a i) ∧ ∑ i ∈ S, b i = t := by
  induction S using Finset.induction_on generalizing t with
  | empty => exact ⟨0, fun i => ⟨le_rfl, ha i⟩, by simpa using le_antisymm (by simpa using hs) ht |>.symm⟩
  | @insert k S hk ih =>
    rw [sum_insert hk] at hs
    let d := min t (a k)
    have hd : 0 ≤ d := le_min ht (ha k)
    have h₁ : 0 ≤ t - d := sub_nonneg.mpr (min_le_left ..)
    have h₂ : t - d ≤ ∑ i ∈ S, a i := by
      dsimp [d]; rcases le_total t (a k) with h|h
      · rw [min_eq_left h, sub_self]; exact sum_nonneg fun i _ => ha i
      · rw [min_eq_right h]; linarith
    obtain ⟨b, hb, he⟩ := ih (t-d) h₁ h₂
    refine ⟨Function.update b k d, fun i => ?_, ?_⟩
    · by_cases hi : i = k
      · subst i; rw [Function.update_self]; exact ⟨hd, min_le_right ..⟩
      · simpa [hi] using hb i
    · rw [sum_insert hk, Function.update_self, sum_congr rfl (g := b) (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi hk) ..), he]; ring

/-- Fractional Hall allocation: fill one row against a submodular slack function.
Increasing a site by its minimum remaining slack makes a cut containing it tight. -/
private theorem fill {I : Type*} [Fintype I] [DecidableEq I] (f : Finset I → K)
    (h0 : f ∅ = 0) (hn : ∀ S, 0 ≤ f S)
    (hsub : ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B) (T : Finset I) :
    ∃ a : I → K, (∀ i, 0 ≤ a i) ∧ (∀ i ∉ T, a i = 0) ∧
      (∀ S, ∑ i ∈ S, a i ≤ f S) ∧ ∃ B, T ⊆ B ∧ ∑ i ∈ B, a i = f B := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simpa using hn, ∅, by simp, by simpa using h0.symm⟩
  | @insert k T hk ih =>
    obtain ⟨a, ha, supp, feas, B, hTB, eqB⟩ := ih
    let slack (S : Finset I) := f S - ∑ i ∈ S, a i
    let sets := (univ : Finset (Finset I)).filter (k ∈ ·)
    have hmem (S : Finset I) : S ∈ sets ↔ k ∈ S := by simp [sets]
    obtain ⟨C, hC, hmin⟩ := exists_min_image sets slack ⟨{k}, (hmem _).2 (by simp)⟩
    have hδ : 0 ≤ slack C := sub_nonneg.mpr (feas C)
    let b (i : I) := a i + if k = i then slack C else 0
    have mass (S : Finset I) : ∑ i ∈ S, b i = (∑ i ∈ S, a i) + if k ∈ S then slack C else 0 := by
      simp [b, sum_add_distrib]
    have hb (S : Finset I) : ∑ i ∈ S, b i ≤ f S := by
      rw [mass]; split_ifs with h
      · have := hmin S ((hmem S).2 h); dsimp [slack] at this ⊢; linarith
      · simpa using feas S
    refine ⟨b, fun i => add_nonneg (ha i) (by split_ifs <;> positivity), ?_, hb, B ∪ C, ?_, ?_⟩
    · intro i hi; simp only [mem_insert, not_or] at hi
      simp [b, supp i hi.2, Ne.symm hi.1]
    · exact insert_subset ((mem_union_right B) ((hmem C).1 hC)) (hTB.trans subset_union_left)
    · have tightB : ∑ i ∈ B, b i = f B := by
        apply le_antisymm (hb B); rw [mass, eqB]; split_ifs <;> linarith
      have tightC : ∑ i ∈ C, b i = f C := by rw [mass, if_pos ((hmem C).1 hC)]; simp [slack]
      have sums : (∑ i ∈ B ∪ C, b i) + (∑ i ∈ B ∩ C, b i) = _ := sum_union_inter (s₁ := B) (s₂ := C) (f := b)
      exact le_antisymm (hb _) (by linarith [hsub B C, hb (B ∩ C)])

private def demand {I : Type*} [DecidableEq I] {J : Type*} [DecidableEq J] (scope : J → Finset I) (ts : Finset J) (c : J → K) (S : Finset I) : K :=
  ∑ T ∈ ts, if scope T ⊆ S then c T else 0

private theorem demand_super {I : Type*} [DecidableEq I] {J : Type*} [DecidableEq J] (scope : J → Finset I) (ts : Finset J) (c : J → K)
    (hc : ∀ T ∈ ts, 0 ≤ c T) (A B : Finset I) :
    demand scope ts c A + demand scope ts c B ≤ demand scope ts c (A ∪ B) + demand scope ts c (A ∩ B) := by
  unfold demand; rw [← sum_add_distrib, ← sum_add_distrib]; apply sum_le_sum
  intro T hT
  have hu₁ (h : scope T ⊆ A) : scope T ⊆ A ∪ B := h.trans subset_union_left
  have hu₂ (h : scope T ⊆ B) : scope T ⊆ A ∪ B := h.trans subset_union_right
  by_cases h₁ : scope T ⊆ A <;> by_cases h₂ : scope T ⊆ B <;> simp [subset_inter_iff, *]
  split_ifs <;> linarith [hc T hT]

private theorem allocate {I : Type*} [Fintype I] [DecidableEq I] {J : Type*} [DecidableEq J] (scope : J → Finset I) (ts : Finset J) (c : J → K)
    (hc : ∀ T ∈ ts, 0 ≤ c T) (y : I → K)
    (cuts : ∀ S, demand scope ts c S ≤ ∑ i ∈ S, y i) :
    ∃ alloc : J → I → K,
      (∀ T ∈ ts, ∀ i, 0 ≤ alloc T i) ∧ (∀ T ∈ ts, ∀ i, i ∉ scope T → alloc T i = 0) ∧
      (∀ T ∈ ts, ∑ i, alloc T i = c T) ∧ (∀ i, ∑ T ∈ ts, alloc T i ≤ y i) := by
  classical
  induction ts using Finset.induction_on generalizing y with
  | empty =>
    refine ⟨0, by simp, by simp, by simp, fun i => ?_⟩
    simpa [demand] using cuts {i}
  | @insert T ts hT ih =>
    have hc' (U) (hU : U ∈ ts) := hc U (mem_insert_of_mem hU)
    have ht := hc T (mem_insert_self ..)
    let f (S : Finset I) := (∑ i ∈ S, y i) - demand scope ts c S
    have hcut (S : Finset I) : (if scope T ⊆ S then c T else 0) ≤ f S := by
      have := cuts S; simp only [demand, sum_insert hT] at this; dsimp [f, demand]; linarith
    have hf (S) : 0 ≤ f S := le_trans (by split_ifs <;> linarith : 0 ≤ if scope T ⊆ S then c T else 0) (hcut S)
    have hzero : f ∅ = 0 := by
      apply le_antisymm _ (hf _)
      simp only [f, sum_empty, zero_sub, neg_nonpos, demand]
      exact sum_nonneg fun U hu => by split_ifs <;> linarith [hc' U hu]
    have sub (A B) : f (A ∪ B) + f (A ∩ B) ≤ f A + f B := by
      dsimp [f]; linarith [demand_super scope ts c hc' A B, sum_union_inter (s₁ := A) (s₂ := B) (f := y)]
    obtain ⟨a, ha, supp, feas, B, hTB, tight⟩ := fill f hzero hf sub (scope T)
    have htotal : ∑ i, a i = f B := by
      rw [← tight]; exact (sum_subset (subset_univ B) fun i _ hi => supp i (fun h => hi (hTB h))).symm
    have hcB : c T ≤ f B := by simpa [hTB] using hcut B
    obtain ⟨b, hbnd, bsum⟩ := trim (univ : Finset I) a ha (c T) ht (htotal.symm ▸ hcB)
    have hb (i : I) := (hbnd i).1
    have hba (i : I) := (hbnd i).2
    have remcut (S) : demand scope ts c S ≤ ∑ i ∈ S, (y i - b i) := by
      rw [sum_sub_distrib]
      have := (sum_le_sum (s := S) (fun i _ => hba i)).trans (feas S)
      dsimp [f] at this; linarith
    obtain ⟨alloc, hpos, hsupp, hsum, hcol⟩ := ih hc' _ remcut
    let res (U : J) (i : I) := if U = T then b i else alloc U i
    refine ⟨res, ?_, ?_, ?_, ?_⟩
    · intro U hU i; rcases mem_insert.mp hU with rfl | h
      · simpa [res] using hb i
      · simpa [res, ne_of_mem_of_not_mem h hT] using hpos U h i
    · intro U hU i hi; rcases mem_insert.mp hU with rfl | h
      · simp only [res, if_true]; exact le_antisymm ((hba i).trans_eq (supp i hi)) (hb i)
      · simpa [res, ne_of_mem_of_not_mem h hT] using hsupp U h i hi
    · intro U hU; rcases mem_insert.mp hU with rfl | h
      · simpa [res] using bsum
      · simpa [res, ne_of_mem_of_not_mem h hT] using hsum U h
    · intro i; rw [sum_insert hT]; have h : ∑ U ∈ ts, res U i = ∑ U ∈ ts, alloc U i :=
                                sum_congr rfl fun U hU => by simp [res, ne_of_mem_of_not_mem hU hT]
      rw [h]; simp only [res, if_true]; linarith [hcol i]

end
end GaleConstruction

namespace GaleConstruction
open Finset CombOpt.Circulation
variable {K V E : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype V] [Fintype E] [DecidableEq V]

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype V] in
private theorem sumEnd (p : E → V) (w : E → K) (S : Finset V) :
    (∑ v ∈ S, ∑ e, if p e = v then w e else 0) = ∑ e, if p e ∈ S then w e else 0 := by
  rw [sum_comm]; simp

private theorem construct (G : MultiDigraph V E) (u : E → K) (hu : ∀ e, 0 ≤ u e)
    (b : V → K) (h0 : ∑ v, b v = 0)
    (cuts : ∀ S : Finset V, ∑ v ∈ S, b v ≤ ∑ e ∈ delta G Sᶜ, u e) :
    ∃ x : E → K, (∀ v, (∑ e, if G.head e = v then x e else 0) -
      (∑ e, if G.tail e = v then x e else 0) = b v) ∧ ∀ e, 0 ≤ x e ∧ x e ≤ u e := by
  classical
  let scope (e : E) : Finset V := {G.head e, G.tail e}
  let y (v : V) := (∑ e, if G.head e = v then u e else 0) - b v
  have hc (S : Finset V) : demand scope univ u S ≤ ∑ v ∈ S, y v := by
    simp only [y, sum_sub_distrib, sumEnd, demand]
    have splitSum : (∑ e, if scope e ⊆ S then u e else 0) + (∑ e ∈ delta G Sᶜ, u e) =
        ∑ e, if G.head e ∈ S then u e else 0 := by
      unfold delta; rw [sum_filter, ← sum_add_distrib]; apply sum_congr rfl; intro e _
      by_cases hh : G.head e ∈ S <;> by_cases ht : G.tail e ∈ S <;> simp [scope, insert_subset_iff, hh, ht]
    linarith [cuts S]
  obtain ⟨a, hn, hoff, hr, hcol⟩ := allocate scope univ u (fun e _ => hu e) y hc
  have row (e) : ∑ v, a e v = u e := hr e (mem_univ _)
  have col (v) : ∑ e, a e v = y v := by
    apply le_antisymm (hcol v); by_contra! h
    have H := sum_lt_sum (s := (univ : Finset V)) (f := fun v => ∑ e, a e v) (g := y)
      (fun i _ => hcol i) ⟨v, mem_univ _, h⟩
    rw [sum_comm] at H
    simp only [row, y, sum_sub_distrib, sumEnd, mem_univ, if_true, h0, sub_zero] at H
    exact lt_irrefl _ H
  let x (e : E) := a e (G.tail e)
  have ends (e) : ∑ v ∈ scope e, a e v = u e := by
    rw [← row]; exact sum_subset (subset_univ _) fun i _ hi => hoff e (mem_univ _) i hi
  have expr (e v) : a e v = (if G.head e = v then u e else 0) -
      (if G.head e = v then x e else 0) + (if G.tail e = v then x e else 0) := by
    have he := ends e
    by_cases eq : G.head e = G.tail e
    · simp [scope, eq] at he
      by_cases h : G.tail e = v
      · subst v; simp [eq, he]
      · have hz := hoff e (mem_univ _) v (by simp [scope, eq, Ne.symm h]); simp [eq, h, hz]
    · simp [scope, eq] at he
      by_cases h : G.head e = v <;> by_cases t : G.tail e = v
      · exact (eq (h.trans t.symm)).elim
      · subst v; simp [t,x]; linarith
      · subst v; simp [eq,x]
      · have hz := hoff e (mem_univ _) v (by simp [scope, Ne.symm h, Ne.symm t]); simp [h,t,hz]
  refine ⟨x, ?_, fun e => ⟨hn e (mem_univ _) _, ?_⟩⟩
  · intro v; have h := col v; simp only [expr, sum_add_distrib, sum_sub_distrib, y] at h; linarith
  · rw [← row]; exact single_le_sum (f := a e) (fun i _ => hn e (mem_univ _) i) (mem_univ (G.tail e))

private theorem suff (G : MultiDigraph V E) (u : E → ℝ) (hu : ∀ e, 0 ≤ u e) (b : V → ℝ)
    (hcond : (∑ v, b v = 0) ∧ ∀ A : Finset V, ∑ v ∈ A, b v ≤ ∑ e ∈ delta G Aᶜ, u e) :
    (∃ x, IsSolution38 G u b x) ∧ (IsIntegralVector b → IsIntegralVector u → ∃ x, IsIntegralVector x ∧ IsSolution38 G u b x) := by
  classical
  constructor
  · obtain ⟨x,h,hx⟩ := construct G u hu b hcond.1 hcond.2
    exact ⟨x, fun v => by simpa [excess,sum_filter] using h v, hx⟩
  · intro hb hi
    choose bz hB using hb; choose uz hU using hi
    simp only [hB,hU] at hcond hu
    obtain ⟨x,h,hx⟩ := construct G uz (fun e => by exact_mod_cast hu e) bz
      (by exact_mod_cast hcond.1) (fun S => by exact_mod_cast hcond.2 S)
    refine ⟨fun e => (x e : ℝ), fun e => ⟨x e,rfl⟩, fun v => ?_, fun e => ?_⟩
    · rw [hB]; simp only [excess,sum_filter]; exact_mod_cast h v
    · rw [hU]; dsimp only; constructor <;> [exact_mod_cast (hx e).1; exact_mod_cast (hx e).2]

end GaleConstruction
open GaleConstruction

namespace GaleConstruction
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

private theorem necessary (G : MultiDigraph V E) (u x : E → ℝ) (b : V → ℝ)
    (h : IsSolution38 G u b x) : (∑ v, b v = 0) ∧
    ∀ S : Finset V, ∑ v ∈ S, b v ≤ ∑ e ∈ delta G Sᶜ, u e := by
  classical
  have mass (S : Finset V) : ∑ v ∈ S, b v = ∑ e,
      ((if G.head e ∈ S then x e else 0) - (if G.tail e ∈ S then x e else 0)) := by
    simp only [← h.1, excess, sum_filter, sum_sub_distrib, sumEnd]
  refine ⟨by rw [mass]; simp, fun S => ?_⟩
  rw [mass, delta, sum_filter]; apply sum_le_sum; intro e _
  by_cases hh : G.head e ∈ S <;> by_cases ht : G.tail e ∈ S <;> simp [hh,ht,(h.2 e).1,(h.2 e).2]

end GaleConstruction

namespace DaySlice
open CombOpt.Circulation Finset GaleConstruction
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

private theorem roundCirculation (G : MultiDigraph V E) (L U : E → ℕ) (w : E → ℝ)
    (hw : ∀ e, (L e : ℝ) ≤ w e ∧ w e ≤ U e) (balance : ∀ v, excess G w v = 0) :
    ∃ z : E → ℕ, (∀ e, L e ≤ z e ∧ z e ≤ U e) ∧ ∀ v, excess G (fun e => (z e : ℝ)) v = 0 := by
  classical
  let l (e : E) : ℝ := L e
  let u (e : E) : ℝ := (U e : ℝ) - l e
  let b (v : V) := -excess G l v
  have shift (f : E → ℝ) (v : V) : excess G (fun e => f e - l e) v = excess G f v - excess G l v := by
    simp only [excess, sum_sub_distrib]; ring
  have f : IsSolution38 G u b (fun e => w e - l e) := by
    constructor
    · intro v; rw [shift,balance]; simp [b]
    · intro e; dsimp [l,u]; constructor <;> linarith [(hw e).1,(hw e).2]
  have hu (e : E) : 0 ≤ u e := by dsimp [u,l]; linarith [(hw e).1,(hw e).2]
  have hIu : IsIntegralVector u := by intro e; exact ⟨(U e : ℤ) - L e, by simp [u,l]⟩
  have hIb : IsIntegralVector b := by
    intro v
    refine ⟨-((∑ e ∈ univ.filter (fun e => G.head e = v), (L e : ℤ)) - ∑ e ∈ univ.filter (fun e => G.tail e = v), (L e : ℤ)), ?_⟩
    simp [b, excess, l]
  obtain ⟨x,hi,hx⟩ := (suff G u hu b (necessary G u _ b f)).2 hIb hIu
  choose k hk using hi
  let z (e : E) : ℕ := (k e).toNat + L e
  have castZ (e) : (z e : ℝ) = x e + l e := by
    have pos := (hx.2 e).1; rw [hk] at pos
    have pos' : 0 ≤ k e := by exact_mod_cast pos
    simp only [z, Nat.cast_add,l,hk]; congr 1; exact_mod_cast Int.toNat_of_nonneg pos'
  refine ⟨z, fun e => ?_, fun v => ?_⟩
  · have h₁ : (L e : ℝ) ≤ z e := by rw [castZ]; dsimp [l]; linarith [(hx.2 e).1]
    have h₂ : (z e : ℝ) ≤ U e := by rw [castZ]; have := (hx.2 e).2; dsimp [u] at this; linarith
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  · have he := shift (fun e => (z e : ℝ)) v
    simp only [castZ, add_sub_cancel_right] at he
    have h := hx.1 v; dsimp [b] at h; simp only [castZ]; linarith

end DaySlice

open Finset CombOpt.Circulation DaySlice CompetitiveChores.RichFamily CompetitiveChores.IndivisibleRounding

namespace PrefixFlow
variable {m n : ℕ}
private def pref (a : Fin m → ℝ) (k : Fin (m+1)) : ℝ := ∑ j, if j.val < k.val then a j else 0
private theorem pref_step (a : Fin m → ℝ) (j : Fin m) : pref a j.succ = pref a j.castSucc + a j := by
  unfold pref
  calc
    _ = ∑ k : Fin m, ((if k.val < j.val then a k else 0) + if k = j then a k else 0) := by
      apply sum_congr rfl; intro k _; simp only [Fin.val_succ]; by_cases h : k = j
      · subst k; simp
      · have hn := Fin.val_ne_of_ne h; split_ifs <;> simp_all <;> omega
    _ = _ := by simp [sum_add_distrib]
private theorem pref_last (a : Fin m → ℝ) : pref a (Fin.last m) = ∑ j, a j := by simp [pref]
private theorem pref_zero (a : Fin m → ℝ) : pref a 0 = 0 := by simp [pref]

private abbrev N (n m : ℕ) := Option (Fin m ⊕ (Fin n × Fin (m+1)))
private abbrev E (n m : ℕ) := Fin m ⊕ ((Fin n × Fin m) ⊕ ((Fin n × Fin m) ⊕ Fin n))
private def layers (n m : ℕ) : MultiDigraph (N n m) (E n m) where
  tail := Sum.elim (fun _ => none) (Sum.elim (fun ij => some (.inl ij.2)) (Sum.elim
    (fun ij => some (.inr (ij.1,ij.2.castSucc))) (fun i => some (.inr (i,Fin.last m)))))
  head := Sum.elim (fun j => some (.inl j)) (Sum.elim (fun ij => some (.inr (ij.1,ij.2.castSucc)))
    (Sum.elim (fun ij => some (.inr (ij.1,ij.2.succ))) (fun _ => none)))
private def pack {α : Type} (start : Fin m → α) (pick carry : Fin n → Fin m → α) (finish : Fin n → α) : E n m → α :=
  Sum.elim start (Sum.elim (Function.uncurry pick) (Sum.elim (Function.uncurry carry) finish))
private def flux (a : Fin n → Fin m → ℝ) : E n m → ℝ := pack (fun j => ∑ i, a i j) a
  (fun i j => pref (a i) j.succ) (fun i => ∑ j, a i j)

private theorem probe {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] (G : MultiDigraph V A) (f : A → ℝ) :
    (∀ v, excess G f v = 0) ↔ ∀ g : V → ℝ, (∑ e, f e * g (G.head e)) = ∑ e, f e * g (G.tail e) := by
  classical
  have ends (p : A → V) (g : V → ℝ) : (∑ v, (∑ e ∈ univ.filter (p · = v), f e) * g v) = ∑ e, f e * g (p e) := by
    simp only [sum_filter,sum_mul,ite_mul,zero_mul]; rw [sum_comm]; simp
  constructor
  · intro h g; rw [← ends G.head,← ends G.tail]; apply sum_congr rfl; intro v _
    exact congrArg (· * g v) (sub_eq_zero.mp (h v))
  · intro h v; have := h (fun k => if k = v then 1 else 0); simpa [excess,sum_filter,mul_ite,sub_eq_zero] using this

/-- At each prefix position, incoming carry plus the newly assigned amount equals outgoing carry. -/
private theorem balanced (a : Fin n → Fin m → ℝ) (v) : excess (layers n m) (flux a) v = 0 := by
  apply ((probe ..).2 ?_ v); intro g
  let node i k := g (some (Sum.inr (i,k)))
  have row (i : Fin n) : (∑ j : Fin m, a i j * node i j.castSucc) + (∑ j : Fin m, pref (a i) j.succ * node i j.succ) =
      (∑ j : Fin m, pref (a i) j.succ * node i j.castSucc) + (∑ j, a i j) * node i (Fin.last m) := by
    let H (k : Fin (m+1)) := pref (a i) k * node i k
    have h := Fin.sum_univ_succ H; have h' := Fin.sum_univ_castSucc H
    simp only [H,pref_zero,pref_last,zero_mul,zero_add] at h h'
    simp_rw [show ∀ j : Fin m, pref (a i) j.succ * node i j.castSucc = pref (a i) j.castSucc * node i j.castSucc + a i j * node i j.castSucc by intro j; rw [pref_step,add_mul]]
    rw [sum_add_distrib]; linarith
  have rows := sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun i _ => row i)
  simp only [sum_add_distrib] at rows
  have jobs : (∑ j, (∑ i, a i j) * g (some (.inl j))) = ∑ i, ∑ j, a i j * g (some (.inl j)) := by simp_rw [sum_mul]; rw [sum_comm]
  have hub : (∑ i, (∑ j, a i j) * g none) = ∑ j, (∑ i, a i j) * g none := by simp_rw [← sum_mul]; rw [sum_comm]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,flux,pack,layers,Sum.elim_inl,Sum.elim_inr,Function.uncurry_apply_pair]
  dsimp [node] at rows; linarith

end PrefixFlow


namespace PrefixFlow
variable {n m : ℕ}
private theorem readFlow (f : E n m → ℝ) (hf : ∀ v, excess (layers n m) f v = 0) :
    (∀ j, f (.inl j) = ∑ i, f (.inr (.inl (i,j)))) ∧
    (∀ i (j : Fin m), f (.inr (.inr (.inl (i,j)))) = pref (fun k => f (.inr (.inl (i,k)))) j.succ) := by
  classical
  have test := (probe _ _).1 hf
  constructor
  · intro j; let g (o : N n m) : ℝ := if o = some (.inl j) then 1 else 0
    have := test g
    simpa [Fintype.sum_sum_type,Fintype.sum_prod_type,g,layers,mul_ite] using this
  · intro i j
    let g (o : N n m) : ℝ := o.elim 0 (Sum.elim (fun _ => 0) (fun x => if x.1 = i ∧ x.2.val ≤ j.val then 1 else 0))
    have obs := test g
    let x (l : Fin n) (k : Fin m) := f (.inr (.inl (l,k)))
    let c (l : Fin n) (k : Fin m) := f (.inr (.inr (.inl (l,k))))
    have sums (w : Fin n → Fin m → ℝ) (P : Fin m → Prop) [DecidablePred P] :
        (∑ l, ∑ k, w l k * (if l=i ∧ P k then 1 else 0)) = ∑ k, if P k then w i k else 0 := by
      rw [sum_comm]; apply sum_congr rfl; intro k _; by_cases h : P k <;> simp [h,mul_ite]
    have hm : ¬ m ≤ j.val := Nat.not_le.mpr j.isLt
    simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,g,layers,Sum.elim_inl,Sum.elim_inr,Option.elim_some,Option.elim_none,Fin.val_last,hm,and_false,if_false,mul_zero,sum_const_zero,Fin.val_succ,Fin.val_castSucc,zero_add,add_zero] at obs
    change (∑ l, ∑ k : Fin m, x l k * (if l=i ∧ k.val ≤ j.val then 1 else 0)) + (∑ l, ∑ k : Fin m, c l k * (if l=i ∧ k.val+1 ≤ j.val then 1 else 0)) = (∑ l, ∑ k : Fin m, c l k * (if l=i ∧ k.val ≤ j.val then 1 else 0)) at obs
    rw [sums,sums,sums] at obs
    change c i j = pref (x i) j.succ
    have eq1 : (∑ k : Fin m, if k.val ≤ j.val then x i k else 0) = pref (x i) j.succ := by simp [pref]
    have eq2 : (∑ k : Fin m, if k.val+1 ≤ j.val then c i k else 0) = pref (c i) j.castSucc := rfl
    have eq3 : (∑ k : Fin m, if k.val ≤ j.val then c i k else 0) = pref (c i) j.succ := by simp [pref]
    rw [eq1,eq2,eq3,pref_step (c i)] at obs; linarith

/-- Single-owner assignment with prefix count error strictly less than one. -/
private theorem roundPrefix (a : Fin n → Fin m → ℝ) (hn : ∀ i j, 0 ≤ a i j) (col : ∀ j, ∑ i, a i j = 1) :
    ∃ owner : Fin m → Fin n, (∀ j, 0 < a (owner j) j) ∧ ∀ i (j : Fin m),
      let count := pref (fun k => if owner k = i then 1 else 0) j.succ
      pref (a i) j.succ - 1 < count ∧ count < pref (a i) j.succ + 1 := by
  classical
  let f := flux a
  have nn (e) : 0 ≤ f e := by
    rcases e with j | (⟨i,j⟩ | (⟨i,j⟩ | i)) <;> dsimp only [f,flux,pack,Sum.elim_inl,Sum.elim_inr,Function.uncurry_apply_pair,pref]
    · exact sum_nonneg fun l _ => hn l j
    · exact hn i j
    · exact sum_nonneg fun k _ => by split_ifs; exact hn i k; rfl
    · exact sum_nonneg fun k _ => hn i k
  obtain ⟨z,bounds,balance⟩ := roundCirculation (layers n m) (fun e => ⌊f e⌋₊) (fun e => ⌈f e⌉₊) f
    (fun e => ⟨Nat.floor_le (nn e), Nat.le_ceil _⟩) (balanced a)
  obtain ⟨jobs,carries⟩ := readFlow _ balance
  have one (j) : z (.inl j) = 1 := by
    have h := bounds (.inl j); change ⌊∑ i, a i j⌋₊ ≤ _ ∧ _ ≤ ⌈∑ i, a i j⌉₊ at h; simpa [col] using le_antisymm h.2 (by simpa [col] using h.1)
  let x (i : Fin n) (j : Fin m) := z (.inr (.inl (i,j)))
  have units (j) : ∑ i, x i j = 1 := by have h := jobs j; rw [one] at h; exact_mod_cast h.symm
  have active (j) : ∃ i, x i j ≠ 0 := by by_contra! h; simpa [h] using units j
  choose owner ho using active
  have asIndicator (i j) : x i j = (if owner j = i then 1 else 0) := by
    have h := units j
    have eq := sum_erase_add (univ : Finset (Fin n)) (fun l => x l j) (mem_univ (owner j))
    have hp := ho j
    rw [h] at eq
    have rest : ∑ l ∈ univ.erase (owner j), x l j = 0 := by omega
    by_cases hi : owner j = i
    · rw [if_pos hi,← hi]; omega
    · rw [if_neg hi]; exact (sum_eq_zero_iff_of_nonneg (fun l _ => Nat.zero_le (x l j))).mp rest i (by simp [Ne.symm hi])
  have castX (i j) : (z (.inr (.inl (i,j))) : ℝ) = (if owner j = i then 1 else 0) := by change (x i j : ℝ) = _; rw [asIndicator]; split_ifs <;> norm_num
  refine ⟨owner,fun j => ?_,fun i j => ?_⟩
  · by_contra! h; have eq := le_antisymm h (hn _ _); have hU := (bounds (.inr (.inl (owner j,j)))).2
    change x (owner j) j ≤ ⌈a (owner j) j⌉₊ at hU; simp [eq,asIndicator] at hU
  · have h := bounds (.inr (.inr (.inl (i,j)))); let c := pref (a i) j.succ
    change ⌊c⌋₊ ≤ _ ∧ _ ≤ ⌈c⌉₊ at h
    have h₁ : c-1 < (z (.inr (.inr (.inl (i,j)))) : ℝ) := by
      have le : (⌊c⌋₊ : ℝ) ≤ z (.inr (.inr (.inl (i,j)))) := by exact_mod_cast h.1
      linarith [Nat.lt_floor_add_one c]
    have h₂ : (z (.inr (.inr (.inl (i,j)))) : ℝ) < c+1 := by
      have le : (z (.inr (.inr (.inl (i,j)))) : ℝ) ≤ ⌈c⌉₊ := by exact_mod_cast h.2
      have hh : 0 ≤ c := nn (.inr (.inr (.inl (i,j)))); linarith [Nat.ceil_lt_add_one hh]
    have hp := carries i j; simp only [castX] at hp; dsimp only; rw [← hp]; exact ⟨h₁,h₂⟩
end PrefixFlow

namespace Unshare
variable {n m : ℕ}
private theorem posEntry {v : Fin n → Fin m → ℝ} {b : Fin n → ℝ} {z : Fin n → Fin m → ℝ}
    {p : Fin m → ℝ} (hc : IsCompetitiveWith v b z p) (hb : ∀ i, b i < 0) (i : Fin n) : ∃ j, 0 < z i j := by
  by_contra! h
  have eq (j) := le_antisymm (h j) (hc.1.1 i j)
  have := (hc.2.2 i).1; simp [bundlePrice,eq] at this; linarith [hb i]

private theorem supportPrices (v : Fin n → Fin m → ℝ) (hv : ∀ i j, v i j < 0) (b : Fin n → ℝ)
    (hb : ∀ i, b i < 0) (z : Fin n → Fin m → ℝ) (p : Fin m → ℝ) (hc : IsCompetitiveWith v b z p) :
    ∃ τ : Fin n → ℝ, (∀ i, 0 < τ i) ∧ (∀ i j, τ i * v i j ≤ p j) ∧ (∀ i, bundlePrice p (z i) = b i) ∧
      ∀ i j, 0 < z i j → τ i * v i j = p j := by
  classical
  let u := utilityProfile v z
  have hu (i) : u i < 0 := by
    obtain ⟨j,hj⟩ := posEntry hc hb i
    exact sum_neg' (fun k _ => mul_nonpos_of_nonpos_of_nonneg (hv i k).le (hc.1.1 i k)) ⟨j,mem_univ _,mul_neg_of_neg_of_pos (hv i j) hj⟩
  let τ i := b i / u i
  have upper (i j) : τ i * v i j ≤ p j := by
    let x (k : Fin m) := if j = k then b i / p j else 0
    have hn (k) : 0 ≤ x k := by dsimp [x]; split_ifs; exact (div_pos_of_neg_of_neg (hb i) (hc.2.1 j)).le; rfl
    have price : bundlePrice p x = b i := by simp [bundlePrice,x,mul_ite]; field_simp [(hc.2.1 j).ne]
    have opt := (hc.2.2 i).2 x hn price.le
    change bundleUtility v i x ≤ u i at opt
    simp [bundleUtility,x,mul_ite] at opt
    have h : v i j * b i / p j ≤ u i := by simpa [mul_div_assoc] using opt
    have hh := (div_le_iff_of_neg (hc.2.1 j)).mp h
    have hh' : b i * v i j / u i ≤ p j := (div_le_iff_of_neg (hu i)).mpr (by linarith)
    simpa [τ,div_mul_eq_mul_div] using hh'
  have gap (i k) : 0 ≤ (p k - τ i * v i k) * z i k := mul_nonneg (sub_nonneg.mpr (upper i k)) (hc.1.1 i k)
  have ident (i) : ∑ k, (p k - τ i * v i k) * z i k = bundlePrice p (z i) - b i := by
    simp only [sub_mul,sum_sub_distrib,mul_assoc,← mul_sum,bundlePrice]
    change _ - τ i * u i = _; rw [show τ i * u i = b i from div_mul_cancel₀ _ (hu i).ne]
  refine ⟨τ,fun i => div_pos_of_neg_of_neg (hb i) (hu i),upper,fun i => ?_,?_⟩
  · have nn := sum_nonneg (s := (univ : Finset (Fin m))) (fun k _ => gap i k); rw [ident] at nn
    exact le_antisymm (hc.2.2 i).1 (sub_nonneg.mp nn)
  intro i j he
  have zero := le_antisymm (((single_le_sum (fun k _ => gap i k) (mem_univ j)).trans_eq (ident i)).trans (sub_nonpos.mpr (hc.2.2 i).1)) (gap i j)
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right he.ne')
  exact eq.symm

end Unshare


namespace PrefixFlow
variable {m : ℕ}
private def cost (q a : Fin m → ℝ) := ∑ j, q j * a j
private def plusOne (a : Fin m → ℝ) (r : Fin m) (k : Fin m) := a k + if k=r then 1 else 0
private theorem prefOne (a : Fin m → ℝ) (r j : Fin m) :
    pref (plusOne a r) j.succ = pref a j.succ + if r ≤ j then 1 else 0 := by
  unfold pref plusOne
  simp_rw [ite_add_zero]; rw [sum_add_distrib]; congr 1
  calc
    _ = ∑ k : Fin m, if k=r then (if r ≤ j then (1:ℝ) else 0) else 0 := by
      apply sum_congr rfl; intro k _; by_cases h : k=r
      · subst k; simp only [Fin.val_succ,Nat.lt_succ_iff,ite_true]; rfl
      · simp [h]
    _ = _ := by simp
private theorem costOne (q a : Fin m → ℝ) (r : Fin m) : cost q (plusOne a r) = cost q a + q r := by
  simp [cost,plusOne,mul_add,sum_add_distrib,mul_ite]

/-- Summation by parts: all the price drops are nonnegative in this order. -/
private theorem cost_mono (q : Fin m → ℝ) (hq : Antitone q) (hn : ∀ j, 0 ≤ q j)
    (a b : Fin m → ℝ) (h : ∀ j : Fin m, pref a j.succ ≤ pref b j.succ) : cost q a ≤ cost q b := by
  let Q : Fin (m+1) → ℝ := Fin.snoc q 0
  let d (j : Fin m) := q j - Q j.succ
  have hd (j) : 0 ≤ d j := by
    apply sub_nonneg.mpr; by_cases he : j.succ = Fin.last m
    · simpa [Q,he] using hn j
    · obtain ⟨k,hk⟩ := Fin.eq_castSucc_of_ne_last he
      rw [← hk]; simp only [Q,Fin.snoc_castSucc]
      apply hq; have := congrArg Fin.val hk; simp only [Fin.val_castSucc,Fin.val_succ] at this; change j.val ≤ k.val; omega
  have equation (x : Fin m → ℝ) : cost q x = ∑ j, d j * pref x j.succ := by
    let H (k : Fin (m+1)) := Q k * pref x k
    have h₁ := Fin.sum_univ_succ H; have h₂ := Fin.sum_univ_castSucc H
    have he : (∑ j : Fin m, Q j.succ * pref x j.succ) = ∑ j : Fin m, q j * pref x j.castSucc := by
      simpa [H,Q,pref_zero,Fin.snoc_last,Fin.snoc_castSucc] using h₁.symm.trans h₂
    simp only [d,sub_mul,sum_sub_distrib,he,cost]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro j _; rw [pref_step]; ring
  rw [equation a,equation b]; apply sum_le_sum; intro i _; exact mul_le_mul_of_nonneg_left (h i) (hd i)

private theorem expenses (q a : Fin m → ℝ) (hq : Antitone q) (pos : ∀ j, 0 < q j) (nn : ∀ j, 0 ≤ a j)
    (s : Finset (Fin m)) (j₀ : Fin m) (h₀ : ∀ j, j₀ ≤ j)
    (err : ∀ j : Fin m, let x := pref (fun k => if k ∈ s then 1 else 0) j.succ
      pref a j.succ - 1 < x ∧ x < pref a j.succ + 1) :
    let z := fun k => if k ∈ s then (1:ℝ) else 0
    cost q a ≤ cost q z + q j₀ ∧ (s.Nonempty → ∃ r ∈ s, cost q z ≤ cost q a + q r) ∧
    (s = ∅ → cost q a < q j₀) := by
  classical
  let z (k) : ℝ := if k ∈ s then 1 else 0
  have hq' (j) := (pos j).le
  have low : cost q a ≤ cost q (plusOne z j₀) := by
    apply cost_mono q hq hq'; intro j; rw [prefOne,if_pos (h₀ j)]; linarith [(err j).1]
  rw [costOne] at low
  refine ⟨low,?_,?_⟩
  · intro hs; obtain ⟨r,hr,first⟩ := exists_min_image s id hs
    refine ⟨r,hr,?_⟩; rw [← costOne q a r]; apply cost_mono q hq hq'; intro j; rw [prefOne]
    by_cases e : r ≤ j
    · rw [if_pos e]; exact (err j).2.le
    · rw [if_neg e,add_zero]
      have zero : pref z j.succ = 0 := by
        unfold pref; apply sum_eq_zero; intro l _; by_cases hl : l.val < j.succ.val
        · have off : l ∉ s := fun hh => e (le_trans (first l hh) (show l ≤ j from Nat.le_of_lt_succ hl))
          simp [z,off]
        · exact if_neg hl
      change pref z j.succ ≤ _; rw [zero]; exact sum_nonneg fun k _ => by split_ifs; exact nn k; rfl
  · intro empty
    let last : Fin m := ⟨m-1,by have := j₀.isLt; omega⟩
    have eq : last.succ = Fin.last m := Fin.ext (by dsimp [last]; have := j₀.isLt; omega)
    have tot := (err last).1; rw [eq,pref_last,pref_last] at tot; simp [empty] at tot
    calc cost q a ≤ ∑ j, q j₀ * a j := sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hq (h₀ j)) (nn j)
         _ = q j₀ * ∑ j, a j := (mul_sum ..).symm
         _ < q j₀ := by nlinarith [pos j₀]
end PrefixFlow


open Unshare PrefixFlow in
theorem solution {n m : ℕ} (v : Fin n → Fin m → ℝ) (hv : ∀ i j, v i j < 0)
    (b : Fin n → ℝ) (hb : ∀ i, b i < 0) (z : Fin n → Fin m → ℝ) (p : Fin m → ℝ)
    (hz : IsCompetitiveWith v b z p) :
    ∃ (σ : Fin m → Fin n) (b' : Fin n → ℝ), (∀ i, b' i ≤ 0) ∧
      IsCompetitiveWith v b' (indicator σ) p ∧
      (∀ i, (bundle σ i).Nonempty → ∃ j ∈ bundle σ i, ∃ j' : Fin m,
        b i - |p j| ≤ b' i ∧ b' i ≤ b i + |p j'|) ∧
      (∀ i, bundle σ i = ∅ → ∃ j' : Fin m, b i < b' i ∧ b' i = 0 ∧ 0 < b i + |p j'|) := by
  classical
  obtain ⟨τ,hτ,upper,oldPrice,tight⟩ := supportPrices v hv b hb z p hz
  let π := Tuple.sort p
  let a i (k : Fin m) := z i (π k)
  let q (k : Fin m) := -p (π k)
  have ant : Antitone q := fun _ _ h => neg_le_neg (Tuple.monotone_sort p h)
  have pos (k) : 0 < q k := neg_pos.mpr (hz.2.1 _)
  obtain ⟨owner,support,err⟩ := roundPrefix a (fun i k => hz.1.1 i _) (fun k => hz.1.2 _)
  let σ (j) := owner (π.symm j)
  let b' i := bundlePrice p (indicator σ i)
  have nn (i j) : 0 ≤ indicator σ i j := by simp [indicator]; split_ifs <;> norm_num
  have feas : IsFeasible (indicator σ) := ⟨nn,fun j => by simp [indicator]⟩
  have on (j) : 0 < z (σ j) j := by simpa [σ,a] using support (π.symm j)
  have same (i) : τ i * bundleUtility v i (indicator σ i) = b' i := by
    simp only [b',bundlePrice,bundleUtility,mul_sum,← mul_assoc]; apply sum_congr rfl; intro j _
    by_cases h : σ j = i
    · rw [← h,tight _ _ (on j)]
    · simp [indicator,h]
  have comp : IsCompetitiveWith v b' (indicator σ) p := by
    refine ⟨feas,hz.2.1,fun i => ⟨le_rfl,fun x hx budget => ?_⟩⟩
    apply le_of_mul_le_mul_left (a := τ i) _ (hτ i); rw [same]
    apply le_trans _ budget; simp only [bundleUtility,bundlePrice,mul_sum,← mul_assoc]; exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (upper i j) (hx j)
  let S (i : Fin n) := univ.filter (fun k => owner k = i)
  have hS (i k) : k ∈ S i ↔ owner k = i := by simp [S]
  have memB (i k) : π k ∈ bundle σ i ↔ owner k = i := by simp [bundle,σ]
  have equivCost (x : Fin n → Fin m → ℝ) (i) : cost q (fun k => x i (π k)) = -bundlePrice p (x i) := by
    simp only [cost,q,neg_mul,sum_neg_distrib,bundlePrice]; exact congrArg Neg.neg (Equiv.sum_comp π (fun j => p j * x i j))
  have old (i) : cost q (a i) = -b i := (equivCost z i).trans (congrArg Neg.neg (oldPrice i))
  have newCost (i) : cost q (fun k => if k ∈ S i then 1 else 0) = -b' i := by
    simpa only [indicator,σ,Equiv.symm_apply_apply,hS] using equivCost (indicator σ) i
  have bounds (i : Fin n) : ∃ k₀ : Fin m, b' i ≤ b i + q k₀ ∧
      ((S i).Nonempty → ∃ r ∈ S i, b i - q r ≤ b' i) ∧ (S i = ∅ → 0 < b i + q k₀) := by
    obtain ⟨j,_⟩ := posEntry hz hb i
    let k₀ : Fin m := ⟨0,Nat.zero_lt_of_lt j.isLt⟩
    have h₀ (j : Fin m) : k₀ ≤ j := Nat.zero_le _
    have h := expenses q (a i) ant pos (fun k => hz.1.1 i _) (S i) k₀ h₀ (fun j => by simpa only [hS] using err i j)
    dsimp only at h; rw [old,newCost] at h
    exact ⟨k₀,by linarith [h.1],fun hs => by obtain ⟨r,hr,he⟩ := h.2.1 hs; exact ⟨r,hr,by linarith⟩,fun hs => by linarith [h.2.2 hs]⟩
  have absQ (k) : |p (π k)| = q k := abs_of_neg (hz.2.1 _)
  refine ⟨σ,b',fun i => sum_nonpos (fun j _ => mul_nonpos_of_nonpos_of_nonneg (hz.2.1 j).le (nn i j)),comp,?_,?_⟩
  · intro i ⟨j,hj⟩; obtain ⟨k,hi,h,_⟩ := bounds i
    have hB : π (π.symm j) ∈ bundle σ i := by simpa using hj
    obtain ⟨r,hr,low⟩ := h ⟨π.symm j,(hS ..).2 ((memB ..).1 hB)⟩
    exact ⟨π r,(memB ..).2 ((hS ..).1 hr),π k,by simpa only [absQ] using And.intro low hi⟩
  · intro i hem; obtain ⟨k,_,_,h⟩ := bounds i
    have empty : S i = ∅ := eq_empty_iff_forall_notMem.mpr fun r hr => by have hh := (memB ..).2 ((hS ..).1 hr); simp [hem] at hh
    have z0 : b' i = 0 := by have he := newCost i; simp [empty,cost] at he; linarith
    exact ⟨π k,z0 ▸ hb i,z0,(absQ k).symm ▸ h empty⟩
