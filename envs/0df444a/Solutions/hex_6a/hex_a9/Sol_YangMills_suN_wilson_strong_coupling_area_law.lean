-- Prove2me | solution 1 for YangMills.suN_wilson_strong_coupling_area_law
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-04T16:28:57.212828+00:00
-- url     : https://prove2.me/submissions/95c66fd7-2381-4d58-b10b-2663eb2d5e83

import Definitions.hex_e8.hex_5c.Def_YangMills_Wilson_lattice
import Mathlib


/-! The area law at strong coupling for SU(N), by a high-temperature expansion and a centre rotation. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Finset

namespace CL
variable {X : Type*} [DecidableEq X] (adj : X → X → Prop)

/-- Reachability by adjacent steps inside `S`. -/
abbrev Reach (S : Finset X) : X → X → Prop := Relation.ReflTransGen (fun a b => b ∈ S ∧ adj a b)

/-- The component of `S` through `p`. -/
noncomputable def comp (S : Finset X) (p : X) : Finset X :=
  @Finset.filter X (fun x => Reach adj S p x) (fun _ => Classical.propDecidable _) S

theorem mem_comp {S : Finset X} {p x : X} : x ∈ comp adj S p ↔ x ∈ S ∧ Reach adj S p x := by
  unfold comp; exact @Finset.mem_filter X (fun x => Reach adj S p x) (fun _ => Classical.propDecidable _) S x

theorem comp_subset (S : Finset X) (p : X) : comp adj S p ⊆ S := fun _ hx => ((mem_comp adj).mp hx).1

theorem self_mem_comp {S : Finset X} {p : X} (hp : p ∈ S) : p ∈ comp adj S p :=
  (mem_comp adj).mpr ⟨hp, Relation.ReflTransGen.refl⟩

/-- a walk from `a`: the list of vertices visited after `a`, each step adjacent -/
def IsWalk : X → List X → Prop
  | _, [] => True
  | a, b :: l => adj a b ∧ IsWalk b l

theorem isWalk_append (a : X) (l₁ l₂ : List X) :
    IsWalk adj a (l₁ ++ l₂) ↔ IsWalk adj a l₁ ∧ IsWalk adj (l₁.getLastD a) l₂ := by
  induction l₁ generalizing a with
  | nil => simp [IsWalk]
  | cons b l ih =>
    simp only [List.cons_append, IsWalk, ih, List.getLastD_cons]
    tauto

theorem getLastD_append_singleton (l : List X) (a b : X) : (l ++ [a]).getLastD b = a := by
  induction l generalizing b with
  | nil => simp
  | cons c l ih => simp only [List.cons_append, List.getLastD_cons]; exact ih c

/-- all walks of length `L` from `a` along the neighbour sets `N` -/
def walksFrom (N : X → Finset X) : X → ℕ → Finset (List X)
  | _, 0 => {[]}
  | a, L + 1 => (N a).biUnion (fun q => (walksFrom N q L).image (List.cons q))

theorem walksFrom_card (N : X → Finset X) {D : ℕ} (hD : ∀ a, (N a).card ≤ D) :
    ∀ L a, (walksFrom N a L).card ≤ D ^ L := by
  intro L
  induction L with
  | zero => intro a; simp [walksFrom]
  | succ L ih =>
    intro a
    calc (walksFrom N a (L + 1)).card
        ≤ ∑ q ∈ N a, ((walksFrom N q L).image (List.cons q)).card := card_biUnion_le
      _ ≤ ∑ _q ∈ N a, D ^ L := sum_le_sum fun q _ => card_image_le.trans (ih q)
      _ = (N a).card * D ^ L := by rw [sum_const, smul_eq_mul]
      _ ≤ D * D ^ L := Nat.mul_le_mul_right _ (hD a)
      _ = D ^ (L + 1) := by ring

theorem mem_walksFrom (N : X → Finset X) (hN : ∀ a b, adj a b → b ∈ N a) :
    ∀ (w : List X) (a : X), IsWalk adj a w → w ∈ walksFrom N a w.length := by
  intro w
  induction w with
  | nil => intro a _; simp [walksFrom]
  | cons b l ih =>
    intro a h
    simp only [List.length_cons, walksFrom, mem_biUnion, mem_image]
    exact ⟨b, hN a b h.1, l, ih b h.2, rfl⟩

/-- what is reachable from `q` inside `R` is reachable inside the component of `q` -/
theorem reach_comp {R : Finset X} {q x : X} (hr : Reach adj R q x) : Reach adj (comp adj R q) q x := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail hab hbc ih => exact Relation.ReflTransGen.tail ih ⟨(mem_comp adj).mpr ⟨hbc.1, Relation.ReflTransGen.tail hab hbc⟩, hbc.2⟩

/-- what is reachable from `p` inside `S` and lies outside the component `C` of `q` in `S \ {p}` is reachable inside `S \ C`:
a step out of `C` can only land on `p` -/
theorem reach_rest {S : Finset X} {p q y : X} (hy : Reach adj S p y) :
    y ∉ comp adj (S.erase p) q → Reach adj (S \ comp adj (S.erase p) q) p y := by
  induction hy with
  | refl => intro _; exact Relation.ReflTransGen.refl
  | @tail a b hab hbc ih =>
    intro hbC
    by_cases haC : a ∈ comp adj (S.erase p) q
    · by_cases hbp : b = p
      · subst hbp; exact Relation.ReflTransGen.refl
      · exfalso
        apply hbC
        have ha := (mem_comp adj).mp haC
        exact (mem_comp adj).mpr ⟨mem_erase.mpr ⟨hbp, hbc.1⟩, Relation.ReflTransGen.tail ha.2 ⟨mem_erase.mpr ⟨hbp, hbc.1⟩, hbc.2⟩⟩
    · exact Relation.ReflTransGen.tail (ih haC) ⟨mem_sdiff.mpr ⟨hbc.1, hbC⟩, hbc.2⟩

/-- a point other than `p` reachable inside `S` forces a neighbour of `p` in `S \ {p}` -/
theorem nbr_of_reach {S : Finset X} {p y : X} (hy : Reach adj S p y) : y = p ∨ ∃ q ∈ S.erase p, adj p q := by
  induction hy with
  | refl => left; rfl
  | @tail a b _ hbc ih =>
    rcases ih with h | h
    · subst h
      by_cases hbp : b = a
      · left; exact hbp
      · right; exact ⟨b, mem_erase.mpr ⟨hbp, hbc.1⟩, hbc.2⟩
    · right; exact h

/-- **Every set reachable from `p` inside itself is the vertex set of a closed walk of length `2(|S|−1)` from `p`.** -/
theorem walk_exists (hsymm : ∀ x y, adj x y → adj y x) :
    ∀ n (S : Finset X) (p : X), S.card = n → p ∈ S → (∀ x ∈ S, Reach adj S p x) →
      ∃ w : List X, IsWalk adj p w ∧ w.length = 2 * (S.card - 1) ∧ w.getLastD p = p ∧ insert p w.toFinset = S := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S p hn hp hreach
  have hpos : 0 < S.card := card_pos.mpr ⟨p, hp⟩
  by_cases hsing : S.erase p = ∅
  · refine ⟨[], trivial, ?_, rfl, ?_⟩
    · have h1 := card_erase_of_mem hp
      rw [hsing, card_empty] at h1
      simp only [List.length_nil]; omega
    · ext x
      simp only [List.toFinset_nil, insert_empty, mem_singleton]
      constructor
      · rintro rfl; exact hp
      · intro hx
        by_contra hxp
        have : x ∈ S.erase p := mem_erase.mpr ⟨hxp, hx⟩
        rw [hsing] at this
        simp at this
  · obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hsing
    have hxS := mem_erase.mp hx
    obtain ⟨q, hqR, hpq⟩ := (nbr_of_reach adj (hreach x hxS.2)).resolve_left hxS.1
    have hCR : comp adj (S.erase p) q ⊆ S.erase p := comp_subset adj (S.erase p) q
    have hCS : comp adj (S.erase p) q ⊆ S := hCR.trans (erase_subset p S)
    have hqC : q ∈ comp adj (S.erase p) q := self_mem_comp adj hqR
    have hpC : p ∉ comp adj (S.erase p) q := fun h => by
      have := hCR h
      simp at this
    have hpS' : p ∈ S \ comp adj (S.erase p) q := mem_sdiff.mpr ⟨hp, hpC⟩
    have hcard : (S \ comp adj (S.erase p) q).card + (comp adj (S.erase p) q).card = S.card :=
      card_sdiff_add_card_eq_card hCS
    have hC1 : 1 ≤ (comp adj (S.erase p) q).card := card_pos.mpr ⟨q, hqC⟩
    have hS1 : 1 ≤ (S \ comp adj (S.erase p) q).card := card_pos.mpr ⟨p, hpS'⟩
    obtain ⟨w1, hw1, hl1, he1, hv1⟩ := ih (S \ comp adj (S.erase p) q).card (by omega)
      (S \ comp adj (S.erase p) q) p rfl hpS'
      (fun y hy => reach_rest adj (hreach y (mem_sdiff.mp hy).1) (mem_sdiff.mp hy).2)
    obtain ⟨w2, hw2, hl2, he2, hv2⟩ := ih (comp adj (S.erase p) q).card (by omega)
      (comp adj (S.erase p) q) q rfl hqC (fun y hy => reach_comp adj ((mem_comp adj).mp hy).2)
    refine ⟨w1 ++ q :: (w2 ++ [p]), ?_, ?_, ?_, ?_⟩
    · rw [isWalk_append, he1]
      refine ⟨hw1, hpq, ?_⟩
      rw [isWalk_append, he2]
      exact ⟨hw2, hsymm _ _ hpq, trivial⟩
    · simp only [List.length_append, List.length_cons, List.length_nil]
      rw [hl1, hl2]; omega
    · rw [show w1 ++ q :: (w2 ++ [p]) = (w1 ++ q :: w2) ++ [p] by simp]
      exact getLastD_append_singleton _ _ _
    · ext y
      have e1 := Finset.ext_iff.mp hv1 y
      have e2 := Finset.ext_iff.mp hv2 y
      simp only [mem_insert, List.mem_toFinset] at e1 e2
      have e3 : y ∈ S ↔ y ∈ S \ comp adj (S.erase p) q ∨ y ∈ comp adj (S.erase p) q := by
        constructor
        · intro h
          by_cases hc : y ∈ comp adj (S.erase p) q
          · right; exact hc
          · left; exact mem_sdiff.mpr ⟨h, hc⟩
        · rintro (h | h)
          · exact (mem_sdiff.mp h).1
          · exact hCS h
      simp only [mem_insert, List.mem_toFinset, List.mem_append, List.mem_cons, List.mem_singleton]
      rw [e3, ← e1, ← e2]
      constructor
      · rintro (h | h | h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl (Or.inl (h.resolve_right (by simp)))
      · rintro ((h | h) | (h | h))
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

/-- **The count K.**  Any family of sets through `p`, of size `m`, each reachable from `p` inside itself, has at most
`D^(2(m−1))` members, when every point has at most `D` neighbours. -/
theorem count_le (hsymm : ∀ x y, adj x y → adj y x) (N : X → Finset X) (hN : ∀ a b, adj a b → b ∈ N a)
    {D : ℕ} (hD : ∀ a, (N a).card ≤ D) (p : X) (m : ℕ) (F : Finset (Finset X))
    (hF : ∀ S ∈ F, p ∈ S ∧ S.card = m ∧ ∀ x ∈ S, Reach adj S p x) :
    F.card ≤ D ^ (2 * (m - 1)) := by
  have hsub : F ⊆ (walksFrom N p (2 * (m - 1))).image (fun w => insert p w.toFinset) := by
    intro S hS
    obtain ⟨hp, hm, hr⟩ := hF S hS
    obtain ⟨w, hw, hl, -, hv⟩ := walk_exists adj hsymm S.card S p rfl hp hr
    rw [mem_image]
    refine ⟨w, ?_, hv⟩
    rw [← hm, ← hl]
    exact mem_walksFrom adj N hN w p hw
  exact (card_le_card hsub).trans (card_image_le.trans (walksFrom_card N hD _ p))

end CL

namespace CL

section Abstract
variable {ι E X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace E] [Fintype X] [DecidableEq X]
variable (ν : ι → Measure E) [∀ i, IsProbabilityMeasure (ν i)] (lk : X → Finset ι) (A : Finset ι)

/-- plaquettes are adjacent when they share a link; the extra point `none` stands for the links `A` of the first observable -/
def adjR : Option X → Option X → Prop
  | none, some p => ¬ Disjoint (lk p) A
  | some p, none => ¬ Disjoint (lk p) A
  | some p, some q => ¬ Disjoint (lk p) (lk q)
  | none, none => False

theorem adjR_symm : ∀ a b, adjR lk A a b → adjR lk A b a := by
  rintro (_ | a) (_ | b) h
  · exact h
  · exact h
  · exact h
  · exact fun d => h d.symm

open Classical in
/-- the members of `S` connected to `A` through `S` -/
noncomputable def Rch (S : Finset X) : Finset X :=
  S.filter (fun p => Reach (adjR lk A) (insertNone S) none (some p))

/-- the links used by `A` and by the plaquettes of `C` -/
def Vl (C : Finset X) : Finset ι := A ∪ C.biUnion lk

open Classical in
theorem mem_Rch {S : Finset X} {p : X} :
    p ∈ Rch lk A S ↔ p ∈ S ∧ Reach (adjR lk A) (insertNone S) none (some p) := by
  unfold Rch; rw [mem_filter]

theorem Rch_subset (S : Finset X) : Rch lk A S ⊆ S := fun _ h => ((mem_Rch lk A).mp h).1

theorem lk_subset_Vl {C : Finset X} {p : X} (hp : p ∈ C) : lk p ⊆ Vl lk A C := fun _ hi =>
  mem_union_right _ (mem_biUnion.mpr ⟨p, hp, hi⟩)

/-- a plaquette of `S` touching the reached links is itself reached -/
theorem touch_mem {S : Finset X} {p : X} (hp : p ∈ S) (h : ¬ Disjoint (lk p) (Vl lk A (Rch lk A S))) :
    p ∈ Rch lk A S := by
  rw [not_disjoint_iff] at h
  obtain ⟨i, hip, hiV⟩ := h
  refine (mem_Rch lk A).mpr ⟨hp, ?_⟩
  have hpS : some p ∈ insertNone S := some_mem_insertNone.mpr hp
  rcases mem_union.mp hiV with hA | hq
  · exact Relation.ReflTransGen.single ⟨hpS, not_disjoint_iff.mpr ⟨i, hip, hA⟩⟩
  · obtain ⟨q, hq, hiq⟩ := mem_biUnion.mp hq
    exact Relation.ReflTransGen.tail ((mem_Rch lk A).mp hq).2 ⟨hpS, not_disjoint_iff.mpr ⟨i, hiq, hip⟩⟩

theorem Rch_idem (S : Finset X) : Rch lk A (Rch lk A S) = Rch lk A S := by
  apply Subset.antisymm (Rch_subset lk A _)
  intro p hp
  refine (mem_Rch lk A).mpr ⟨hp, ?_⟩
  have key : ∀ b, Reach (adjR lk A) (insertNone S) none b →
      Reach (adjR lk A) (insertNone (Rch lk A S)) none b ∧ b ∈ insertNone (Rch lk A S) := by
    intro b hb
    induction hb with
    | refl => exact ⟨Relation.ReflTransGen.refl, none_mem_insertNone⟩
    | @tail a b hab hbc ih =>
      have hbm : b ∈ insertNone (Rch lk A S) := by
        cases b with
        | none => exact none_mem_insertNone
        | some t =>
          exact some_mem_insertNone.mpr ((mem_Rch lk A).mpr
            ⟨some_mem_insertNone.mp hbc.1, Relation.ReflTransGen.tail hab hbc⟩)
      exact ⟨Relation.ReflTransGen.tail ih.1 ⟨hbm, hbc.2⟩, hbm⟩
  exact (key _ ((mem_Rch lk A).mp hp).2).1

/-- adding plaquettes that avoid the links of a reached set does not change what is reached -/
theorem Rch_union {C T : Finset X} (hC : Rch lk A C = C) (hT : ∀ t ∈ T, Disjoint (lk t) (Vl lk A C)) :
    Rch lk A (C ∪ T) = C := by
  apply Subset.antisymm
  · intro p hp
    have key : ∀ b, Reach (adjR lk A) (insertNone (C ∪ T)) none b → b ∈ insertNone C := by
      intro b hb
      induction hb with
      | refl => exact none_mem_insertNone
      | @tail a b _ hbc ih =>
        cases b with
        | none => exact none_mem_insertNone
        | some t =>
          rcases mem_union.mp (some_mem_insertNone.mp hbc.1) with h | h
          · exact some_mem_insertNone.mpr h
          · exfalso
            cases a with
            | none => exact hbc.2 ((hT t h).mono_right subset_union_left)
            | some q =>
              exact hbc.2 (((hT t h).mono_right (lk_subset_Vl lk A (some_mem_insertNone.mp ih))).symm)
    exact some_mem_insertNone.mp (key _ ((mem_Rch lk A).mp hp).2)
  · intro p hp
    have hp' : p ∈ Rch lk A C := by rw [hC]; exact hp
    refine (mem_Rch lk A).mpr ⟨mem_union_left _ hp, ?_⟩
    refine Relation.ReflTransGen.mono (fun a b h => ?_) _ _ ((mem_Rch lk A).mp hp').2
    refine ⟨?_, h.2⟩
    cases b with
    | none => exact none_mem_insertNone
    | some t => exact some_mem_insertNone.mpr (mem_union_left _ (some_mem_insertNone.mp h.1))

open Classical in
/-- the plaquettes of `B` avoiding the links of `C` -/
noncomputable def Far (B C : Finset X) : Finset X := B.filter (fun t => Disjoint (lk t) (Vl lk A C))

open Classical in
theorem mem_Far {B C : Finset X} {t : X} : t ∈ Far lk A B C ↔ t ∈ B ∧ Disjoint (lk t) (Vl lk A C) := by
  unfold Far; rw [mem_filter]

theorem Far_disj {B C : Finset X} (hC : Rch lk A C = C) : Disjoint C (Far lk A B C) := by
  rw [disjoint_left]
  intro p hp hf
  have hd := ((mem_Far lk A).mp hf).2
  have he : lk p = ∅ := by
    have := hd.mono_right (lk_subset_Vl lk A hp)
    exact disjoint_self.mp this
  have hr : p ∈ Rch lk A C := by rw [hC]; exact hp
  have key : ∀ b, Reach (adjR lk A) (insertNone C) none b → b ≠ some p := by
    intro b hb
    induction hb with
    | refl => simp
    | @tail a b _ hbc _ =>
      rintro rfl
      cases a with
      | none => exact hbc.2 (by rw [he]; exact disjoint_empty_left _)
      | some q => exact hbc.2 (by rw [he]; exact disjoint_empty_right _)
  exact key _ ((mem_Rch lk A).mp hr).2 rfl

open Classical in
theorem fiber_eq {B C : Finset X} (hCB : C ⊆ B) (hC : Rch lk A C = C) :
    B.powerset.filter (fun S => Rch lk A S = C) = (Far lk A B C).powerset.image (fun T => C ∪ T) := by
  ext S
  rw [mem_filter, mem_powerset, mem_image]
  constructor
  · rintro ⟨hSB, hS⟩
    have hCS : C ⊆ S := hS ▸ Rch_subset lk A S
    refine ⟨S \ C, mem_powerset.mpr (fun t ht => ?_), union_sdiff_of_subset hCS⟩
    obtain ⟨htS, htC⟩ := mem_sdiff.mp ht
    refine (mem_Far lk A).mpr ⟨hSB htS, ?_⟩
    by_contra hd
    apply htC
    rw [← hS] at hd ⊢
    exact touch_mem lk A htS hd
  · rintro ⟨T, hT, rfl⟩
    rw [mem_powerset] at hT
    exact ⟨union_subset hCB (fun t ht => ((mem_Far lk A).mp (hT ht)).1),
      Rch_union lk A hC (fun t ht => ((mem_Far lk A).mp (hT ht)).2)⟩

/-- exchange the two copies on the links in `V` -/
def swp (V : Finset ι) (z : (ι → E) × (ι → E)) : (ι → E) × (ι → E) :=
  (fun i => if i ∈ V then z.2 i else z.1 i, fun i => if i ∈ V then z.1 i else z.2 i)

theorem swp_mp (V : Finset ι) :
    MeasurePreserving (swp (E := E) V) ((Measure.pi ν).prod (Measure.pi ν)) ((Measure.pi ν).prod (Measure.pi ν)) := by
  have hτ : MeasurePreserving (fun (a : ι → E × E) i => (if i ∈ V then Prod.swap else id : E × E → E × E) (a i))
      (Measure.pi fun i => (ν i).prod (ν i)) (Measure.pi fun i => (ν i).prod (ν i)) := by
    refine measurePreserving_pi _ _ (fun i => ?_)
    split
    · exact Measure.measurePreserving_swap
    · exact MeasurePreserving.id _
  have he := measurePreserving_arrowProdEquivProdArrow E E ι ν ν
  have := (he.comp hτ).comp (he.symm _)
  convert this using 1
  funext z
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    by_cases hi : i ∈ V <;>
    simp [swp, hi, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]

theorem integral_odd (V : Finset ι) (f : (ι → E) × (ι → E) → ℝ) (hf : Measurable f)
    (hodd : ∀ z, f (swp V z) = - f z) : ∫ z, f z ∂((Measure.pi ν).prod (Measure.pi ν)) = 0 := by
  have h := swp_mp ν V
  have h1 : ∫ z, f (swp V z) ∂((Measure.pi ν).prod (Measure.pi ν))
      = ∫ z, f z ∂((Measure.pi ν).prod (Measure.pi ν)) := by
    conv_rhs => rw [← h.map_eq]
    exact (integral_map h.measurable.aemeasurable hf.aestronglyMeasurable).symm
  have h2 : ∫ z, f (swp V z) ∂((Measure.pi ν).prod (Measure.pi ν))
      = - ∫ z, f z ∂((Measure.pi ν).prod (Measure.pi ν)) := by
    rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ hodd)
  linarith

theorem int_bdd {Y : Type*} [MeasurableSpace Y] (m : Measure Y) [IsFiniteMeasure m] (f : Y → ℝ) (hf : Measurable f)
    (c : ℝ) (h : ∀ y, |f y| ≤ c) : Integrable f m :=
  Integrable.of_bound hf.aestronglyMeasurable c (ae_of_all _ (fun y => by rw [Real.norm_eq_abs]; exact h y))

variable (h : X → (ι → E) → ℝ) (B : Finset X) (A' : Finset ι)

/-- the plaquette weight `Π (1 + h_p)` -/
def wt (x : ι → E) : ℝ := ∏ p ∈ B, (1 + h p x)

open Classical in
/-- the chains: sets of plaquettes of `B` connected to `A` that reach `A'` -/
noncomputable def Chains : Finset (Finset X) :=
  B.powerset.filter (fun C => Rch lk A C = C ∧ ¬ Disjoint (Vl lk A C) A')

/-- **The clustering inequality**: the unnormalised covariance is at most `2 Z² Σ_C κ^{|C|}`. -/
theorem cov_le (ε : ℝ) (hh : ∀ p, Measurable (h p)) (h0 : ∀ p x, 0 ≤ h p x) (h1 : ∀ p x, h p x ≤ ε)
    (hloc : ∀ p x y, (∀ i ∈ lk p, x i = y i) → h p x = h p y)
    (F G : (ι → E) → ℝ) (hF : Measurable F) (hG : Measurable G) (hF1 : ∀ x, |F x| ≤ 1) (hG1 : ∀ x, |G x| ≤ 1)
    (hFl : ∀ x y, (∀ i ∈ A, x i = y i) → F x = F y) (hGl : ∀ x y, (∀ i ∈ A', x i = y i) → G x = G y) :
    |(∫ x, wt h B x ∂Measure.pi ν) * (∫ x, F x * G x * wt h B x ∂Measure.pi ν)
        - (∫ x, F x * wt h B x ∂Measure.pi ν) * (∫ x, G x * wt h B x ∂Measure.pi ν)|
      ≤ 2 * (∫ x, wt h B x ∂Measure.pi ν) ^ 2 * ∑ C ∈ Chains lk A B A', ((1 + ε) ^ 2 - 1) ^ C.card := by
  classical
  set μ := Measure.pi ν with hμ
  set κ : ℝ := (1 + ε) ^ 2 - 1 with hκ
  set w := wt h B with hw
  have hwm : Measurable w := Finset.measurable_prod _ (fun p _ => (hh p).const_add 1)
  have hw0 : ∀ x, 0 ≤ w x := fun x => prod_nonneg (fun p _ => by linarith [h0 p x])
  have hwb : ∀ x, |w x| ≤ (1 + |ε|) ^ B.card := by
    intro x
    rw [abs_of_nonneg (hw0 x), ← prod_const]
    exact prod_le_prod (fun p _ => by linarith [h0 p x]) (fun p _ => by linarith [h1 p x, le_abs_self ε])
  have iw : Integrable w μ := int_bdd μ w hwm _ hwb
  have ib : ∀ (H : (ι → E) → ℝ), Measurable H → (∀ x, |H x| ≤ 1) → Integrable (fun x => H x * w x) μ := by
    intro H hH hH1
    refine int_bdd μ _ (hH.mul hwm) ((1 + |ε|) ^ B.card) (fun x => ?_)
    rw [abs_mul]
    calc |H x| * |w x| ≤ 1 * (1 + |ε|) ^ B.card :=
          mul_le_mul (hH1 x) (hwb x) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hFG : Measurable (fun x => F x * G x) := hF.mul hG
  have hFG1 : ∀ x, |F x * G x| ≤ 1 := fun x => by
    rw [abs_mul]; exact mul_le_one₀ (hF1 x) (abs_nonneg _) (hG1 x)
  set k : X → (ι → E) × (ι → E) → ℝ := fun p z => h p z.1 + h p z.2 + h p z.1 * h p z.2 with hk
  have hkm : ∀ p, Measurable (k p) := fun p =>
    (((hh p).comp measurable_fst).add ((hh p).comp measurable_snd)).add
      (((hh p).comp measurable_fst).mul ((hh p).comp measurable_snd))
  have hk0 : ∀ p z, 0 ≤ k p z := fun p z => by
    have a := h0 p z.1; have b := h0 p z.2
    have := mul_nonneg a b
    simp only [hk]; linarith
  have hk1 : ∀ p z, k p z ≤ κ := fun p z => by
    have a := h0 p z.1; have b := h0 p z.2
    have := mul_le_mul (h1 p z.1) (h1 p z.2) b (a.trans (h1 p z.1))
    simp only [hk, hκ]; nlinarith [h1 p z.1, h1 p z.2]
  set Δ : (ι → E) × (ι → E) → ℝ := fun z => (F z.1 - F z.2) * (G z.1 - G z.2) with hΔ
  have hΔm : Measurable Δ :=
    ((hF.comp measurable_fst).sub (hF.comp measurable_snd)).mul
      ((hG.comp measurable_fst).sub (hG.comp measurable_snd))
  have hΔb : ∀ z, |Δ z| ≤ 4 := fun z => by
    have a : |F z.1 - F z.2| ≤ 2 := (abs_sub _ _).trans (by linarith [hF1 z.1, hF1 z.2])
    have b : |G z.1 - G z.2| ≤ 2 := (abs_sub _ _).trans (by linarith [hG1 z.1, hG1 z.2])
    simp only [hΔ, abs_mul]
    exact (mul_le_mul a b (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hkprod : ∀ (S : Finset X) z, 0 ≤ ∏ p ∈ S, k p z ∧ ∏ p ∈ S, k p z ≤ κ ^ S.card := by
    intro S z
    refine ⟨prod_nonneg (fun p _ => hk0 p z), ?_⟩
    rw [← prod_const]
    exact prod_le_prod (fun p _ => hk0 p z) (fun p _ => hk1 p z)
  set term : Finset X → (ι → E) × (ι → E) → ℝ := fun S z => Δ z * ∏ p ∈ S, k p z with hterm
  have htm : ∀ S, Measurable (term S) := fun S =>
    hΔm.mul (Finset.measurable_prod _ (fun p _ => hkm p))
  have hti : ∀ S, Integrable (term S) (μ.prod μ) := by
    intro S
    refine int_bdd _ _ (htm S) (4 * |κ| ^ S.card) (fun z => ?_)
    simp only [hterm, abs_mul]
    refine mul_le_mul (hΔb z) ?_ (abs_nonneg _) (by norm_num)
    rw [abs_of_nonneg (hkprod S z).1]
    exact (hkprod S z).2.trans (by rw [← abs_pow]; exact le_abs_self _)
  have hww : ∀ z : (ι → E) × (ι → E), w z.1 * w z.2 = ∏ p ∈ B, (1 + k p z) := by
    intro z
    simp only [hw, wt, ← prod_mul_distrib]
    exact prod_congr rfl (fun p _ => by simp only [hk]; ring)
  -- the two-copy identity
  have hid : ∫ z, Δ z * (w z.1 * w z.2) ∂(μ.prod μ)
      = 2 * ((∫ x, w x ∂μ) * (∫ x, F x * G x * w x ∂μ) - (∫ x, F x * w x ∂μ) * (∫ x, G x * w x ∂μ)) := by
    have i1 := (ib _ hFG hFG1).mul_prod iw
    have i2 := (ib _ hF hF1).mul_prod (ib _ hG hG1)
    have i3 := (ib _ hG hG1).mul_prod (ib _ hF hF1)
    have i4 := iw.mul_prod (ib _ hFG hFG1)
    have e : (fun z : (ι → E) × (ι → E) => Δ z * (w z.1 * w z.2)) = fun z =>
        (F z.1 * G z.1 * w z.1) * w z.2 - (F z.1 * w z.1) * (G z.2 * w z.2)
          - (G z.1 * w z.1) * (F z.2 * w z.2) + w z.1 * (F z.2 * G z.2 * w z.2) := by
      funext z; simp only [hΔ]; ring
    have j12 : Integrable (fun z : (ι → E) × (ι → E) =>
        (F z.1 * G z.1 * w z.1) * w z.2 - (F z.1 * w z.1) * (G z.2 * w z.2)) (μ.prod μ) := i1.sub i2
    have j123 : Integrable (fun z : (ι → E) × (ι → E) =>
        (F z.1 * G z.1 * w z.1) * w z.2 - (F z.1 * w z.1) * (G z.2 * w z.2)
          - (G z.1 * w z.1) * (F z.2 * w z.2)) (μ.prod μ) := j12.sub i3
    rw [e, integral_add j123 i4, integral_sub j12 i3, integral_sub i1 i2,
      integral_prod_mul (fun x => F x * G x * w x) w,
      integral_prod_mul (fun x => F x * w x) (fun x => G x * w x),
      integral_prod_mul (fun x => G x * w x) (fun x => F x * w x),
      integral_prod_mul w (fun x => F x * G x * w x)]
    ring
  have hexp : ∫ z, Δ z * (w z.1 * w z.2) ∂(μ.prod μ) = ∑ S ∈ B.powerset, ∫ z, term S z ∂(μ.prod μ) := by
    rw [← integral_finsetSum _ (fun S _ => hti S)]
    refine integral_congr_ae (ae_of_all _ (fun z => ?_))
    simp only [hterm]
    rw [hww, prod_one_add, mul_sum]
  have hfib : ∑ S ∈ B.powerset, ∫ z, term S z ∂(μ.prod μ)
      = ∑ C ∈ B.powerset, ∑ S ∈ B.powerset.filter (fun S => Rch lk A S = C), ∫ z, term S z ∂(μ.prod μ) :=
    (sum_fiberwise_of_maps_to (fun S hS => mem_powerset.mpr
      ((Rch_subset lk A S).trans (mem_powerset.mp hS))) _).symm
  set Z := ∫ x, w x ∂μ with hZ
  have hww_int : ∫ z, w z.1 * w z.2 ∂(μ.prod μ) = Z ^ 2 := by rw [integral_prod_mul w w, sq]
  have hbound : ∀ C ∈ B.powerset,
      |∑ S ∈ B.powerset.filter (fun S => Rch lk A S = C), ∫ z, term S z ∂(μ.prod μ)|
        ≤ if (Rch lk A C = C ∧ ¬ Disjoint (Vl lk A C) A') then 4 * κ ^ C.card * Z ^ 2 else 0 := by
    intro C hC
    rw [mem_powerset] at hC
    by_cases hfix : Rch lk A C = C
    swap
    · have : B.powerset.filter (fun S => Rch lk A S = C) = ∅ := by
        rw [filter_eq_empty_iff]
        intro S _ hS
        apply hfix; rw [← hS]; exact Rch_idem lk A S
      rw [this, sum_empty, abs_zero, if_neg (fun h => hfix h.1)]
    by_cases hreach : Disjoint (Vl lk A C) A'
    · -- the chain misses the second observable: every term is odd under the exchange
      rw [if_neg (fun h => h.2 hreach), sum_eq_zero, abs_zero]
      intro S hS
      rw [mem_filter, mem_powerset] at hS
      refine integral_odd ν (Vl lk A C) (term S) (htm S) (fun z => ?_)
      have hA1 : F (swp (Vl lk A C) z).1 = F z.2 := hFl _ _ (fun i hi => by
        have : i ∈ Vl lk A C := mem_union_left _ hi
        simp [swp, this])
      have hA2 : F (swp (Vl lk A C) z).2 = F z.1 := hFl _ _ (fun i hi => by
        have : i ∈ Vl lk A C := mem_union_left _ hi
        simp [swp, this])
      have hB1 : G (swp (Vl lk A C) z).1 = G z.1 := hGl _ _ (fun i hi => by
        have : i ∉ Vl lk A C := fun hv => disjoint_left.mp hreach hv hi
        simp [swp, this])
      have hB2 : G (swp (Vl lk A C) z).2 = G z.2 := hGl _ _ (fun i hi => by
        have : i ∉ Vl lk A C := fun hv => disjoint_left.mp hreach hv hi
        simp [swp, this])
      have hkS : ∀ p ∈ S, k p (swp (Vl lk A C) z) = k p z := by
        intro p hp
        by_cases hd : Disjoint (lk p) (Vl lk A C)
        · have a : h p (swp (Vl lk A C) z).1 = h p z.1 := hloc p _ _ (fun i hi => by
            have : i ∉ Vl lk A C := disjoint_left.mp hd hi
            simp [swp, this])
          have b : h p (swp (Vl lk A C) z).2 = h p z.2 := hloc p _ _ (fun i hi => by
            have : i ∉ Vl lk A C := disjoint_left.mp hd hi
            simp [swp, this])
          simp only [hk, a, b]
        · have hpC : p ∈ C := by
            rw [← hS.2] at hd ⊢
            exact touch_mem lk A hp hd
          have hs := lk_subset_Vl lk A hpC
          have a : h p (swp (Vl lk A C) z).1 = h p z.2 := hloc p _ _ (fun i hi => by
            simp [swp, hs hi])
          have b : h p (swp (Vl lk A C) z).2 = h p z.1 := hloc p _ _ (fun i hi => by
            simp [swp, hs hi])
          simp only [hk, a, b]; ring
      simp only [hterm, hΔ]
      rw [prod_congr rfl hkS, hA1, hA2, hB1, hB2]; ring
    · rw [if_pos ⟨hfix, hreach⟩, fiber_eq lk A hC hfix]
      have hdis := Far_disj lk A (B := B) hfix
      have hinj : Set.InjOn (fun T => C ∪ T) ((Far lk A B C).powerset : Set (Finset X)) := by
        intro T hT T' hT' e
        rw [mem_coe, mem_powerset] at hT hT'
        have a := union_sdiff_cancel_left (hdis.mono_right hT)
        have b := union_sdiff_cancel_left (hdis.mono_right hT')
        simp only at e
        rw [← a, ← b, e]
      rw [sum_image hinj, ← integral_finsetSum _ (fun T _ => hti _)]
      have hpt : ∀ z, |∑ T ∈ (Far lk A B C).powerset, term (C ∪ T) z| ≤ 4 * κ ^ C.card * (w z.1 * w z.2) := by
        intro z
        have e : ∑ T ∈ (Far lk A B C).powerset, term (C ∪ T) z
            = Δ z * (∏ p ∈ C, k p z) * ∏ p ∈ Far lk A B C, (1 + k p z) := by
          rw [prod_one_add, mul_sum]
          refine sum_congr rfl (fun T hT => ?_)
          rw [mem_powerset] at hT
          simp only [hterm]
          rw [prod_union (hdis.mono_right hT)]
          simp only [hΔ]; ring
        have hf0 : 0 ≤ ∏ p ∈ Far lk A B C, (1 + k p z) := prod_nonneg (fun p _ => by linarith [hk0 p z])
        have hf1 : ∏ p ∈ Far lk A B C, (1 + k p z) ≤ w z.1 * w z.2 := by
          rw [hww]
          have hsub : Far lk A B C ⊆ B := fun t ht => ((mem_Far lk A).mp ht).1
          rw [← prod_sdiff hsub]
          refine le_mul_of_one_le_left hf0 ?_
          calc (1:ℝ) = ∏ _p ∈ B \ Far lk A B C, (1:ℝ) := by simp
            _ ≤ _ := prod_le_prod (fun _ _ => zero_le_one) (fun p _ => by linarith [hk0 p z])
        rw [e, abs_mul, abs_mul, abs_of_nonneg (hkprod C z).1, abs_of_nonneg hf0]
        exact mul_le_mul (mul_le_mul (hΔb z) (hkprod C z).2 (hkprod C z).1 (by norm_num)) hf1 hf0
          (mul_nonneg (by norm_num) ((hkprod C z).1.trans (hkprod C z).2))
      have iww : Integrable (fun z : (ι → E) × (ι → E) => 4 * κ ^ C.card * (w z.1 * w z.2)) (μ.prod μ) :=
        (iw.mul_prod iw).const_mul _
      have := norm_integral_le_of_norm_le iww (ae_of_all _ (fun z => by
        rw [Real.norm_eq_abs]; exact hpt z))
      rw [Real.norm_eq_abs, integral_const_mul, hww_int] at this
      exact this
  have htot : |∫ z, Δ z * (w z.1 * w z.2) ∂(μ.prod μ)| ≤ ∑ C ∈ Chains lk A B A', 4 * κ ^ C.card * Z ^ 2 := by
    rw [hexp, hfib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hbound).trans (le_of_eq ?_))
    rw [Chains, sum_filter]
  rw [hid, abs_mul, abs_two, ← sum_mul, ← mul_sum] at htot
  linarith

/-- chains are few: summing `κ^{|C|}` over them, when each is at least `n0` long -/
theorem chains_sum_le (D : ℕ) (hD : ∀ a : Option X, (@Finset.filter (Option X) (adjR lk A a)
      (Classical.decPred _) univ).card ≤ D)
    (κ : ℝ) (hκ : 0 ≤ κ) (hq : (D:ℝ) ^ 2 * κ ≤ 1 / 2) (n0 : ℕ)
    (hlong : ∀ C ∈ Chains lk A B A', n0 ≤ C.card) :
    ∑ C ∈ Chains lk A B A', κ ^ C.card ≤ 2 * ((D:ℝ) ^ 2 * κ) ^ n0 := by
  classical
  set q : ℝ := (D:ℝ) ^ 2 * κ with hqd
  have hq0 : 0 ≤ q := mul_nonneg (sq_nonneg _) hκ
  have hcount : ∀ n, ((Chains lk A B A').filter (fun C => C.card = n)).card ≤ D ^ (2 * n) := by
    intro n
    set Fm := ((Chains lk A B A').filter (fun C => C.card = n)).image (fun C => insertNone C) with hFm
    have hcard : Fm.card = ((Chains lk A B A').filter (fun C => C.card = n)).card :=
      card_image_of_injective _ insertNone.injective
    have := count_le (adjR lk A) (adjR_symm lk A)
      (fun a => @Finset.filter (Option X) (adjR lk A a) (Classical.decPred _) univ)
      (fun a b hab => by simpa using hab) hD none (n + 1) Fm (fun S hS => by
        obtain ⟨C, hC, rfl⟩ := mem_image.mp hS
        obtain ⟨hC, hn⟩ := mem_filter.mp hC
        rw [Chains, mem_filter] at hC
        refine ⟨none_mem_insertNone, by rw [card_insertNone, hn], fun x hx => ?_⟩
        cases x with
        | none => exact Relation.ReflTransGen.refl
        | some p =>
          have hp : p ∈ Rch lk A C := by rw [hC.2.1]; exact some_mem_insertNone.mp hx
          exact ((mem_Rch lk A).mp hp).2)
    rw [← hcard]
    simpa using this
  have hmaps : ∀ C ∈ Chains lk A B A', C.card ∈ Ico n0 (Fintype.card X + 1) := fun C hC =>
    mem_Ico.mpr ⟨hlong C hC, Nat.lt_succ_of_le (card_le_univ C)⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hle : ∀ n ∈ Ico n0 (Fintype.card X + 1),
      ∑ C ∈ (Chains lk A B A').filter (fun C => C.card = n), κ ^ C.card ≤ q ^ n := by
    intro n _
    rw [sum_congr rfl (fun C hC => by rw [(mem_filter.mp hC).2] : ∀ C ∈ (Chains lk A B A').filter
      (fun C => C.card = n), κ ^ C.card = κ ^ n), sum_const, nsmul_eq_mul, hqd, mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount n) (pow_nonneg hκ _)
  refine (sum_le_sum hle).trans ((geom_sum_Ico_le_of_lt_one hq0 (by linarith)).trans ?_)
  rw [div_le_iff₀ (by linarith)]
  nlinarith [pow_nonneg hq0 n0]

/-- a chain is long when a height function grows by at most one per step -/
theorem le_card_of_height (φ : Option X → ℕ) (h0 : φ none = 0) (hstep : ∀ a b, adjR lk A a b → φ b ≤ φ a + 1)
    (C : Finset X) (hC : Rch lk A C = C) (p : X) (hp : p ∈ C) : φ (some p) ≤ C.card := by
  classical
  have key : ∀ b, Reach (adjR lk A) (insertNone C) none b → ∀ j, 1 ≤ j → j ≤ φ b → ∃ q ∈ C, φ (some q) = j := by
    intro b hb
    induction hb with
    | refl => intro j h1 h2; omega
    | @tail a b _ hbc ih =>
      intro j h1 h2
      by_cases hj : j ≤ φ a
      · exact ih j h1 hj
      · have := hstep a b hbc.2
        have hjb : j = φ b := by omega
        cases b with
        | none => omega
        | some t => exact ⟨t, some_mem_insertNone.mp hbc.1, hjb.symm⟩
  have hp' : p ∈ Rch lk A C := by rw [hC]; exact hp
  have hsub : Icc 1 (φ (some p)) ⊆ C.image (fun q => φ (some q)) := by
    intro j hj
    obtain ⟨h1, h2⟩ := mem_Icc.mp hj
    obtain ⟨q, hq, e⟩ := key _ ((mem_Rch lk A).mp hp').2 j h1 h2
    exact mem_image.mpr ⟨q, hq, e⟩
  have := (card_le_card hsub).trans card_image_le
  simpa using this

end Abstract

end CL

/-! ## The four-dimensional torus -/

namespace CL.T
open YangMills

variable {L N : ℕ}

abbrev Plq (L : ℕ) := Site L × Fin 4 × Fin 4

def lkp : Plq L → Finset (Link L)
  | (y, μ, ν) => {(y, μ), (shift y μ 1, ν), (shift y ν 1, μ), (y, ν)}

noncomputable def act (p : Plq L) (U : Cfg N L) : ℝ := 1 - reTr (plaquette U p.1 p.2.1 p.2.2)

def Bs (L : ℕ) : Finset (Plq L) := univ.filter (fun p => p.2.1 < p.2.2)

noncomputable def hw (β : ℝ) (p : Plq L) (U : Cfg N L) : ℝ := Real.exp (β * (2 - act p U)) - 1

instance : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℂ))
instance : SecondCountableTopology (SU N) := TopologicalSpace.Subtype.secondCountableTopology _

theorem act_cont (p : Plq L) : Continuous (act (N := N) p) := by
  have hc : ∀ l : Link L, Continuous (fun U : Cfg N L => (U l : Matrix (Fin N) (Fin N) ℂ)) :=
    fun l => continuous_subtype_val.comp (continuous_apply l)
  have e : (fun U : Cfg N L => (plaquette U p.1 p.2.1 p.2.2 : Matrix (Fin N) (Fin N) ℂ))
      = fun U => (U (p.1, p.2.1) : Matrix (Fin N) (Fin N) ℂ) * (U (shift p.1 p.2.1 1, p.2.2) : Matrix (Fin N) (Fin N) ℂ)
        * star (U (shift p.1 p.2.2 1, p.2.1) : Matrix (Fin N) (Fin N) ℂ)
        * star (U (p.1, p.2.2) : Matrix (Fin N) (Fin N) ℂ) := rfl
  have hm : Continuous (fun U : Cfg N L => (plaquette U p.1 p.2.1 p.2.2 : Matrix (Fin N) (Fin N) ℂ)) := by
    rw [e]; exact (((hc _).mul (hc _)).mul (hc _).star).mul (hc _).star
  unfold act reTr
  exact continuous_const.sub ((Complex.continuous_re.comp hm.matrix_trace).div_const _)

theorem abs_reTr_le (hN : 0 < N) (g : SU N) : |reTr g| ≤ 1 := by
  have hu : (g : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
  have h1 : |((g : Matrix (Fin N) (Fin N) ℂ).trace).re| ≤ N := by
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖Matrix.diag (g : Matrix (Fin N) (Fin N) ℂ) i‖ ≤ ∑ _i : Fin N, (1:ℝ) :=
          sum_le_sum (fun i _ => entry_norm_bound_of_unitary hu i i)
      _ = N := by simp
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  unfold reTr
  rw [abs_div, abs_of_pos hN', div_le_one hN']
  exact h1

theorem act_bounds (hN : 0 < N) (p : Plq L) (U : Cfg N L) : 0 ≤ act p U ∧ act p U ≤ 2 := by
  have h := abs_le.mp (abs_reTr_le hN (plaquette U p.1 p.2.1 p.2.2))
  unfold act
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

theorem act_local (p : Plq L) (U V : Cfg N L) (h : ∀ l ∈ lkp p, U l = V l) : act p U = act p V := by
  obtain ⟨y, μ, ν⟩ := p
  have a := h (y, μ) (by simp [lkp])
  have b := h (shift y μ 1, ν) (by simp [lkp])
  have c := h (shift y ν 1, μ) (by simp [lkp])
  have d := h (y, ν) (by simp [lkp])
  simp only [act, plaquette, a, b, c, d]

/-! ### distance -/

theorem cd_eq {n : ℕ} [NeZero n] (u : ZMod n) : min u.val (-u).val = u.valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.neg_val]
  split
  · rename_i h; simp [h]
  · rfl

theorem dist_eq (x y : Site L) : torusDist x y = ∑ μ, (x μ - y μ).valMinAbs.natAbs := by
  unfold torusDist
  refine sum_congr rfl (fun μ _ => ?_)
  rw [← cd_eq, neg_sub]

theorem dist_tri (x y z : Site L) : torusDist x z ≤ torusDist x y + torusDist y z := by
  rw [dist_eq, dist_eq, dist_eq, ← sum_add_distrib]
  refine sum_le_sum (fun μ _ => ?_)
  have e : x μ - z μ = (x μ - y μ) + (y μ - z μ) := by ring
  rw [e]
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)

theorem dist_comm' (x y : Site L) : torusDist x y = torusDist y x := by
  unfold torusDist
  exact sum_congr rfl (fun μ _ => min_comm _ _)

theorem dist_self' (x : Site L) : torusDist x x = 0 := by simp [torusDist]

theorem dist_shift (x : Site L) (μ : Fin 4) : torusDist x (shift x μ 1) ≤ 1 := by
  unfold torusDist
  rw [sum_eq_single μ]
  · refine (min_le_right _ _).trans ?_
    have e : shift x μ 1 μ - x μ = 1 := by simp [shift]
    rw [e, ZMod.val_one_eq_one_mod]
    exact Nat.mod_le _ _
  · intro ν _ hν
    simp [shift, Function.update_of_ne hν]
  · simp

theorem dist_link (p : Plq L) (l : Link L) (hl : l ∈ lkp p) : torusDist p.1 l.1 ≤ 1 := by
  obtain ⟨y, μ, ν⟩ := p
  simp only [lkp, mem_insert, mem_singleton] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · simp [dist_self']
  · exact dist_shift y μ
  · exact dist_shift y ν
  · simp [dist_self']

/-! ### degrees -/

def cover (l : Link L) : Finset (Plq L) :=
  (univ : Finset (Fin 4)).biUnion (fun α =>
    {(l.1, l.2, α), (l.1, α, l.2), (shift l.1 α (-1), α, l.2), (shift l.1 α (-1), l.2, α)})

theorem shift_back (y : Site L) (μ : Fin 4) : shift (shift y μ 1) μ (-1) = y := by
  funext ν
  by_cases h : ν = μ
  · subst h; simp [shift]
  · simp [shift, Function.update_of_ne h]

theorem mem_cover (p : Plq L) (l : Link L) (hl : l ∈ lkp p) : p ∈ cover l := by
  obtain ⟨y, μ, ν⟩ := p
  simp only [lkp, mem_insert, mem_singleton] at hl
  unfold cover
  rw [mem_biUnion]
  rcases hl with rfl | rfl | rfl | rfl
  · exact ⟨ν, mem_univ _, by simp⟩
  · refine ⟨μ, mem_univ _, ?_⟩
    simp [shift_back]
  · refine ⟨ν, mem_univ _, ?_⟩
    simp [shift_back]
  · exact ⟨μ, mem_univ _, by simp⟩

theorem card_cover (l : Link L) : (cover l).card ≤ 16 := by
  unfold cover
  refine card_biUnion_le.trans ?_
  calc _ ≤ ∑ _α : Fin 4, 4 := sum_le_sum (fun α _ => card_le_four)
    _ = 16 := by simp

theorem card_lkp (p : Plq L) : (lkp p).card ≤ 4 := by
  obtain ⟨y, μ, ν⟩ := p
  exact card_le_four

open Classical in
theorem card_touch (s : Finset (Link L)) :
    (univ.filter (fun q : Plq L => ¬ Disjoint (lkp q) s)).card ≤ s.card * 16 := by
  refine (card_le_card (t := s.biUnion cover) (fun q hq => ?_)).trans
    (card_biUnion_le.trans ((sum_le_card_nsmul _ _ 16 (fun l _ => card_cover l)).trans (by simp)))
  obtain ⟨l, hl, hs⟩ := not_disjoint_iff.mp (mem_filter.mp hq).2
  exact mem_biUnion.mpr ⟨l, hs, mem_cover q l hl⟩

/-- the links of the plaquettes at `x` -/
def At (x : Site L) : Finset (Link L) := ((Bs L).filter (fun p => p.1 = x)).biUnion lkp

theorem card_At (x : Site L) : (At x).card ≤ 64 := by
  unfold At
  have h : ((Bs L).filter (fun p => p.1 = x)).card ≤ 16 := by
    have : (Bs L).filter (fun p => p.1 = x) ⊆ (univ : Finset (Fin 4 × Fin 4)).image (fun m => (x, m)) := by
      intro p hp
      have := (mem_filter.mp hp).2
      exact mem_image.mpr ⟨p.2, mem_univ _, by rw [← this]⟩
    exact (card_le_card this).trans (card_image_le.trans (by simp))
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 4 (fun p _ => card_lkp p)).trans ?_)
  simp only [smul_eq_mul]; omega

open Classical in
theorem degR (x : Site L) (a : Option (Plq L)) :
    (@Finset.filter (Option (Plq L)) (CL.adjR lkp (At x) a) (Classical.decPred _) univ).card ≤ 1100 := by
  cases a with
  | none =>
    have : (univ.filter (CL.adjR lkp (At x) none))
        ⊆ (univ.filter (fun q : Plq L => ¬ Disjoint (lkp q) (At x))).image some := by
      intro b hb
      have hb' := (mem_filter.mp hb).2
      cases b with
      | none => exact hb'.elim
      | some q => exact mem_image.mpr ⟨q, mem_filter.mpr ⟨mem_univ _, hb'⟩, rfl⟩
    refine (card_le_card this).trans (card_image_le.trans ((card_touch _).trans ?_))
    have := card_At x; omega
  | some p =>
    have : (univ.filter (CL.adjR lkp (At x) (some p)))
        ⊆ insert none ((univ.filter (fun q : Plq L => ¬ Disjoint (lkp q) (lkp p))).image some) := by
      intro b hb
      have hb' := (mem_filter.mp hb).2
      cases b with
      | none => exact mem_insert_self _ _
      | some q =>
        exact mem_insert_of_mem (mem_image.mpr ⟨q, mem_filter.mpr ⟨mem_univ _, fun d => hb' d.symm⟩, rfl⟩)
    refine (card_le_card this).trans ((card_insert_le _ _).trans ?_)
    have h1 := (card_image_le (f := some)).trans (card_touch (lkp p))
    have h2 := card_lkp p
    omega

/-! ### chains between two sites are long -/

theorem chain_long (x y : Site L) : ∀ C ∈ CL.Chains lkp (At x) (Bs L) (At y), (torusDist x y - 1) / 2 ≤ C.card := by
  intro C hC
  classical
  rw [CL.Chains, mem_filter] at hC
  obtain ⟨-, hfix, hreach⟩ := hC
  set φ : Option (Plq L) → ℕ := fun a => match a with
    | none => 0
    | some p => (torusDist x p.1 + 1) / 2 with hφ
  have hAt : ∀ (z : Site L) (l : Link L), l ∈ At z → torusDist z l.1 ≤ 1 := by
    intro z l hl
    obtain ⟨p, hp, hlp⟩ := mem_biUnion.mp hl
    rw [← (mem_filter.mp hp).2]
    exact dist_link p l hlp
  have hnear : ∀ p : Plq L, ¬ Disjoint (lkp p) (At x) → torusDist x p.1 ≤ 2 := by
    intro p h
    obtain ⟨l, hlp, hlx⟩ := not_disjoint_iff.mp h
    have a := hAt x l hlx
    have b := dist_link p l hlp
    rw [dist_comm'] at b
    exact (dist_tri x l.1 p.1).trans (by omega)
  have hshare : ∀ p q : Plq L, ¬ Disjoint (lkp p) (lkp q) → torusDist p.1 q.1 ≤ 2 := by
    intro p q h
    obtain ⟨l, hlp, hlq⟩ := not_disjoint_iff.mp h
    have a := dist_link p l hlp
    have b := dist_link q l hlq
    rw [dist_comm'] at b
    exact (dist_tri p.1 l.1 q.1).trans (by omega)
  have hstep : ∀ a b, CL.adjR lkp (At x) a b → φ b ≤ φ a + 1 := by
    rintro (_ | p) (_ | q) h
    · exact h.elim
    · have := hnear q h; simp only [hφ]; omega
    · simp only [hφ]; omega
    · have a := hshare p q h
      have b := dist_tri x p.1 q.1
      simp only [hφ]; omega
  obtain ⟨l, hlV, hly⟩ := not_disjoint_iff.mp hreach
  have hl2 := hAt y l hly
  rw [dist_comm'] at hl2
  have htri := dist_tri x l.1 y
  rcases mem_union.mp hlV with h | h
  · have := hAt x l h; omega
  · obtain ⟨p, hp, hlp⟩ := mem_biUnion.mp h
    have a := CL.le_card_of_height lkp (At x) φ rfl hstep C hfix p hp
    have b := dist_link p l hlp
    have c := dist_tri x p.1 l.1
    simp only [hφ] at a
    omega

/-! ### the Wilson expectation -/

theorem action_eq (β : ℝ) (U : Cfg N L) :
    Real.exp (-wilsonAction β U) = Real.exp (-(2 * β * (Bs L).card)) * CL.wt (hw β) (Bs L) U := by
  have e : ∑ x : Site L, plaqDensity U x = ∑ p ∈ Bs L, act p U := by
    unfold Bs plaqDensity
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl (fun x _ => ?_)
    rw [Fintype.sum_prod_type]
    rfl
  have w : CL.wt (hw β) (Bs L) U = Real.exp (∑ p ∈ Bs L, β * (2 - act p U)) := by
    unfold CL.wt hw
    rw [Real.exp_sum]
    exact prod_congr rfl (fun p _ => by ring)
  rw [w, ← Real.exp_add]
  congr 1
  unfold wilsonAction
  rw [e, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

theorem wilsonExp_eq [MeasurableSpace (SU N)] (μG : Measure (SU N)) [IsProbabilityMeasure μG] (β : ℝ)
    (F : Cfg N L → ℝ) :
    wilsonExp L μG β F = (∫ U, F U * CL.wt (hw β) (Bs L) U ∂(Measure.pi fun _ : Link L => μG))
      / (∫ U, CL.wt (hw β) (Bs L) U ∂(Measure.pi fun _ : Link L => μG)) := by
  unfold wilsonExp
  simp_rw [action_eq]
  have e : ∀ U : Cfg N L, F U * (Real.exp (-(2 * β * (Bs L).card)) * CL.wt (hw β) (Bs L) U)
      = Real.exp (-(2 * β * (Bs L).card)) * (F U * CL.wt (hw β) (Bs L) U) := fun U => by ring
  simp_rw [e]
  rw [integral_const_mul, integral_const_mul]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

theorem dens_bound (hN : 0 < N) (U : Cfg N L) (x : Site L) : |plaqDensity U x| ≤ 32 := by
  unfold plaqDensity
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ μ : Fin 4, |∑ ν : Fin 4, if μ < ν then 1 - reTr (plaquette U x μ ν) else 0| ≤ 8 := by
    intro μ
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ 2 (fun ν _ => ?_)).trans (by norm_num)
    split
    · have h := act_bounds hN ((x, μ, ν) : Plq L) U
      unfold act at h
      rw [abs_of_nonneg h.1]; exact h.2
    · simp
  refine (sum_le_card_nsmul _ _ 8 (fun μ _ => this μ)).trans (by norm_num)

theorem dens_local (x : Site L) (U V : Cfg N L) (h : ∀ l ∈ At x, U l = V l) :
    plaqDensity U x = plaqDensity V x := by
  unfold plaqDensity
  refine sum_congr rfl (fun μ _ => sum_congr rfl (fun ν _ => ?_))
  split
  · rename_i hlt
    have hp : ((x, μ, ν) : Plq L) ∈ (Bs L).filter (fun p => p.1 = x) := by simp [Bs, hlt]
    exact act_local (x, μ, ν) U V (fun l hl => h l (mem_biUnion.mpr ⟨_, hp, hl⟩))
  · rfl

theorem dens_meas [MeasurableSpace (SU N)] [BorelSpace (SU N)] (x : Site L) :
    Measurable (fun U : Cfg N L => plaqDensity U x) := by
  unfold plaqDensity
  refine Finset.measurable_sum _ (fun μ _ => Finset.measurable_sum _ (fun ν _ => ?_))
  split
  · exact (act_cont ((x, μ, ν) : Plq L)).measurable
  · exact measurable_const

end CL.T


namespace CL

section Area
variable {ι E X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace E] [Fintype X] [DecidableEq X]
variable (ν : ι → Measure E) [∀ i, IsProbabilityMeasure (ν i)] (lk : X → Finset ι) (A : Finset ι)
variable (h : X → (ι → E) → ℝ) (B : Finset X)

/-- Expansion of `∫ F Π(1+h)` by the reached part of each set of plaquettes: sets that are not `Good` are assumed to
contribute nothing, the others at most `ε^{|C|} Z`. -/
theorem expand_le (ε : ℝ) (hh : ∀ p, Measurable (h p)) (h0 : ∀ p x, 0 ≤ h p x) (h1 : ∀ p x, h p x ≤ ε)
    (F : (ι → E) → ℂ) (hF : Measurable F) (hF1 : ∀ x, ‖F x‖ ≤ 1)
    (Good : Finset X → Prop) [DecidablePred Good]
    (hvan : ∀ C ⊆ B, Rch lk A C = C → ¬ Good C →
      ∫ x, F x * (((∏ p ∈ C, h p x) * ∏ p ∈ Far lk A B C, (1 + h p x) : ℝ) : ℂ) ∂Measure.pi ν = 0) :
    ‖∫ x, F x * (wt h B x : ℂ) ∂Measure.pi ν‖
      ≤ (∫ x, wt h B x ∂Measure.pi ν)
        * ∑ C ∈ B.powerset.filter (fun C => (@decEq (Finset X) _ (Rch lk A C) C).decide = true ∧ Good C), ε ^ C.card := by
  classical
  set μ := Measure.pi ν with hμ
  have hm : ∀ S : Finset X, Measurable (fun x => ∏ p ∈ S, h p x) := fun S =>
    Finset.measurable_prod _ (fun p _ => hh p)
  have hb : ∀ (S : Finset X) x, 0 ≤ ∏ p ∈ S, h p x ∧ ∏ p ∈ S, h p x ≤ |ε| ^ S.card := by
    intro S x
    refine ⟨prod_nonneg (fun p _ => h0 p x), ?_⟩
    rw [← prod_const]
    exact prod_le_prod (fun p _ => h0 p x) (fun p _ => (h1 p x).trans (le_abs_self _))
  have hwm : Measurable (wt h B) := Finset.measurable_prod _ (fun p _ => (hh p).const_add 1)
  have hw0 : ∀ x, 0 ≤ wt h B x := fun x => prod_nonneg (fun p _ => by linarith [h0 p x])
  have iw : Integrable (wt h B) μ := by
    refine int_bdd μ _ hwm ((1 + |ε|) ^ B.card) (fun x => ?_)
    rw [abs_of_nonneg (hw0 x), ← prod_const]
    exact prod_le_prod (fun p _ => by linarith [h0 p x]) (fun p _ => by linarith [h1 p x, le_abs_self ε])
  have it : ∀ S : Finset X, Integrable (fun x => F x * ((∏ p ∈ S, h p x : ℝ) : ℂ)) μ := by
    intro S
    refine Integrable.of_bound (hF.mul (Complex.measurable_ofReal.comp (hm S))).aestronglyMeasurable
      (|ε| ^ S.card) (ae_of_all _ (fun x => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb S x).1]
    calc ‖F x‖ * ∏ p ∈ S, h p x ≤ 1 * |ε| ^ S.card := mul_le_mul (hF1 x) (hb S x).2 (hb S x).1 zero_le_one
      _ = _ := one_mul _
  have hexp : ∫ x, F x * (wt h B x : ℂ) ∂μ = ∑ S ∈ B.powerset, ∫ x, F x * ((∏ p ∈ S, h p x : ℝ) : ℂ) ∂μ := by
    rw [← integral_finsetSum _ (fun S _ => it S)]
    refine integral_congr_ae (ae_of_all _ (fun x => ?_))
    simp only [wt]
    rw [prod_one_add, Complex.ofReal_sum, mul_sum]
  have hfib := (sum_fiberwise_of_maps_to (s := B.powerset) (t := B.powerset) (g := fun S => Rch lk A S)
    (fun S hS => mem_powerset.mpr ((Rch_subset lk A S).trans (mem_powerset.mp hS)))
    (fun S => ∫ x, F x * ((∏ p ∈ S, h p x : ℝ) : ℂ) ∂μ)).symm
  set Z := ∫ x, wt h B x ∂μ with hZ
  have hbound : ∀ C ∈ B.powerset,
      ‖∑ S ∈ B.powerset.filter (fun S => Rch lk A S = C), ∫ x, F x * ((∏ p ∈ S, h p x : ℝ) : ℂ) ∂μ‖
        ≤ if (Rch lk A C = C ∧ Good C) then ε ^ C.card * Z else 0 := by
    intro C hC
    rw [mem_powerset] at hC
    by_cases hfix : Rch lk A C = C
    swap
    · have : B.powerset.filter (fun S => Rch lk A S = C) = ∅ := by
        rw [filter_eq_empty_iff]
        intro S _ hS
        apply hfix; rw [← hS]; exact Rch_idem lk A S
      rw [this, sum_empty, norm_zero, if_neg (fun h => hfix h.1)]
    have hdis := Far_disj lk A (B := B) hfix
    have hinj : Set.InjOn (fun T => C ∪ T) ((Far lk A B C).powerset : Set (Finset X)) := by
      intro T hT T' hT' e
      rw [mem_coe, mem_powerset] at hT hT'
      have a := union_sdiff_cancel_left (hdis.mono_right hT)
      have b := union_sdiff_cancel_left (hdis.mono_right hT')
      simp only at e
      rw [← a, ← b, e]
    have e : ∑ S ∈ B.powerset.filter (fun S => Rch lk A S = C), ∫ x, F x * ((∏ p ∈ S, h p x : ℝ) : ℂ) ∂μ
        = ∫ x, F x * (((∏ p ∈ C, h p x) * ∏ p ∈ Far lk A B C, (1 + h p x) : ℝ) : ℂ) ∂μ := by
      rw [fiber_eq lk A hC hfix, sum_image hinj, ← integral_finsetSum _ (fun T _ => it _)]
      refine integral_congr_ae (ae_of_all _ (fun x => ?_))
      simp only
      rw [← mul_sum, ← Complex.ofReal_sum, prod_one_add, mul_sum]
      congr 2
      refine sum_congr rfl (fun T hT => ?_)
      rw [mem_powerset] at hT
      rw [prod_union (hdis.mono_right hT)]
    rw [e]
    by_cases hg : Good C
    swap
    · rw [hvan C hC hfix hg, norm_zero, if_neg (fun h => hg h.2)]
    rw [if_pos ⟨hfix, hg⟩]
    have hε : C = ∅ ∨ 0 ≤ ε := by
      rcases C.eq_empty_or_nonempty with h | ⟨p, _⟩
      · exact Or.inl h
      · rcases isEmpty_or_nonempty (ι → E) with he | ⟨⟨x⟩⟩
        · exfalso
          have : IsProbabilityMeasure μ := by infer_instance
          have u := this.measure_univ
          rw [Set.univ_eq_empty_iff.mpr he, measure_empty] at u
          exact zero_ne_one u
        · exact Or.inr ((h0 p x).trans (h1 p x))
    have hCp : ∀ x, ∏ p ∈ C, h p x ≤ ε ^ C.card := by
      intro x
      rw [← prod_const]
      exact prod_le_prod (fun p _ => h0 p x) (fun p _ => h1 p x)
    have hCn : 0 ≤ ε ^ C.card := by
      rcases hε with h | h
      · simp [h]
      · exact pow_nonneg h _
    have hpt : ∀ x, ‖F x * (((∏ p ∈ C, h p x) * ∏ p ∈ Far lk A B C, (1 + h p x) : ℝ) : ℂ)‖
        ≤ ε ^ C.card * wt h B x := by
      intro x
      have hf0 : 0 ≤ ∏ p ∈ Far lk A B C, (1 + h p x) := prod_nonneg (fun p _ => by linarith [h0 p x])
      have hf1 : ∏ p ∈ Far lk A B C, (1 + h p x) ≤ wt h B x := by
        have hsub : Far lk A B C ⊆ B := fun t ht => ((mem_Far lk A).mp ht).1
        unfold wt
        rw [← prod_sdiff hsub]
        refine le_mul_of_one_le_left hf0 ?_
        calc (1:ℝ) = ∏ _p ∈ B \ Far lk A B C, (1:ℝ) := by simp
          _ ≤ _ := prod_le_prod (fun _ _ => zero_le_one) (fun p _ => by linarith [h0 p x])
      have hc0 : 0 ≤ ∏ p ∈ C, h p x := prod_nonneg (fun p _ => h0 p x)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc0 hf0)]
      calc ‖F x‖ * ((∏ p ∈ C, h p x) * ∏ p ∈ Far lk A B C, (1 + h p x))
          ≤ 1 * (ε ^ C.card * wt h B x) :=
            mul_le_mul (hF1 x) (mul_le_mul (hCp x) hf1 hf0 hCn) (mul_nonneg hc0 hf0) zero_le_one
        _ = _ := one_mul _
    have := norm_integral_le_of_norm_le (iw.const_mul (ε ^ C.card)) (ae_of_all _ hpt)
    rwa [integral_const_mul] at this
  rw [hexp, hfib]
  refine (norm_sum_le _ _).trans ((sum_le_sum hbound).trans (le_of_eq ?_))
  rw [mul_sum, sum_filter]
  refine sum_congr rfl (fun C _ => ?_)
  simp only [decide_eq_true_eq]
  split
  · exact mul_comm _ _
  · rfl

/-! ### counting sets grown from many links: the touching plaquettes are strung on an auxiliary path -/

open Classical in
noncomputable def Touch : Finset X := univ.filter (fun p => ¬ Disjoint (lk p) A)

noncomputable def adjP : Fin ((Touch lk A).card + 1) ⊕ X → Fin ((Touch lk A).card + 1) ⊕ X → Prop
  | .inl i, .inl j => (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1
  | .inl i, .inr p => ∃ hp : p ∈ Touch lk A, ((Touch lk A).equivFin ⟨p, hp⟩ : ℕ) = i
  | .inr p, .inl i => ∃ hp : p ∈ Touch lk A, ((Touch lk A).equivFin ⟨p, hp⟩ : ℕ) = i
  | .inr p, .inr q => ¬ Disjoint (lk p) (lk q)

theorem adjP_symm : ∀ a b, adjP lk A a b → adjP lk A b a := by
  rintro (i | p) (j | q) h
  · exact Or.symm h
  · exact h
  · exact h
  · exact fun d => h d.symm

open Classical in
theorem degP (D : ℕ) (hD : ∀ p : X, (univ.filter (fun q => ¬ Disjoint (lk p) (lk q))).card ≤ D)
    (a : Fin ((Touch lk A).card + 1) ⊕ X) : (univ.filter (adjP lk A a)).card ≤ D + 3 := by
  have small : ∀ (s : Finset (Fin ((Touch lk A).card + 1))) (n : ℕ), (∀ j ∈ s, (j:ℕ) = n) → s.card ≤ 1 := by
    intro s n h
    exact card_le_one.mpr (fun x hx y hy => Fin.ext ((h x hx).trans (h y hy).symm))
  cases a with
  | inl i =>
    have hsub : univ.filter (adjP lk A (.inl i)) ⊆
        ((univ.filter (fun j : Fin ((Touch lk A).card + 1) => (j:ℕ) = i + 1)).image Sum.inl
          ∪ (univ.filter (fun j : Fin ((Touch lk A).card + 1) => (j:ℕ) = i - 1 ∧ (i:ℕ) = j + 1)).image Sum.inl)
          ∪ (univ.filter (fun p : X => ∃ hp : p ∈ Touch lk A, ((Touch lk A).equivFin ⟨p, hp⟩ : ℕ) = i)).image Sum.inr := by
      intro b hb
      have hb' := (mem_filter.mp hb).2
      cases b with
      | inl j =>
        refine mem_union_left _ ?_
        rcases hb' with h | h
        · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, h⟩))
        · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, by omega, h⟩))
      | inr p => exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hb'⟩))
    have c1 := small (univ.filter (fun j : Fin ((Touch lk A).card + 1) => (j:ℕ) = i + 1)) (i+1)
      (fun j hj => (mem_filter.mp hj).2)
    have c2 := small (univ.filter (fun j : Fin ((Touch lk A).card + 1) => (j:ℕ) = i - 1 ∧ (i:ℕ) = j + 1)) (i-1)
      (fun j hj => (mem_filter.mp hj).2.1)
    have c3 : (univ.filter (fun p : X => ∃ hp : p ∈ Touch lk A, ((Touch lk A).equivFin ⟨p, hp⟩ : ℕ) = i)).card ≤ 1 := by
      refine card_le_one.mpr (fun x hx y hy => ?_)
      obtain ⟨hx1, hx2⟩ := (mem_filter.mp hx).2
      obtain ⟨hy1, hy2⟩ := (mem_filter.mp hy).2
      have := (Touch lk A).equivFin.injective (Fin.ext (hx2.trans hy2.symm))
      exact congrArg Subtype.val this
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    have := card_union_le
      ((univ.filter (fun j : Fin ((Touch lk A).card + 1) => (j:ℕ) = i + 1)).image (Sum.inl : _ → _ ⊕ X))
      ((univ.filter (fun j : Fin ((Touch lk A).card + 1) => (j:ℕ) = i - 1 ∧ (i:ℕ) = j + 1)).image Sum.inl)
    have d1 := (card_image_le (f := (Sum.inl : _ → Fin ((Touch lk A).card + 1) ⊕ X))
      (s := univ.filter (fun j : Fin ((Touch lk A).card + 1) => (j:ℕ) = i + 1))).trans c1
    have d2 := (card_image_le (f := (Sum.inl : _ → Fin ((Touch lk A).card + 1) ⊕ X))
      (s := univ.filter (fun j : Fin ((Touch lk A).card + 1) => (j:ℕ) = i - 1 ∧ (i:ℕ) = j + 1))).trans c2
    have d3 := (card_image_le (f := (Sum.inr : X → Fin ((Touch lk A).card + 1) ⊕ X))
      (s := univ.filter (fun p : X => ∃ hp : p ∈ Touch lk A, ((Touch lk A).equivFin ⟨p, hp⟩ : ℕ) = i))).trans c3
    omega
  | inr p =>
    have hsub : univ.filter (adjP lk A (.inr p)) ⊆
        (univ.filter (fun j : Fin ((Touch lk A).card + 1) => adjP lk A (.inr p) (.inl j))).image Sum.inl
          ∪ (univ.filter (fun q => ¬ Disjoint (lk p) (lk q))).image Sum.inr := by
      intro b hb
      have hb' := (mem_filter.mp hb).2
      cases b with
      | inl j => exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hb'⟩))
      | inr q => exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hb'⟩))
    have c1 : (univ.filter (fun j : Fin ((Touch lk A).card + 1) => adjP lk A (.inr p) (.inl j))).card ≤ 1 := by
      refine card_le_one.mpr (fun x hx y hy => Fin.ext ?_)
      obtain ⟨hx1, hx2⟩ := (mem_filter.mp hx).2
      obtain ⟨hy1, hy2⟩ := (mem_filter.mp hy).2
      exact hx2.symm.trans hy2
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    have d1 := (card_image_le (f := (Sum.inl : _ → Fin ((Touch lk A).card + 1) ⊕ X))
      (s := univ.filter (fun j : Fin ((Touch lk A).card + 1) => adjP lk A (.inr p) (.inl j)))).trans c1
    have d2 := (card_image_le (f := (Sum.inr : X → Fin ((Touch lk A).card + 1) ⊕ X))
      (s := univ.filter (fun q => ¬ Disjoint (lk p) (lk q)))).trans (hD p)
    omega

/-- the number of reached sets of size `n`, when `A` is touched by many plaquettes -/
theorem count_grown (D : ℕ) (hD : ∀ p : X, (@Finset.filter X (fun q => ¬ Disjoint (lk p) (lk q))
      (Classical.decPred _) univ).card ≤ D) (n : ℕ) (𝒞 : Finset (Finset X))
    (h𝒞 : ∀ C ∈ 𝒞, Rch lk A C = C ∧ C.card = n) :
    𝒞.card ≤ (D + 3) ^ (2 * ((Touch lk A).card + n)) := by
  classical
  set m := (Touch lk A).card with hm
  set S : Finset X → Finset (Fin (m + 1) ⊕ X) := fun C => univ.disjSum C with hS
  have hinj : Function.Injective S := by
    intro a b e
    ext p
    have := Finset.ext_iff.mp e (Sum.inr p)
    simpa [hS] using this
  have key := count_le (adjP lk A) (adjP_symm lk A) (fun a => univ.filter (adjP lk A a))
    (fun a b hab => mem_filter.mpr ⟨mem_univ _, hab⟩) (D := D + 3)
    (fun a => by
      refine degP lk A D (fun p => ?_) a
      convert hD p)
    (Sum.inl 0) (m + 1 + n) (𝒞.image S) (fun s hs => by
      obtain ⟨C, hC, rfl⟩ := mem_image.mp hs
      obtain ⟨hfix, hn⟩ := h𝒞 C hC
      have h0 : (Sum.inl 0 : Fin (m + 1) ⊕ X) ∈ S C := by simp [hS]
      refine ⟨h0, by simp [hS, hn], ?_⟩
      have path : ∀ i (hi : i < m + 1), Reach (adjP lk A) (S C) (Sum.inl 0) (Sum.inl ⟨i, hi⟩) := by
        intro i
        induction i with
        | zero => intro _; exact Relation.ReflTransGen.refl
        | succ i ih =>
          intro hi
          refine Relation.ReflTransGen.tail (ih (Nat.lt_of_succ_lt hi)) ⟨by simp [hS], ?_⟩
          exact Or.inl rfl
      have walk : ∀ b, Reach (adjR lk A) (insertNone C) none b →
          ∀ p, b = some p → Reach (adjP lk A) (S C) (Sum.inl 0) (Sum.inr p) := by
        intro b hb
        induction hb with
        | refl => intro p h; exact absurd h (by simp)
        | @tail a b _ hbc ih =>
          rintro p rfl
          have hpC : p ∈ C := some_mem_insertNone.mp hbc.1
          have hpS : (Sum.inr p : Fin (m + 1) ⊕ X) ∈ S C := by simp [hS, hpC]
          cases a with
          | none =>
            have ht : p ∈ Touch lk A := by
              unfold Touch; exact mem_filter.mpr ⟨mem_univ _, hbc.2⟩
            have hlt : ((Touch lk A).equivFin ⟨p, ht⟩ : ℕ) < m + 1 := Nat.lt_succ_of_lt (Fin.isLt _)
            exact Relation.ReflTransGen.tail (path _ hlt) ⟨hpS, ⟨ht, rfl⟩⟩
          | some q => exact Relation.ReflTransGen.tail (ih q rfl) ⟨hpS, hbc.2⟩
      intro x hx
      cases x with
      | inl i => exact path i.1 i.2
      | inr p =>
        have hp : p ∈ C := by simpa [hS] using hx
        have hp' : p ∈ Rch lk A C := by rw [hfix]; exact hp
        exact walk _ ((mem_Rch lk A).mp hp').2 p rfl)
  rw [card_image_of_injective _ hinj] at key
  refine key.trans (le_of_eq ?_)
  congr 2
  omega

theorem sum_grown (D : ℕ) (hD : ∀ p : X, (@Finset.filter X (fun q => ¬ Disjoint (lk p) (lk q))
      (Classical.decPred _) univ).card ≤ D) (K n0 : ℕ) (hK : (Touch lk A).card ≤ K * n0)
    (ε : ℝ) (hε : 0 ≤ ε) (hq : ((D + 3 : ℕ) : ℝ) ^ (2 * (K + 1)) * ε ≤ 1 / 2)
    (𝒞 : Finset (Finset X)) (h𝒞 : ∀ C ∈ 𝒞, Rch lk A C = C ∧ n0 ≤ C.card) :
    ∑ C ∈ 𝒞, ε ^ C.card ≤ 2 * (1 / 2) ^ n0 := by
  classical
  set q : ℝ := ((D + 3 : ℕ) : ℝ) ^ (2 * (K + 1)) * ε with hqd
  have hq0 : 0 ≤ q := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hε
  have hmaps : ∀ C ∈ 𝒞, C.card ∈ Ico n0 (Fintype.card X + 1) := fun C hC =>
    mem_Ico.mpr ⟨(h𝒞 C hC).2, Nat.lt_succ_of_le (card_le_univ C)⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hle : ∀ n ∈ Ico n0 (Fintype.card X + 1),
      ∑ C ∈ 𝒞.filter (fun C => C.card = n), ε ^ C.card ≤ q ^ n := by
    intro n hn
    have hn0 := (mem_Ico.mp hn).1
    have hc : (𝒞.filter (fun C => C.card = n)).card ≤ (D + 3) ^ (2 * (K + 1) * n) := by
      refine (count_grown lk A D hD n _ (fun C hC => ?_)).trans ?_
      · rw [mem_filter] at hC; exact ⟨(h𝒞 C hC.1).1, hC.2⟩
      refine Nat.pow_le_pow_right (by omega) ?_
      have : (Touch lk A).card ≤ K * n := hK.trans (Nat.mul_le_mul_left _ hn0)
      calc 2 * ((Touch lk A).card + n) ≤ 2 * (K * n + n) := by omega
        _ = 2 * (K + 1) * n := by ring
    rw [sum_congr rfl (fun C hC => by rw [(mem_filter.mp hC).2] : ∀ C ∈ 𝒞.filter
      (fun C => C.card = n), ε ^ C.card = ε ^ n), sum_const, nsmul_eq_mul, hqd, mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (pow_nonneg hε _)
  refine (sum_le_sum hle).trans ((geom_sum_Ico_le_of_lt_one hq0 (by linarith)).trans ?_)
  rw [div_le_iff₀ (by linarith)]
  have := pow_le_pow_left₀ hq0 hq n0
  nlinarith [pow_nonneg hq0 n0, pow_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) n0]

end Area

end CL

/-! ## The `SU(N)` rectangle on the torus -/

namespace CL.W
open YangMills CL.T

variable {L N : ℕ} (R T : ℕ)

def o : Site L := fun _ => 0

/-- the links of the `R × T` rectangle -/
def Lp : Finset (Link L) :=
  (range R).image (fun i : ℕ => (shift (o : Site L) 1 (i : ℤ), (1 : Fin 4)))
  ∪ (range T).image (fun j : ℕ => (shift (shift (o : Site L) 1 (R : ℤ)) 0 (j : ℤ), (0 : Fin 4)))
  ∪ (range R).image (fun i : ℕ => (shift (shift (o : Site L) 1 ((R : ℤ) - 1 - (i : ℤ))) 0 (T : ℤ), (1 : Fin 4)))
  ∪ (range T).image (fun j : ℕ => (shift (o : Site L) 0 ((T : ℤ) - 1 - (j : ℤ)), (0 : Fin 4)))

theorem card_Lp : (Lp (L := L) R T).card ≤ 2 * R + 2 * T := by
  unfold Lp
  refine (card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right (card_union_le _ _) _).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _).trans ?_
  have a : ∀ (n : ℕ) (f : ℕ → Link L), ((range n).image f).card ≤ n := fun n f =>
    card_image_le.trans (by simp)
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (a _ _) (a _ _)) (a _ _)) (a _ _)).trans ?_
  omega

def p1 (U : Cfg N L) : SU N := ((List.range R).map fun i : ℕ => U (shift (o : Site L) 1 (i : ℤ), 1)).prod
def p2 (U : Cfg N L) : SU N := ((List.range T).map fun j : ℕ => U (shift (shift (o : Site L) 1 (R : ℤ)) 0 (j : ℤ), 0)).prod
def p3 (U : Cfg N L) : SU N := ((List.range R).map fun i : ℕ =>
      (U (shift (shift (o : Site L) 1 ((R : ℤ) - 1 - (i : ℤ))) 0 (T : ℤ), 1))⁻¹).prod
def p4 (U : Cfg N L) : SU N := ((List.range T).map fun j : ℕ => (U (shift (o : Site L) 0 ((T : ℤ) - 1 - (j : ℤ)), 0))⁻¹).prod
def hol (U : Cfg N L) : SU N := p1 R U * p2 R T U * p3 R T U * p4 T U

noncomputable def V (U : Cfg N L) : ℂ := ((hol R T U : Matrix (Fin N) (Fin N) ℂ).trace) / (N : ℂ)

theorem loop_eq (U : Cfg N L) : YangMills.wilsonLoop R T U = (V R T U).re := by
  have h : YangMills.wilsonLoop R T U = reTr (hol R T U) := by
    -- the platform's lists are `List ℤ` (the cast is elaborated on the whole range), so move the cast into the map
    simp only [YangMills.wilsonLoop, List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map]
    rfl
  rw [h]
  unfold reTr V
  rw [Complex.div_natCast_re]

theorem V_norm (hN : 0 < N) (U : Cfg N L) : ‖V R T U‖ ≤ 1 := by
  have hu : (hol R T U : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (hol R T U).2).1
  have h1 : ‖(hol R T U : Matrix (Fin N) (Fin N) ℂ).trace‖ ≤ N := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖Matrix.diag (hol R T U : Matrix (Fin N) (Fin N) ℂ) i‖ ≤ ∑ _i : Fin N, (1:ℝ) :=
          sum_le_sum (fun i _ => entry_norm_bound_of_unitary hu i i)
      _ = N := by simp
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  unfold V
  rw [norm_div, Complex.norm_natCast, div_le_one hN']
  exact h1

theorem cont_inv : Continuous (fun g : SU N => g⁻¹) :=
  continuous_induced_rng.mpr (continuous_subtype_val.star)

theorem V_cont : Continuous (V (L := L) (N := N) R T) := by
  have c1 : Continuous (p1 (L := L) (N := N) R) :=
    continuous_list_prod _ (fun i _ => continuous_apply _)
  have c2 : Continuous (p2 (L := L) (N := N) R T) :=
    continuous_list_prod _ (fun i _ => continuous_apply _)
  have c3 : Continuous (p3 (L := L) (N := N) R T) :=
    continuous_list_prod _ (fun i _ => cont_inv.comp (continuous_apply _))
  have c4 : Continuous (p4 (L := L) (N := N) T) :=
    continuous_list_prod _ (fun i _ => cont_inv.comp (continuous_apply _))
  have c : Continuous (hol (L := L) (N := N) R T) := ((c1.mul c2).mul c3).mul c4
  unfold V
  exact ((continuous_subtype_val.comp c).matrix_trace).div_const _

theorem V_local (U U' : Cfg N L) (h : ∀ l ∈ Lp R T, U l = U' l) : V R T U = V R T U' := by
  have e1 : p1 R U = p1 R U' := by
    unfold p1; congr 1
    refine List.map_congr_left (fun i hi => h _ ?_)
    rw [List.mem_range] at hi
    exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_range.mpr hi))))
  have e2 : p2 R T U = p2 R T U' := by
    unfold p2; congr 1
    refine List.map_congr_left (fun i hi => h _ ?_)
    rw [List.mem_range] at hi
    exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hi))))
  have e3 : p3 R T U = p3 R T U' := by
    unfold p3; congr 1
    refine List.map_congr_left (fun i hi => congrArg (·⁻¹) (h _ ?_))
    rw [List.mem_range] at hi
    exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hi)))
  have e4 : p4 T U = p4 T U' := by
    unfold p4; congr 1
    refine List.map_congr_left (fun i hi => congrArg (·⁻¹) (h _ ?_))
    rw [List.mem_range] at hi
    exact mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hi))
  unfold V hol
  rw [e1, e2, e3, e4]

/-! ### the centre -/

noncomputable def om (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)

theorem om_unit (N : ℕ) : om N * star (om N) = 1 := by
  have : ‖om N‖ = 1 := by
    unfold om
    rw [show (2 * (Real.pi:ℂ) * Complex.I / N) = ((2 * Real.pi / N : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, this]
  norm_num

noncomputable def zc (hN : N ≠ 0) : SU N :=
  ⟨om N • (1 : Matrix (Fin N) (Fin N) ℂ), by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [star_smul, star_one, smul_mul_smul_comm, om_unit, one_mul, one_smul]
    · rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
      exact (Complex.isPrimitiveRoot_exp N hN).pow_eq_one⟩

theorem zc_central (hN : N ≠ 0) (g : SU N) : zc hN * g = g * zc hN := by
  apply Subtype.ext
  show (om N • (1 : Matrix (Fin N) (Fin N) ℂ)) * (g : Matrix (Fin N) (Fin N) ℂ)
    = (g : Matrix (Fin N) (Fin N) ℂ) * (om N • 1)
  rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]

theorem pl_central {G : Type*} [Group G] (c1 c2 : G) (h1 : ∀ g, c1 * g = g * c1) (h2 : ∀ g, c2 * g = g * c2)
    (a b d e : G) : (c1 * a) * (c2 * b) * (c1 * d)⁻¹ * (c2 * e)⁻¹ = a * b * d⁻¹ * e⁻¹ := by
  have k1 : ∀ x : G, c1 * x * c1⁻¹ = x := fun x => by rw [h1, mul_inv_cancel_right]
  have k2 : ∀ x : G, c2 * x * c2⁻¹ = x := fun x => by rw [h2, mul_inv_cancel_right]
  calc (c1 * a) * (c2 * b) * (c1 * d)⁻¹ * (c2 * e)⁻¹
      = (c1 * (a * (c2 * b) * d⁻¹) * c1⁻¹) * e⁻¹ * c2⁻¹ := by simp only [mul_inv_rev, mul_assoc]
    _ = a * (c2 * b) * d⁻¹ * e⁻¹ * c2⁻¹ := by rw [k1]
    _ = c2 * (a * b * d⁻¹ * e⁻¹) * c2⁻¹ := by
        have : a * (c2 * b) = c2 * (a * b) := by rw [← mul_assoc, ← h2 a, mul_assoc]
        rw [this]; simp only [mul_assoc]
    _ = a * b * d⁻¹ * e⁻¹ := k2 _

/-- the cut: direction-1 links in column `a` with time coordinate in `(b, t]` -/
def cut (a b t : ℕ) (l : Link L) : Prop :=
  l.2 = 1 ∧ l.1 1 = (a : ZMod (L + 1)) ∧ b < (l.1 0).val ∧ (l.1 0).val ≤ t

instance (a b t : ℕ) : DecidablePred (cut (L := L) a b t) := fun l => by unfold cut; infer_instance

/-- rotate by the centre the cut links lying in `W` -/
noncomputable def tw (hN : N ≠ 0) (a b t : ℕ) (W : Finset (Link L)) (U : Cfg N L) : Cfg N L :=
  fun l => (if cut a b t l ∧ l ∈ W then zc hN else 1) * U l

theorem if_central (hN : N ≠ 0) (P : Prop) [Decidable P] (g : SU N) :
    (if P then zc hN else 1) * g = g * (if P then zc hN else 1) := by
  split
  · exact zc_central hN g
  · rw [one_mul, mul_one]

theorem val_succ (v : ZMod (L + 1)) : (v + 1).val = if v.val = L then 0 else v.val + 1 := by
  have h := ZMod.val_lt v
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  split
  · rename_i e; rw [e, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem plaq_tw (hN : N ≠ 0) (a b t : ℕ) (hbt : b < t) (ht : t ≤ L) (W : Finset (Link L)) (p : Plq L)
    (hp : p.2.1 < p.2.2) (hW : lkp p ⊆ W)
    (hmiss : ¬ (p.2.1 = 0 ∧ p.2.2 = 1 ∧ p.1 1 = (a : ZMod (L + 1)) ∧ ((p.1 0).val = b ∨ (p.1 0).val = t)))
    (U : Cfg N L) : plaquette (tw hN a b t W U) p.1 p.2.1 p.2.2 = plaquette U p.1 p.2.1 p.2.2 := by
  obtain ⟨y, μ, ν⟩ := p
  simp only at hp hmiss ⊢
  have m1 : (y, μ) ∈ W := hW (by simp [lkp])
  have m2 : (shift y μ 1, ν) ∈ W := hW (by simp [lkp])
  have m3 : (shift y ν 1, μ) ∈ W := hW (by simp [lkp])
  have m4 : (y, ν) ∈ W := hW (by simp [lkp])
  have same : ∀ (κ lam : Fin 4), (lam = 1 → κ ≠ 0 ∧ κ ≠ 1) → (cut a b t (shift y κ 1, lam) ↔ cut a b t (y, lam)) := by
    intro κ lam h
    unfold cut
    by_cases hl : lam = 1
    · obtain ⟨k0, k1⟩ := h hl
      have e0 : shift y κ 1 0 = y 0 := by simp [shift, Function.update_of_ne (Ne.symm k0)]
      have e1 : shift y κ 1 1 = y 1 := by simp [shift, Function.update_of_ne (Ne.symm k1)]
      simp only [e0, e1]
    · simp [hl]
  have c13 : cut a b t (shift y ν 1, μ) ↔ cut a b t (y, μ) := by
    refine same ν μ (fun h => ?_)
    subst h
    exact ⟨fun e => by rw [e] at hp; exact absurd hp (by decide), fun e => by rw [e] at hp; exact lt_irrefl _ hp⟩
  have c24 : cut a b t (shift y μ 1, ν) ↔ cut a b t (y, ν) := by
    by_cases hν : ν = 1
    swap
    · unfold cut; simp [hν]
    have hμ : μ = 0 := by
      rw [hν] at hp
      exact Fin.ext (by have := Fin.lt_def.mp hp; simp at this; omega)
    subst hμ; subst hν
    have e1 : shift y 0 1 1 = y 1 := by simp [shift]
    have e0 : shift y 0 1 0 = y 0 + 1 := by simp [shift]
    unfold cut
    simp only [e0, e1, true_and]
    by_cases ha : y 1 = (a : ZMod (L + 1))
    swap
    · simp [ha]
    have hne : (y 0).val ≠ b ∧ (y 0).val ≠ t :=
      ⟨fun e => hmiss ⟨rfl, rfl, ha, Or.inl e⟩, fun e => hmiss ⟨rfl, rfl, ha, Or.inr e⟩⟩
    have hv := ZMod.val_lt (y 0)
    simp only [ha, true_and, val_succ]
    split <;> omega
  unfold plaquette tw
  simp only [m1, m2, m3, m4, and_true, c13, c24]
  exact pl_central _ _ (if_central hN _) (if_central hN _) _ _ _ _

theorem prod_one_central {G : Type*} [Group G] (z : G) (hz : ∀ g, z * g = g * z) (i0 : ℕ) (g : ℕ → G) :
    ∀ l : List ℕ, (l.map (fun i => ((if i = i0 then z else 1) * g i)⁻¹)).prod
      = (z⁻¹) ^ (l.count i0) * (l.map (fun i => (g i)⁻¹)).prod := by
  have hz' : ∀ x, Commute x z⁻¹ := fun x => (show Commute x z from (hz x).symm).inv_right
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    by_cases h : a = i0
    · subst h
      rw [if_pos rfl, List.count_cons_self, mul_inv_rev, pow_succ']
      have c1 : Commute (g a)⁻¹ z⁻¹ := hz' _
      have c2 : ∀ n, Commute (g a)⁻¹ ((z⁻¹) ^ n) := fun n => c1.pow_right n
      rw [c1.eq]
      simp only [mul_assoc]
      rw [← mul_assoc (g a)⁻¹, (c2 _).eq, mul_assoc]
    · rw [if_neg h, one_mul, List.count_cons_of_ne h]
      have c2 : Commute (g a)⁻¹ ((z⁻¹) ^ (l.count i0)) := (hz' _).pow_right _
      rw [← mul_assoc, c2.eq, mul_assoc]

theorem hol_tw (hN : N ≠ 0) (a b t : ℕ) (ha : a < R) (hb : b < T) (hTt : T ≤ t) (hR : R ≤ L + 1) (hT : T ≤ L)
    (W : Finset (Link L)) (hW : Lp R T ⊆ W) (U : Cfg N L) :
    hol R T (tw hN a b t W U) = (zc hN)⁻¹ * hol R T U := by
  have off : ∀ (l : Link L), (l.2 = 1 → (l.1 0).val = 0) → tw hN a b t W U l = U l := by
    intro l h
    unfold tw
    rw [if_neg, one_mul]
    rintro ⟨⟨h1, -, h2, -⟩, -⟩
    rw [h h1] at h2
    omega
  have e1 : p1 R (tw hN a b t W U) = p1 R U := by
    unfold p1; congr 1
    refine List.map_congr_left (fun i _ => off _ (fun _ => ?_))
    simp [shift, o]
  have e2 : p2 R T (tw hN a b t W U) = p2 R T U := by
    unfold p2; congr 1
    refine List.map_congr_left (fun i _ => off _ (fun h => ?_))
    exact absurd h (show (0 : Fin 4) ≠ 1 by decide)
  have e4 : p4 T (tw hN a b t W U) = p4 T U := by
    unfold p4; congr 1
    refine List.map_congr_left (fun i _ => congrArg (·⁻¹) (off _ (fun h => ?_)))
    exact absurd h (show (0 : Fin 4) ≠ 1 by decide)
  have e3 : p3 R T (tw hN a b t W U) = (zc hN)⁻¹ * p3 R T U := by
    set g : ℕ → SU N := fun i => U (shift (shift (o : Site L) 1 ((R : ℤ) - 1 - (i : ℤ))) 0 (T : ℤ), 1) with hg
    have : p3 R T (tw hN a b t W U)
        = ((List.range R).map (fun i => ((if i = R - 1 - a then zc hN else 1) * g i)⁻¹)).prod := by
      unfold p3; congr 1
      refine List.map_congr_left (fun i hi => ?_)
      rw [List.mem_range] at hi
      unfold tw
      congr 2
      have mW : (shift (shift (o : Site L) 1 ((R : ℤ) - 1 - (i : ℤ))) 0 (T : ℤ), (1 : Fin 4)) ∈ W :=
        hW (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hi))))
      have y0 : (shift (shift (o : Site L) 1 ((R : ℤ) - 1 - (i : ℤ))) 0 (T : ℤ)) 0 = (T : ZMod (L + 1)) := by
        simp [shift, o]
      have y1 : (shift (shift (o : Site L) 1 ((R : ℤ) - 1 - (i : ℤ))) 0 (T : ℤ)) 1
          = ((R - 1 - i : ℕ) : ZMod (L + 1)) := by
        have : ((R - 1 - i : ℕ) : ℤ) = (R : ℤ) - 1 - (i : ℤ) := by omega
        rw [← Int.cast_natCast (R := ZMod (L + 1)) (R - 1 - i), this]
        simp [shift, o]
      have vT : (T : ZMod (L + 1)).val = T := ZMod.val_natCast_of_lt (by omega)
      have inj : ((R - 1 - i : ℕ) : ZMod (L + 1)) = (a : ZMod (L + 1)) ↔ i = R - 1 - a := by
        constructor
        · intro h
          have := congrArg ZMod.val h
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
          omega
        · intro h
          congr 1; omega
      have : (cut a b t (shift (shift (o : Site L) 1 ((R : ℤ) - 1 - (i : ℤ))) 0 (T : ℤ), (1 : Fin 4))
          ∧ (shift (shift (o : Site L) 1 ((R : ℤ) - 1 - (i : ℤ))) 0 (T : ℤ), (1 : Fin 4)) ∈ W) ↔ i = R - 1 - a := by
        unfold cut
        simp only [y0, y1, vT, true_and, inj, mW, and_true]
        exact ⟨fun h => h.1, fun h => ⟨h, hb, hTt⟩⟩
      simp only [this]
    rw [this, prod_one_central (zc hN) (zc_central hN) (R - 1 - a) g,
      List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr (by omega)), pow_one]
    rfl
  unfold hol
  rw [e1, e2, e3, e4]
  have c : ∀ x : SU N, x * (zc hN)⁻¹ = (zc hN)⁻¹ * x := fun x =>
    ((show Commute x (zc hN) from (zc_central hN x).symm).inv_right).eq
  simp only [← mul_assoc]
  rw [c (p1 R U * p2 R T U)]
  simp only [mul_assoc]

theorem V_tw (hN : N ≠ 0) (a b t : ℕ) (ha : a < R) (hb : b < T) (hTt : T ≤ t) (hR : R ≤ L + 1) (hT : T ≤ L)
    (W : Finset (Link L)) (hW : Lp R T ⊆ W) (U : Cfg N L) :
    V R T (tw hN a b t W U) = star (om N) * V R T U := by
  unfold V
  rw [hol_tw R T hN a b t ha hb hTt hR hT W hW]
  have : (((zc hN)⁻¹ * hol R T U : SU N) : Matrix (Fin N) (Fin N) ℂ)
      = star (om N) • (hol R T U : Matrix (Fin N) (Fin N) ℂ) := by
    show star (om N • (1 : Matrix (Fin N) (Fin N) ℂ)) * (hol R T U : Matrix (Fin N) (Fin N) ℂ) = _
    rw [star_smul, star_one, Matrix.smul_mul, one_mul]
  rw [this, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]

theorem om_ne (hN : 1 < N) : star (om N) ≠ 1 := by
  intro h
  have : om N = 1 := by
    have := congrArg star h
    rwa [star_star, star_one] at this
  exact (Complex.isPrimitiveRoot_exp N (by omega)).ne_one hN this

theorem tw_mp [MeasurableSpace (SU N)] [BorelSpace (SU N)] (μG : Measure (SU N)) [IsProbabilityMeasure μG]
    [μG.IsMulLeftInvariant] (hN : N ≠ 0) (a b t : ℕ) (W : Finset (Link L)) :
    MeasurePreserving (tw hN a b t W) (Measure.pi fun _ : Link L => μG) (Measure.pi fun _ : Link L => μG) := by
  refine measurePreserving_pi _ _ (fun l => ?_)
  exact measurePreserving_mul_left μG _

/-- **the vanishing**: a reached set missing the rows `b < T ≤ t` of some column integrates to zero -/
theorem vanish [MeasurableSpace (SU N)] [BorelSpace (SU N)] (μG : Measure (SU N)) [IsProbabilityMeasure μG]
    [μG.IsMulLeftInvariant] (hN : 1 < N) (β : ℝ) (a b t : ℕ) (ha : a < R) (hb : b < T) (hTt : T ≤ t)
    (ht : t ≤ L) (hR : R ≤ L + 1) (C : Finset (Plq L)) (hC : C ⊆ Bs L)
    (hmiss : ∀ p ∈ C, ¬ (p.2.1 = 0 ∧ p.2.2 = 1 ∧ p.1 1 = (a : ZMod (L + 1)) ∧ ((p.1 0).val = b ∨ (p.1 0).val = t))) :
    ∫ U, V R T U * (((∏ p ∈ C, CL.T.hw β p U) * ∏ p ∈ CL.Far lkp (Lp R T) (Bs L) C, (1 + CL.T.hw β p U) : ℝ) : ℂ)
      ∂(Measure.pi fun _ : Link L => μG) = 0 := by
  have hN0 : N ≠ 0 := by omega
  set W := CL.Vl lkp (Lp R T) C with hW
  set f : Cfg N L → ℂ := fun U => V R T U
    * (((∏ p ∈ C, CL.T.hw β p U) * ∏ p ∈ CL.Far lkp (Lp R T) (Bs L) C, (1 + CL.T.hw β p U) : ℝ) : ℂ) with hf
  have hwm : ∀ p : Plq L, Measurable (CL.T.hw (N := N) β p) := by
    intro p
    have hc : Continuous (CL.T.hw (N := N) β p) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub (CL.T.act_cont p)))).sub continuous_const
    exact hc.measurable
  have fm : Measurable f :=
    (V_cont R T).measurable.mul (Complex.measurable_ofReal.comp
      ((Finset.measurable_prod _ (fun p _ => hwm p)).mul
        (Finset.measurable_prod _ (fun p _ => (hwm p).const_add 1))))
  have odd : ∀ U, f (tw hN0 a b t W U) = star (om N) * f U := by
    intro U
    have v := V_tw R T hN0 a b t ha hb hTt hR (hTt.trans ht) W (fun l hl => mem_union_left _ hl) U
    have c : ∀ p ∈ C, CL.T.hw β p (tw hN0 a b t W U) = CL.T.hw β p U := by
      intro p hp
      have hlt : p.2.1 < p.2.2 := (mem_filter.mp (hC hp)).2
      unfold CL.T.hw CL.T.act
      rw [plaq_tw hN0 a b t (lt_of_lt_of_le hb hTt) ht W p hlt (CL.lk_subset_Vl lkp (Lp R T) hp) (hmiss p hp)]
    have far : ∀ p ∈ CL.Far lkp (Lp R T) (Bs L) C, CL.T.hw β p (tw hN0 a b t W U) = CL.T.hw β p U := by
      intro p hp
      have hd := ((CL.mem_Far lkp (Lp R T)).mp hp).2
      unfold CL.T.hw
      rw [CL.T.act_local p (tw hN0 a b t W U) U (fun l hl => by
        have : l ∉ W := disjoint_left.mp hd hl
        unfold tw
        rw [if_neg (fun h => this h.2), one_mul])]
    simp only [hf]
    rw [v, prod_congr rfl c, prod_congr rfl (fun p hp => by rw [far p hp] :
      ∀ p ∈ CL.Far lkp (Lp R T) (Bs L) C, 1 + CL.T.hw β p (tw hN0 a b t W U) = 1 + CL.T.hw β p U), mul_assoc]
  have h := tw_mp μG hN0 a b t W
  have e : ∫ U, f (tw hN0 a b t W U) ∂(Measure.pi fun _ : Link L => μG) = ∫ U, f U ∂(Measure.pi fun _ : Link L => μG) := by
    conv_rhs => rw [← h.map_eq]
    exact (integral_map h.measurable.aemeasurable fm.aestronglyMeasurable).symm
  rw [integral_congr_ae (ae_of_all _ odd), integral_const_mul] at e
  have : (star (om N) - 1) * ∫ U, f U ∂(Measure.pi fun _ : Link L => μG) = 0 := by
    rw [sub_mul, one_mul, e, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (om_ne hN))

/-- **the area**: a set meeting, in every column, one of the rows `b`, `t` for all `b < T ≤ t` has `R T` plaquettes -/
theorem area_le (hR : R ≤ L + 1) (hT : 2 * T ≤ L + 1) (C : Finset (Plq L))
    (hC : ∀ a < R, ∀ b < T, ∀ t, T ≤ t → t ≤ L →
      ∃ p ∈ C, p.2.1 = 0 ∧ p.2.2 = 1 ∧ p.1 1 = (a : ZMod (L + 1)) ∧ ((p.1 0).val = b ∨ (p.1 0).val = t)) :
    R * T ≤ C.card := by
  set Q : ℕ → Finset (Plq L) := fun a =>
    C.filter (fun p => p.2.1 = 0 ∧ p.2.2 = 1 ∧ p.1 1 = (a : ZMod (L + 1))) with hQ
  have each : ∀ a < R, T ≤ (Q a).card := by
    intro a ha
    set rows := (Q a).image (fun p => (p.1 0).val) with hrows
    have mem : ∀ r, (∃ p ∈ C, p.2.1 = 0 ∧ p.2.2 = 1 ∧ p.1 1 = (a : ZMod (L + 1)) ∧ (p.1 0).val = r) → r ∈ rows := by
      rintro r ⟨p, hp, h1, h2, h3, h4⟩
      exact mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, h1, h2, h3⟩, h4⟩
    have : T ≤ rows.card := by
      by_cases low : ∀ b < T, b ∈ rows
      · have : range T ⊆ rows := fun b hb => low b (mem_range.mp hb)
        simpa using card_le_card this
      · push Not at low
        obtain ⟨b, hb, hbn⟩ := low
        have : Ico T (L + 1) ⊆ rows := by
          intro t ht
          rw [mem_Ico] at ht
          obtain ⟨p, hp, h1, h2, h3, h4⟩ := hC a ha b hb t ht.1 (by omega)
          rcases h4 with h4 | h4
          · exact absurd (mem b ⟨p, hp, h1, h2, h3, h4⟩) hbn
          · exact mem t ⟨p, hp, h1, h2, h3, h4⟩
        have := card_le_card this
        rw [Nat.card_Ico] at this
        omega
    exact this.trans card_image_le
  have disj : ((range R : Finset ℕ) : Set ℕ).PairwiseDisjoint Q := by
    intro a ha b hb hab
    rw [Function.onFun, disjoint_left]
    intro p hpa hpb
    apply hab
    rw [mem_coe, mem_range] at ha hb
    have e := (mem_filter.mp hpa).2.2.2.symm.trans (mem_filter.mp hpb).2.2.2
    have := congrArg ZMod.val e
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
  calc R * T = ∑ _a ∈ range R, T := by simp
    _ ≤ ∑ a ∈ range R, (Q a).card := sum_le_sum (fun a ha => each a (mem_range.mp ha))
    _ = ((range R).biUnion Q).card := (card_biUnion disj).symm
    _ ≤ C.card := card_le_card (biUnion_subset.mpr (fun a _ => filter_subset _ _))

end CL.W

open YangMills in
set_option maxHeartbeats 800000 in
theorem solution
    (N : ℕ) (hN : 2 ≤ N) [MeasurableSpace (SU N)] [BorelSpace (SU N)]
    (μG : Measure (SU N)) [IsProbabilityMeasure μG] [μG.IsMulLeftInvariant]
    [μG.IsMulRightInvariant] :
    ∃ β₀ > 0, ∃ σ > 0, ∃ C ≥ 0, ∀ β : ℝ, 0 ≤ β → β < β₀ →
      ∀ L R T : ℕ, 1 ≤ R → 1 ≤ T → 2 * R ≤ L + 1 → 2 * T ≤ L + 1 →
        |wilsonExp L μG β (wilsonLoop R T)| ≤ C * Real.exp (-σ * (R : ℝ) * (T : ℝ)) := by
  set K : ℝ := (67 : ℝ) ^ 130 with hK
  have hKpos : 0 < K := by positivity
  have hK1 : 1 ≤ K := one_le_pow₀ (by norm_num)
  refine ⟨1 / (8 * K), by positivity, Real.log 2, Real.log_pos (by norm_num), 2, by norm_num, ?_⟩
  intro β hβ0 hβ L R T hR1 hT1 hR hT
  have hN0 : 0 < N := by omega
  set ε : ℝ := Real.exp (2 * β) - 1 with hε
  have hε0 : 0 ≤ ε := by rw [hε]; linarith [Real.one_le_exp (show 0 ≤ 2 * β by linarith)]
  have hβK : β * (8 * K) < 1 := (lt_div_iff₀ (by positivity)).mp hβ
  have hβ1 : β ≤ 1 / 8 := by nlinarith
  have hε1 : ε ≤ 4 * β := by
    have h4 : |2 * β| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    have := Real.abs_exp_sub_one_le h4
    rw [abs_of_nonneg (show 0 ≤ 2 * β by linarith)] at this
    rw [hε]; exact (le_abs_self _).trans (this.trans (by linarith))
  have hq : (((64 + 3 : ℕ)) : ℝ) ^ (2 * (64 + 1)) * ε ≤ 1 / 2 := by
    have e : (((64 + 3 : ℕ)) : ℝ) ^ (2 * (64 + 1)) = K := by rw [hK]; norm_num
    rw [e]
    have := mul_le_mul_of_nonneg_left hε1 hKpos.le
    nlinarith
  have hh0 : ∀ (p : CL.T.Plq L) (U : Cfg N L), 0 ≤ CL.T.hw β p U := by
    intro p U
    have := (CL.T.act_bounds hN0 p U).2
    have := Real.one_le_exp (mul_nonneg hβ0 (show 0 ≤ 2 - CL.T.act p U by linarith))
    unfold CL.T.hw; linarith
  have hh1 : ∀ (p : CL.T.Plq L) (U : Cfg N L), CL.T.hw β p U ≤ ε := by
    intro p U
    have := (CL.T.act_bounds hN0 p U).1
    have : Real.exp (β * (2 - CL.T.act p U)) ≤ Real.exp (2 * β) := Real.exp_le_exp.mpr (by nlinarith)
    unfold CL.T.hw; rw [hε]; linarith
  have hhm : ∀ p : CL.T.Plq L, Measurable (CL.T.hw (N := N) β p) := by
    intro p
    have hc : Continuous (CL.T.hw (N := N) β p) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub (CL.T.act_cont p)))).sub continuous_const
    exact hc.measurable
  have key := CL.expand_le (fun _ : Link L => μG) CL.T.lkp (CL.W.Lp R T) (CL.T.hw β) (CL.T.Bs L) ε hhm hh0 hh1
    (CL.W.V R T) (CL.W.V_cont R T).measurable (CL.W.V_norm R T hN0) (fun C => R * T ≤ C.card)
    (fun C hC _ hng => by
      by_contra hne
      refine hng (CL.W.area_le R T (by omega) hT C (fun a ha b hb t ht1 ht2 => ?_))
      by_contra hmiss
      exact hne (CL.W.vanish R T μG (by omega) β a b t ha hb ht1 ht2 (by omega) C hC
        (fun p hp h => hmiss ⟨p, hp, h⟩)))
  have hdeg : ∀ p : CL.T.Plq L, (@Finset.filter (CL.T.Plq L) (fun q => ¬ Disjoint (CL.T.lkp p) (CL.T.lkp q))
      (Classical.decPred _) univ).card ≤ 64 := by
    intro p
    classical
    have h := (CL.T.card_touch (CL.T.lkp p)).trans (Nat.mul_le_mul_right 16 (CL.T.card_lkp p))
    refine le_trans ?_ h
    apply card_le_card
    intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq ⊢
    exact fun d => hq d.symm
  have htouch : (CL.Touch CL.T.lkp (CL.W.Lp (L := L) R T)).card ≤ 64 * (R * T) := by
    classical
    have h := (CL.T.card_touch (CL.W.Lp (L := L) R T)).trans (Nat.mul_le_mul_right 16 (CL.W.card_Lp R T))
    have a : R ≤ R * T := Nat.le_mul_of_pos_right _ (by omega)
    have b : T ≤ R * T := Nat.le_mul_of_pos_left _ (by omega)
    have : (CL.Touch CL.T.lkp (CL.W.Lp (L := L) R T)).card ≤ (2 * R + 2 * T) * 16 := by
      refine le_trans (card_le_card (fun q hq => ?_)) h
      unfold CL.Touch at hq
      rw [mem_filter] at hq ⊢
      exact ⟨mem_univ _, hq.2⟩
    omega
  have hsum := CL.sum_grown CL.T.lkp (CL.W.Lp (L := L) R T) 64 hdeg 64 (R * T) htouch ε hε0 hq
    ((CL.T.Bs L).powerset.filter (fun C => (@decEq (Finset (CL.T.Plq L)) _
      (CL.Rch CL.T.lkp (CL.W.Lp R T) C) C).decide = true ∧ R * T ≤ C.card))
    (fun C hC => by
      rw [mem_filter, decide_eq_true_eq] at hC
      exact hC.2)
  set Z := ∫ U, CL.wt (CL.T.hw β) (CL.T.Bs L) U ∂(Measure.pi fun _ : Link L => μG) with hZ
  have hZ1 : 1 ≤ Z := by
    have hwc : Continuous (CL.wt (CL.T.hw (N := N) β) (CL.T.Bs L)) := by
      unfold CL.wt
      refine continuous_finsetProd _ (fun p _ => continuous_const.add ?_)
      exact (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub (CL.T.act_cont p)))).sub continuous_const
    have hi : Integrable (CL.wt (CL.T.hw (N := N) β) (CL.T.Bs L)) (Measure.pi fun _ : Link L => μG) := by
      refine CL.int_bdd _ _ hwc.measurable ((1 + |ε|) ^ (CL.T.Bs L).card) (fun U => ?_)
      unfold CL.wt
      rw [abs_prod, ← prod_const]
      refine prod_le_prod (fun _ _ => abs_nonneg _) (fun p _ => ?_)
      rw [abs_of_nonneg (by linarith [hh0 p U])]
      linarith [hh1 p U, le_abs_self ε]
    have : ∫ _U : Cfg N L, (1:ℝ) ∂(Measure.pi fun _ : Link L => μG) ≤ Z := by
      refine integral_mono (integrable_const _) hi (fun U => ?_)
      unfold CL.wt
      calc (1:ℝ) = ∏ _p ∈ CL.T.Bs L, (1:ℝ) := by simp
        _ ≤ _ := prod_le_prod (fun _ _ => zero_le_one) (fun p _ => by linarith [hh0 p U])
    simpa using this
  have hZ0 : 0 < Z := by linarith
  have iV : Integrable (fun U => CL.W.V R T U * (CL.wt (CL.T.hw β) (CL.T.Bs L) U : ℂ))
      (Measure.pi fun _ : Link L => μG) := by
    have hwc : Continuous (CL.wt (CL.T.hw (N := N) β) (CL.T.Bs L)) := by
      unfold CL.wt
      refine continuous_finsetProd _ (fun p _ => continuous_const.add ?_)
      exact (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub (CL.T.act_cont p)))).sub continuous_const
    refine Integrable.of_bound ((CL.W.V_cont R T).mul (Complex.continuous_ofReal.comp hwc)).measurable.aestronglyMeasurable
      ((1 + |ε|) ^ (CL.T.Bs L).card) (ae_of_all _ (fun U => ?_))
    have w0 : 0 ≤ CL.wt (CL.T.hw β) (CL.T.Bs L) U := prod_nonneg (fun p _ => by linarith [hh0 p U])
    have w1 : CL.wt (CL.T.hw β) (CL.T.Bs L) U ≤ (1 + |ε|) ^ (CL.T.Bs L).card := by
      unfold CL.wt
      rw [← prod_const]
      exact prod_le_prod (fun p _ => by linarith [hh0 p U]) (fun p _ => by linarith [hh1 p U, le_abs_self ε])
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg w0]
    exact (mul_le_mul (CL.W.V_norm R T hN0 U) w1 w0 zero_le_one).trans (le_of_eq (one_mul _))
  have hre : ∫ U, YangMills.wilsonLoop R T U * CL.wt (CL.T.hw β) (CL.T.Bs L) U ∂(Measure.pi fun _ : Link L => μG)
      = (∫ U, CL.W.V R T U * (CL.wt (CL.T.hw β) (CL.T.Bs L) U : ℂ) ∂(Measure.pi fun _ : Link L => μG)).re := by
    have := integral_re iV
    simp only [RCLike.re_to_complex, Complex.re_mul_ofReal] at this
    rw [← this]
    exact integral_congr_ae (ae_of_all _ (fun U => by simp only [CL.W.loop_eq]))
  rw [CL.T.wilsonExp_eq, ← hZ, hre, abs_div, abs_of_pos hZ0, div_le_iff₀ hZ0]
  refine (Complex.abs_re_le_norm _).trans (key.trans ?_)
  have e : (2:ℝ) * (1 / 2) ^ (R * T) = 2 * Real.exp (-Real.log 2 * (R:ℝ) * (T:ℝ)) := by
    have : -Real.log 2 * (R:ℝ) * (T:ℝ) = -(((R * T : ℕ) : ℝ) * Real.log 2) := by push_cast; ring
    rw [this, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div, inv_pow]
  rw [← e, mul_comm]
  exact mul_le_mul_of_nonneg_right hsum hZ0.le

