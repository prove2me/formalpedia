-- Prove2me | solution 1 for LowDiameterNashWilliams.Main.Supplement.observation_7_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T06:34:42.512363+00:00
-- url     : https://prove2.me/submissions/9a62edfb-e2af-47bf-9159-c3277c4063f2

import Mathlib
import Definitions.hex_2c.hex_83.Def_LowDiameterNashWilliams_Main_Supplement_GraphEncoding

set_option autoImplicit false

open scoped ENNReal

namespace LDNW72
open NashWilliams61.TreePacking NagamochiIbaraki.EdgeConn
open LowDiameterNashWilliams.Main LowDiameterNashWilliams.Main.Supplement

section ParTree

variable {n m : ℕ} (ends : Fin m → Sym2 (Fin n)) (r : Fin n) (par : Fin n → Fin n)
  (h : Fin n → ℕ)

open Classical in
/-- The tree given by a parent function: one edge `{x, par x}` for each non-root `x`. -/
noncomputable def treeOf : Finset (Fin m) :=
  Finset.univ.filter fun e => ∃ x, x ≠ r ∧ ends e = s(x, par x)

variable (hr : par r = r) (hpar : ∀ x, x ≠ r → h (par x) < h x)

include hr hpar in
lemma noCycle (v : Fin n) (hv : v ≠ r) : ∀ k, par^[k] (par v) ≠ v := by
  have key : ∀ k, par^[k] (par v) = r ∨ h (par^[k] (par v)) < h v := by
    intro k
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id]
      by_cases hp : par v = r
      · exact Or.inl hp
      · exact Or.inr (hpar v hv)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h1 | h1
      · left; rw [h1, hr]
      · by_cases hy : par^[k] (par v) = r
        · left; rw [hy, hr]
        · right; exact lt_trans (hpar _ hy) h1
  intro k hk
  rcases key k with h1 | h1
  · exact hv (hk ▸ h1)
  · rw [hk] at h1; exact lt_irrefl _ h1

include hpar in
lemma par_ne (x : Fin n) (hx : x ≠ r) : x ≠ par x := by
  intro hxp
  have := hpar x hx
  rw [← hxp] at this
  exact lt_irrefl _ this

variable (hcl : ∀ u v : Fin n, u ≠ v → ∃ e, ends e = s(u, v))

include hpar hcl in
lemma adj_iff (a b : Fin n) :
    (edgeGraph ends (treeOf ends r par)).Adj a b ↔
      a ≠ b ∧ ∃ x, x ≠ r ∧ s(a, b) = s(x, par x) := by
  unfold edgeGraph
  rw [SimpleGraph.fromEdgeSet_adj, Set.mem_image]
  constructor
  · rintro ⟨⟨e, he, hee⟩, hab⟩
    have he' := (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2
    obtain ⟨x, hx, hex⟩ := he'
    exact ⟨hab, x, hx, hee ▸ hex⟩
  · rintro ⟨hab, x, hx, hs⟩
    obtain ⟨e, he⟩ := hcl x (par x) (par_ne r par h hpar x hx)
    refine ⟨⟨e, ?_, he.trans hs.symm⟩, hab⟩
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, he⟩)

include hpar hcl in
lemma walk_to (x : Fin n) :
    ∃ p : (edgeGraph ends (treeOf ends r par)).Walk r x, p.length ≤ h x := by
  induction hx : h x using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    by_cases hxr : x = r
    · subst hxr; exact ⟨SimpleGraph.Walk.nil, by simp⟩
    · have hlt := hpar x hxr
      rw [hx] at hlt
      obtain ⟨p, hp⟩ := ih (h (par x)) hlt (par x) rfl
      have hadj : (edgeGraph ends (treeOf ends r par)).Adj (par x) x :=
        (adj_iff ends r par h hpar hcl (par x) x).2
          ⟨(par_ne r par h hpar x hxr).symm, x, hxr, Sym2.eq_swap⟩
      refine ⟨p.concat hadj, ?_⟩
      rw [SimpleGraph.Walk.length_concat]
      omega

include hpar hcl in
lemma distance_le (x : Fin n) : distance ends (treeOf ends r par) r x ≤ (h x : ℝ≥0∞) := by
  obtain ⟨p, hp⟩ := walk_to ends r par h hpar hcl x
  unfold distance
  exact le_trans (iInf_le _ p) (by exact_mod_cast hp)

include hr hpar hcl in
lemma isSpanningTree (hinj : Function.Injective ends) :
    IsSpanningTree ends (treeOf ends r par) := by
  refine ⟨Finset.subset_univ _, ⟨r, Finset.mem_univ _⟩, fun _ _ _ _ => Finset.mem_univ _, ?_, ?_⟩
  · -- every edge is a bridge
    intro e he u w huw
    obtain ⟨v, hv, hev⟩ := (Finset.mem_filter.1 he).2
    classical
    let D : Set (Fin n) := {x | ∃ k, par^[k] x = v}
    have hstep : ∀ a b, (edgeGraph ends ((treeOf ends r par).erase e)).Adj a b →
        (a ∈ D ↔ b ∈ D) := by
      intro a b hab
      unfold edgeGraph at hab
      rw [SimpleGraph.fromEdgeSet_adj, Set.mem_image] at hab
      obtain ⟨⟨e', he', hee'⟩, _⟩ := hab
      rw [Finset.mem_coe, Finset.mem_erase] at he'
      obtain ⟨hne, he'T⟩ := he'
      obtain ⟨v', hv', hv'e⟩ := (Finset.mem_filter.1 he'T).2
      have hvv : v' ≠ v := by
        rintro rfl
        exact hne (hinj (hv'e.trans hev.symm))
      have hiff : v' ∈ D ↔ par v' ∈ D := by
        constructor
        · rintro ⟨k, hk⟩
          rcases k with _ | k
          · exact absurd hk hvv
          · exact ⟨k, by rw [← hk, Function.iterate_succ_apply]⟩
        · rintro ⟨k, hk⟩
          exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
      rw [hee'] at hv'e
      rcases Sym2.eq_iff.1 hv'e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hiff
      · exact hiff.symm
    intro hreach
    obtain ⟨p⟩ := hreach
    have hpres : ∀ a b (q : (edgeGraph ends ((treeOf ends r par).erase e)).Walk a b),
        (a ∈ D ↔ b ∈ D) := by
      intro a b q
      induction q with
      | nil => exact Iff.rfl
      | cons hadj _ ih => exact (hstep _ _ hadj).trans ih
    have hvD : v ∈ D := ⟨0, rfl⟩
    have hpD : par v ∉ D := by
      rintro ⟨k, hk⟩
      exact noCycle r par h hr hpar v hv k hk
    have := hpres u w p
    rw [hev] at huw
    rcases Sym2.eq_iff.1 huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpD (this.1 hvD)
    · exact hpD (this.2 hvD)
  · intro u _ w _
    obtain ⟨p, _⟩ := walk_to ends r par h hpar hcl u
    obtain ⟨q, _⟩ := walk_to ends r par h hpar hcl w
    exact ⟨p.reverse.append q⟩

end ParTree



section Obs72

variable {k : ℕ}

theorem obs72 (hk : 1 ≤ k) (G : GraphInput) (hG : IsClique G)
    (labels : (Fin k × Bool) ↪ Fin G.n) :
    ∃ T : Trees k G.m, Packing G.ends T ∧ ∀ i : Fin k,
      (∃ e ∈ T i, G.ends e = s(labels (i,false), labels (i,true))) ∧
      ∀ v : Fin G.n, v ≠ labels (i,false) → v ≠ labels (i,true) →
        degIn G.ends (T i) v = 1 := by
  classical
  let lab : Fin G.n → Option (Fin k × Bool) := fun x =>
    if hx : ∃ p, labels p = x then some hx.choose else none
  have lab_labels : ∀ p, lab (labels p) = some p := by
    intro p
    have hx : ∃ q, labels q = labels p := ⟨p, rfl⟩
    simp only [lab, dif_pos hx, Option.some.injEq]
    exact labels.injective hx.choose_spec
  have lab_none : ∀ x, lab x = none → ∀ p, labels p ≠ x := by
    intro x hx p hp
    subst hp
    rw [lab_labels] at hx
    simp at hx
  have lab_some : ∀ x p, lab x = some p → labels p = x := by
    intro x p hx
    by_cases h : ∃ q, labels q = x
    · simp only [lab, dif_pos h, Option.some.injEq] at hx
      rw [← hx]; exact h.choose_spec
    · simp only [lab, dif_neg h] at hx
      simp at hx
  let par : Fin k → Fin G.n → Fin G.n := fun i x =>
    match lab x with
    | none => labels (i, false)
    | some (j, β) => if j = i then labels (i, false) else labels (i, xor β (decide (j < i)))
  let hh : Fin k → Fin G.n → ℕ := fun i x =>
    match lab x with
    | none => 1
    | some (j, β) => if j = i then (if β then 1 else 0) else 2
  have par_lab : ∀ i j β, j ≠ i → par i (labels (j, β)) = labels (i, xor β (decide (j < i))) := by
    intro i j β hj
    simp only [par, lab_labels, if_neg hj]
  have par_self : ∀ i β, par i (labels (i, β)) = labels (i, false) := by
    intro i β
    simp only [par, lab_labels]
    rw [if_pos trivial]
  have par_mem : ∀ i x, ∃ β, par i x = labels (i, β) := by
    intro i x
    simp only [par]
    split
    · exact ⟨false, rfl⟩
    · split_ifs
      · exact ⟨false, rfl⟩
      · exact ⟨_, rfl⟩
  have hh_root : ∀ i, hh i (labels (i, false)) = 0 := by
    intro i; simp [hh, lab_labels]
  have hr : ∀ i, par i (labels (i, false)) = labels (i, false) := fun i => par_self i false
  have hparlt : ∀ i x, x ≠ labels (i, false) → hh i (par i x) < hh i x := by
    intro i x hx
    rcases hlx : lab x with _ | ⟨j, β⟩
    · have : par i x = labels (i, false) := by simp only [par, hlx]
      rw [this, hh_root]
      simp only [hh, hlx]; omega
    · have hxl := lab_some x _ hlx
      subst hxl
      by_cases hj : j = i
      · subst hj
        rw [par_self, hh_root]
        cases β
        · exact absurd rfl hx
        · simp [hh, lab_labels]
      · rw [par_lab i j β hj]
        simp only [hh, lab_labels, if_neg hj, if_pos rfl]
        split_ifs <;> omega
  have hinj := hG.1.1
  have hcl := hG.2
  have hpar_ne : ∀ i x, x ≠ labels (i, false) → x ≠ par i x :=
    fun i x hx => par_ne (labels (i, false)) (par i) (hh i) (hparlt i) x hx
  refine ⟨fun i => treeOf G.ends (labels (i, false)) (par i), ⟨fun i => ?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩
  · exact isSpanningTree G.ends _ (par i) (hh i) (hr i) (hparlt i) hcl hinj
  · intro i i' hii
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨x, hx, hxe⟩ := (Finset.mem_filter.1 he).2
    obtain ⟨y, hy, hye⟩ := (Finset.mem_filter.1 he').2
    have hs := hxe.symm.trans hye
    obtain ⟨β, hβ⟩ := par_mem i x
    obtain ⟨β', hβ'⟩ := par_mem i' y
    rcases Sym2.eq_iff.1 hs with ⟨_, h2⟩ | ⟨h1, h2⟩
    · rw [hβ, hβ'] at h2
      exact hii (congrArg Prod.fst (labels.injective h2))
    · rw [hβ'] at h1
      rw [hβ] at h2
      subst h1 h2
      have hne' : i' ≠ i := fun h => hii h.symm
      rw [par_lab i i' β' hne'] at hβ
      rw [par_lab i' i β hii] at hβ'
      have e1 := congrArg Prod.snd (labels.injective hβ)
      have e2 := congrArg Prod.snd (labels.injective hβ')
      simp only at e1 e2
      revert e1 e2
      rcases lt_trichotomy i i' with hl | hl | hl
      · cases β <;> cases β' <;> simp [hl, not_lt.2 hl.le]
      · exact absurd hl hii
      · cases β <;> cases β' <;> simp [hl, not_lt.2 hl.le]
  · have hb : labels (i, true) ≠ labels (i, false) := by
      intro h; have := congrArg Prod.snd (labels.injective h); simp at this
    obtain ⟨e, he⟩ := hcl (labels (i, false)) (labels (i, true)) (Ne.symm hb)
    refine ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, labels (i, true), hb, ?_⟩, he⟩
    rw [he, par_self, Sym2.eq_swap]
  · intro v hva hvb
    obtain ⟨ev, hev⟩ := hcl v (par i v) (hpar_ne i v hva)
    have hevT : ev ∈ treeOf G.ends (labels (i, false)) (par i) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, v, hva, hev⟩
    unfold degIn
    rw [Finset.card_eq_one]
    refine ⟨ev, ?_⟩
    ext e
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨heT, hve⟩
      obtain ⟨x, hx, hxe⟩ := (Finset.mem_filter.1 heT).2
      rw [hxe, Sym2.mem_iff] at hve
      rcases hve with rfl | hvp
      · exact hinj (hxe.trans hev.symm)
      · obtain ⟨β, hβ⟩ := par_mem i x
        rw [hβ] at hvp
        subst hvp
        cases β
        · exact absurd rfl hva
        · exact absurd rfl hvb
    · rintro rfl
      exact ⟨hevT, by rw [hev]; exact Sym2.mem_mk_left _ _⟩

end Obs72

end LDNW72

open LowDiameterNashWilliams.Main LowDiameterNashWilliams.Main.Supplement
  NashWilliams61.TreePacking NagamochiIbaraki.EdgeConn in
theorem solution (k : ℕ) (hk : 1 ≤ k) (G : GraphInput) (hG : IsClique G)
    (labels : (Fin k × Bool) ↪ Fin G.n) :
    ∃ T : Trees k G.m, Packing G.ends T ∧ ∀ i : Fin k,
      (∃ e ∈ T i, G.ends e = s(labels (i,false), labels (i,true))) ∧
      ∀ v : Fin G.n, v ≠ labels (i,false) → v ≠ labels (i,true) →
        degIn G.ends (T i) v = 1 :=
  LDNW72.obs72 hk G hG labels

#print axioms solution
