-- Prove2me | solution 1 for LefebvreVariations.ringel_four_edges
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T23:59:13.706412+00:00
-- url     : https://prove2.me/submissions/ad646ea9-2a1f-44db-8d2c-575e6bb73d70

import Mathlib

namespace RingelW4

def len (g : List ℕ) : Sym2 (Fin 5) → ℕ :=
  Sym2.lift ⟨fun a b => min ((g.getD a 0 + 9 - g.getD b 0) % 9) ((g.getD b 0 + 9 - g.getD a 0) % 9),
    fun a b => by simp [min_comm]⟩

def cands : List (List ℕ) := [[0, 1, 2, 3, 7], [0, 1, 2, 6, 3], [0, 1, 3, 8, 5], [0, 1, 3, 6, 2], [0, 2, 8, 3, 7], [0, 3, 6, 7, 8], [0, 4, 7, 2, 8], [0, 4, 1, 2, 7], [0, 1, 2, 5, 6], [0, 4, 2, 7, 3], [0, 1, 5, 2, 7], [0, 1, 7, 2, 3], [0, 1, 3, 4, 5]]

def goodG (S : Finset (Sym2 (Fin 5))) (g : List ℕ) : Bool :=
  decide ((S.image (len g)).card = 4)

def fS (g : List ℕ) (i : Fin 9) : Fin 5 → Fin 9 :=
  fun v => Fin.ofNat 9 (g.getD v 0) + i

def D (S : Finset (Sym2 (Fin 5))) (g : List ℕ) (i : Fin 9) : Finset (Sym2 (Fin 9)) := S.image (Sym2.map (fS g i))

def hitN (g : List ℕ) (i a b : ℕ) : Sym2 (Fin 5) → Bool :=
  Sym2.lift ⟨fun u v => ((g.getD u 0 + i) % 9 == a && (g.getD v 0 + i) % 9 == b) ||
      ((g.getD u 0 + i) % 9 == b && (g.getD v 0 + i) % 9 == a),
    fun u v => by
      dsimp only
      generalize (g.getD u 0 + i) % 9 = x; generalize (g.getD v 0 + i) % 9 = y
      cases x == a <;> cases y == b <;> cases x == b <;> cases y == a <;> rfl⟩

lemma fS_val (g : List ℕ) (i : Fin 9) (u : Fin 5) : (fS g i u).val = (g.getD u 0 + i.val) % 9 := by
  simp only [fS, Fin.val_add, Fin.val_ofNat]
  omega

lemma hit_iff (g : List ℕ) (i a b : Fin 9) (x : Sym2 (Fin 5)) :
    hitN g i.val a.val b.val x = true ↔ Sym2.map (fS g i) x = s(a, b) := by
  induction x using Sym2.ind with
  | _ u v =>
    simp only [hitN, Sym2.lift_mk, Sym2.map_mk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      Sym2.eq_iff, Fin.ext_iff, fS_val]

def Good (l : List (Sym2 (Fin 5))) (g : List ℕ) : Bool :=
  goodG l.toFinset g &&
  (List.range 9).all (fun a => (List.range 9).all (fun b => !decide (a < b) ||
    ((List.range 9).filter (fun i => l.any (hitN g i a b))).length == 1))

lemma cands_inj : ∀ g ∈ cands, ∀ i : Fin 9, ∀ a b, fS g i a = fS g i b → a = b := by decide +kernel

def EL : List (Sym2 (Fin 5)) := [s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(1, 2), s(1, 3), s(1, 4), s(2, 3), s(2, 4), s(3, 4)]

set_option maxRecDepth 100000 in
lemma all_good : ∀ l ∈ EL.sublistsLen 4, ∃ g ∈ cands, Good l g = true := by decide +kernel

lemma EL_nodup : EL.Nodup := by decide

lemma EL_cover (e : Sym2 (Fin 5)) (he : ¬ e.IsDiag) : e ∈ EL := by
  induction e using Sym2.ind with
  | _ a b => revert a b; decide

lemma bridge (S : Finset (Sym2 (Fin 5))) (hS : ∀ e ∈ S, ¬ e.IsDiag) (hc : S.card = 4) :
    ∃ l ∈ EL.sublistsLen 4, l.toFinset = S := by
  refine ⟨EL.filter (· ∈ S), ?_, ?_⟩
  · rw [List.mem_sublistsLen]
    refine ⟨List.filter_sublist, ?_⟩
    have h1 : (EL.filter (· ∈ S)).toFinset = S := by
      ext e; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨EL_cover e (hS e h), h⟩⟩
    have := List.toFinset_card_of_nodup (EL_nodup.filter (fun x => decide (x ∈ S)))
    rw [h1] at this; omega
  · ext e; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨EL_cover e (hS e h), h⟩⟩

end RingelW4

open RingelW4 in
theorem solution (T : SimpleGraph (Fin (4 + 1))) [DecidableRel T.Adj]
    (hT : T.IsTree) :
    ∃ (decomp : Fin (2 * 4 + 1) → Finset (Sym2 (Fin (2 * 4 + 1)))),
      let KN : SimpleGraph (Fin (2 * 4 + 1)) := ⊤
      (∀ i, decomp i ⊆ KN.edgeFinset) ∧
      (∀ e ∈ KN.edgeFinset, ∃! i, e ∈ decomp i) ∧
      ∀ i, ∃ f : Fin (4 + 1) → Fin (2 * 4 + 1),
        Function.Injective f ∧
        ∀ e : Sym2 (Fin (4 + 1)), e ∈ T.edgeFinset →
          Sym2.map f e ∈ decomp i := by
  have hc := hT.card_edgeFinset
  simp only [Fintype.card_fin] at hc
  obtain ⟨l, hl, hlS⟩ := bridge T.edgeFinset (fun e he => T.not_isDiag_of_mem_edgeSet
    (SimpleGraph.mem_edgeFinset.mp he)) (by omega)
  obtain ⟨g, hg, hgood⟩ := all_good l hl
  have hinj := cands_inj g hg
  simp only [Good, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, beq_iff_eq] at hgood
  have huniq : ∀ a b : Fin 9, a < b →
      ∃! i : Fin 9, ∃ x ∈ T.edgeFinset, Sym2.map (fS g i) x = s(a, b) := by
    intro a b hab
    rcases hgood.2 a.val a.isLt b.val b.isLt with h | h
    · exact absurd hab (by rw [Fin.lt_def]; omega)
    obtain ⟨k, hk⟩ := List.length_eq_one_iff.mp h
    have key : ∀ i : Fin 9, (∃ x ∈ T.edgeFinset, Sym2.map (fS g i) x = s(a, b)) ↔ i.val = k := by
      intro i
      have := congrArg (fun L => i.val ∈ L) hk
      simp only [List.mem_filter, List.mem_range, List.any_eq_true, List.mem_singleton, i.isLt,
        true_and, eq_iff_iff] at this
      rw [← this, ← hlS]
      simp only [List.mem_toFinset, hit_iff]
    have hkM : k < 9 := by
      have : k ∈ (List.range 9).filter (fun i => l.any (hitN g i a b)) := by rw [hk]; simp
      simpa using (List.mem_filter.mp this).1
    exact ⟨⟨k, hkM⟩, (key _).mpr rfl, fun j hj => Fin.ext ((key j).mp hj)⟩
  have hcnt' : ∀ e ∈ (⊤ : SimpleGraph (Fin 9)).edgeFinset,
      ∃! i : Fin 9, ∃ x ∈ T.edgeFinset, Sym2.map (fS g i) x = e := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa using he
      rcases lt_or_gt_of_ne hab with h | h
      · exact huniq a b h
      · rw [Sym2.eq_swap]; exact huniq b a h
  have hsub : ∀ i, ∀ x ∈ T.edgeFinset, Sym2.map (fS g i) x ∈ (⊤ : SimpleGraph (Fin 9)).edgeFinset := by
    intro i x hx
    induction x using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := T.ne_of_adj (by simpa using hx)
      simp only [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_top]
      exact fun h => hab (hinj i a b h)
  refine ⟨D T.edgeFinset g, fun i => ?_, fun e he => ?_, fun i =>
    ⟨fS g i, fun a b h => hinj i a b h, fun e he => Finset.mem_image_of_mem _ he⟩⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    convert hsub i x hx
  obtain ⟨k, hk1, hk2⟩ := hcnt' e (by convert he)
  refine ⟨k, ?_, fun j hj => hk2 j ?_⟩
  · simpa [D] using hk1
  · simpa [D] using hj
