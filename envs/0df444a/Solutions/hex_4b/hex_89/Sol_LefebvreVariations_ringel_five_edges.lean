-- Prove2me | solution 1 for LefebvreVariations.ringel_five_edges
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-29T00:24:54.617854+00:00
-- url     : https://prove2.me/submissions/d30a7036-f04e-4ecd-8ab8-fa2df640c6a1

import Mathlib

namespace RingelW5

def gv (g : List ℕ) (u : Fin 6) : ℕ := g.getD u.val 0

def lenN (p q : ℕ) : ℕ := min ((p + 11 - q) % 11) ((q + 11 - p) % 11)

def hitP (p q i a b : ℕ) : Bool :=
  ((p + i) % 11 == a && (q + i) % 11 == b) || ((p + i) % 11 == b && (q + i) % 11 == a)

lemma C1 : (List.range 11).all (fun p => (List.range 11).all fun q => p == q ||
    (List.range 11).all fun a => (List.range 11).all fun b => !decide (a < b) ||
      ((List.range 11).filter (fun i => hitP p q i a b)).length == (if lenN p q = lenN a b then 1 else 0)) = true := by
  decide +kernel

lemma C2 : (List.range 11).all (fun a => (List.range 11).all fun b => !decide (a < b) ||
    (decide (1 ≤ lenN a b) && decide (lenN a b ≤ 5))) = true := by decide +kernel

def lenS (g : List ℕ) : Sym2 (Fin 6) → ℕ :=
  Sym2.lift ⟨fun u v => lenN (gv g u) (gv g v), fun u v => by simp only [lenN]; omega⟩

def cands : List (List ℕ) := [[0, 1, 9, 3, 5, 4], [0, 9, 6, 5, 4, 8], [1, 10, 3, 7, 2, 9], [2, 6, 8, 1, 9, 0], [1, 9, 6, 10, 7, 5], [4, 2, 5, 10, 1, 6], [0, 7, 9, 3, 1, 8], [2, 0, 4, 1, 7, 5], [3, 7, 1, 4, 8, 6], [7, 6, 2, 8, 9, 5], [6, 5, 2, 1, 4, 10], [5, 2, 7, 9, 3, 4], [2, 9, 7, 10, 0, 4], [3, 4, 9, 8, 6, 2], [4, 7, 10, 1, 3, 2], [0, 10, 8, 4, 5, 3], [1, 10, 5, 4, 0, 8], [0, 4, 2, 8, 3, 9], [3, 9, 8, 7, 2, 0], [3, 9, 4, 0, 8, 2], [5, 7, 8, 2, 9, 6], [0, 6, 1, 5, 8, 4], [2, 10, 8, 5, 0, 9], [10, 2, 8, 3, 7, 6], [4, 9, 2, 3, 1, 0], [0, 4, 6, 2, 1, 3], [1, 10, 4, 7, 2, 3], [0, 9, 7, 8, 3, 10], [0, 9, 3, 8, 7, 5], [2, 6, 1, 0, 4, 8], [7, 1, 6, 10, 8, 9], [4, 1, 7, 10, 9, 0], [4, 7, 0, 9, 1, 3], [1, 8, 5, 6, 9, 7], [8, 0, 1, 2, 7, 4], [0, 3, 1, 5, 4, 9], [0, 6, 4, 5, 3, 7], [1, 2, 9, 7, 8, 0], [1, 2, 4, 9, 3, 6], [0, 6, 10, 3, 9, 1], [10, 5, 3, 6, 7, 0], [1, 2, 5, 9, 0, 8], [1, 6, 0, 4, 10, 8], [0, 10, 5, 4, 8, 3], [0, 1, 2, 8, 10, 6], [1, 8, 6, 0, 9, 4], [0, 1, 7, 10, 5, 2]]

def fS (g : List ℕ) (i : Fin 11) : Fin 6 → Fin 11 :=
  fun v => Fin.ofNat 11 (g.getD v 0) + i

def hitN (g : List ℕ) (i a b : ℕ) : Sym2 (Fin 6) → Bool :=
  Sym2.lift ⟨fun u v => hitP (gv g u) (gv g v) i a b,
    fun u v => by
      simp only [hitP]
      generalize (gv g u + i) % 11 = x; generalize (gv g v + i) % 11 = y
      cases x == a <;> cases y == b <;> cases x == b <;> cases y == a <;> rfl⟩

lemma fS_val (g : List ℕ) (i : Fin 11) (u : Fin 6) : (fS g i u).val = (gv g u + i.val) % 11 := by
  simp only [fS, gv, Fin.val_add, Fin.val_ofNat]
  omega

lemma hit_iff (g : List ℕ) (i a b : Fin 11) (x : Sym2 (Fin 6)) :
    hitN g i.val a.val b.val x = true ↔ Sym2.map (fS g i) x = s(a, b) := by
  induction x using Sym2.ind with
  | _ u v =>
    simp only [hitN, hitP, Sym2.lift_mk, Sym2.map_mk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      Sym2.eq_iff, Fin.ext_iff, fS_val]

def LOK (l : List (Sym2 (Fin 6))) (g : List ℕ) : Bool :=
  (List.range' 1 5).all (fun t => (l.filter (fun x => lenS g x == t)).length == 1)

lemma cands_inj : ∀ g ∈ cands, ∀ i : Fin 11, ∀ a b, fS g i a = fS g i b → a = b := by decide +kernel

lemma cands_gv : ∀ g ∈ cands, ∀ u v : Fin 6, (u ≠ v → gv g u ≠ gv g v) ∧ gv g u < 11 := by decide +kernel

def EL : List (Sym2 (Fin 6)) := [s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(0, 5), s(1, 2), s(1, 3), s(1, 4), s(1, 5), s(2, 3), s(2, 4), s(2, 5), s(3, 4), s(3, 5), s(4, 5)]

lemma EL_nd : ∀ x ∈ EL, ¬ x.IsDiag := by decide

lemma cover (l : List (Sym2 (Fin 6))) (hl : l ⊆ EL) (g : List ℕ) (hg : g ∈ cands) (hok : LOK l g = true)
    (a b : ℕ) (ha : a < 11) (hb : b < 11) (hab : a < b) :
    ((List.range 11).filter (fun i => l.any (hitN g i a b))).length = 1 := by
  have hC1 := C1
  have hC2 := C2
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, Bool.and_eq_true, decide_eq_true_eq] at hC1 hC2
  simp only [LOK, List.all_eq_true, beq_iff_eq] at hok
  have hℓ := (hC2 a ha b hb).resolve_left (by omega)
  obtain ⟨x0, hx0⟩ := List.length_eq_one_iff.mp (hok (lenN a b) (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  have hx0m : x0 ∈ l ∧ lenS g x0 = lenN a b := by
    have : x0 ∈ l.filter (fun x => lenS g x == lenN a b) := by rw [hx0]; simp
    simpa using this
  have huniq : ∀ x ∈ l, lenS g x = lenN a b → x = x0 := by
    intro x hx hlen
    have : x ∈ l.filter (fun x => lenS g x == lenN a b) := by simp [hx, hlen]
    rw [hx0] at this; simpa using this
  have hedge : ∀ x ∈ l, ((List.range 11).filter (fun i => hitN g i a b x)).length =
      if lenS g x = lenN a b then 1 else 0 := by
    intro x hx
    have hnd := EL_nd x (hl hx)
    induction x using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa using hnd
      have h1 := cands_gv g hg u v
      have h2 := cands_gv g hg v u
      have := ((hC1 (gv g u) h1.2 (gv g v) h2.2).resolve_left (h1.1 huv) a ha b hb).resolve_left (by omega)
      simp only [hitN, lenS, Sym2.lift_mk]
      convert this using 1
      by_cases hh : lenN (gv g u) (gv g v) = lenN a b <;> simp [hh]
  have hnot : ∀ x ∈ l, x ≠ x0 → ∀ i ∈ List.range 11, hitN g i a b x = false := by
    intro x hx hne i hi
    have h0 := hedge x hx
    rw [if_neg (fun h => hne (huniq x hx h))] at h0
    have h00 := List.length_eq_zero_iff.mp h0
    by_contra hc
    have : i ∈ (List.range 11).filter (fun i => hitN g i a b x) :=
      List.mem_filter.mpr ⟨hi, by simpa using hc⟩
    rw [h00] at this; simp at this
  have hfe : (List.range 11).filter (fun i => l.any (hitN g i a b)) =
      (List.range 11).filter (fun i => hitN g i a b x0) := by
    apply List.filter_congr
    intro i hi
    rw [Bool.eq_iff_iff, List.any_eq_true]
    constructor
    · rintro ⟨x, hx, hh⟩
      by_cases hxe : x = x0
      · subst hxe; exact hh
      · rw [hnot x hx hxe i hi] at hh; exact absurd hh (by simp)
    · intro hh; exact ⟨x0, hx0m.1, hh⟩
  rw [hfe, hedge x0 hx0m.1, if_pos hx0m.2]

def D (S : Finset (Sym2 (Fin 6))) (g : List ℕ) (i : Fin 11) : Finset (Sym2 (Fin 11)) := S.image (Sym2.map (fS g i))

set_option maxRecDepth 100000 in
lemma all_good : ∀ l ∈ EL.sublistsLen 5, ∃ g ∈ cands, LOK l g = true := by decide +kernel

lemma EL_nodup : EL.Nodup := by decide

lemma EL_cover (e : Sym2 (Fin 6)) (he : ¬ e.IsDiag) : e ∈ EL := by
  induction e using Sym2.ind with
  | _ a b => revert a b; decide

lemma bridge (S : Finset (Sym2 (Fin 6))) (hS : ∀ e ∈ S, ¬ e.IsDiag) (hc : S.card = 5) :
    ∃ l ∈ EL.sublistsLen 5, l.toFinset = S := by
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

end RingelW5

open RingelW5 in
theorem solution (T : SimpleGraph (Fin (5 + 1))) [DecidableRel T.Adj]
    (hT : T.IsTree) :
    ∃ (decomp : Fin (2 * 5 + 1) → Finset (Sym2 (Fin (2 * 5 + 1)))),
      let KN : SimpleGraph (Fin (2 * 5 + 1)) := ⊤
      (∀ i, decomp i ⊆ KN.edgeFinset) ∧
      (∀ e ∈ KN.edgeFinset, ∃! i, e ∈ decomp i) ∧
      ∀ i, ∃ f : Fin (5 + 1) → Fin (2 * 5 + 1),
        Function.Injective f ∧
        ∀ e : Sym2 (Fin (5 + 1)), e ∈ T.edgeFinset →
          Sym2.map f e ∈ decomp i := by
  have hc := hT.card_edgeFinset
  simp only [Fintype.card_fin] at hc
  obtain ⟨l, hl, hlS⟩ := bridge T.edgeFinset (fun e he => T.not_isDiag_of_mem_edgeSet
    (SimpleGraph.mem_edgeFinset.mp he)) (by omega)
  obtain ⟨g, hg, hgood⟩ := all_good l hl
  have hinj := cands_inj g hg
  have hlsub : l ⊆ EL := (List.mem_sublistsLen.mp hl).1.subset
  have huniq : ∀ a b : Fin 11, a < b →
      ∃! i : Fin 11, ∃ x ∈ T.edgeFinset, Sym2.map (fS g i) x = s(a, b) := by
    intro a b hab
    have h := cover l hlsub g hg hgood a.val b.val a.isLt b.isLt (by rw [Fin.lt_def] at hab; exact hab)
    obtain ⟨k, hk⟩ := List.length_eq_one_iff.mp h
    have key : ∀ i : Fin 11, (∃ x ∈ T.edgeFinset, Sym2.map (fS g i) x = s(a, b)) ↔ i.val = k := by
      intro i
      have := congrArg (fun L => i.val ∈ L) hk
      simp only [List.mem_filter, List.mem_range, List.any_eq_true, List.mem_singleton, i.isLt,
        true_and, eq_iff_iff] at this
      rw [← this, ← hlS]
      simp only [List.mem_toFinset, hit_iff]
    have hkM : k < 11 := by
      have : k ∈ (List.range 11).filter (fun i => l.any (hitN g i a b)) := by rw [hk]; simp
      simpa using (List.mem_filter.mp this).1
    exact ⟨⟨k, hkM⟩, (key _).mpr rfl, fun j hj => Fin.ext ((key j).mp hj)⟩
  have hcnt' : ∀ e ∈ (⊤ : SimpleGraph (Fin 11)).edgeFinset,
      ∃! i : Fin 11, ∃ x ∈ T.edgeFinset, Sym2.map (fS g i) x = e := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa using he
      rcases lt_or_gt_of_ne hab with h | h
      · exact huniq a b h
      · rw [Sym2.eq_swap]; exact huniq b a h
  have hsub : ∀ i, ∀ x ∈ T.edgeFinset, Sym2.map (fS g i) x ∈ (⊤ : SimpleGraph (Fin 11)).edgeFinset := by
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
