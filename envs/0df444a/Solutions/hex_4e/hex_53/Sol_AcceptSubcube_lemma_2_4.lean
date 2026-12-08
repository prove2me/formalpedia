-- Prove2me | solution 1 for AcceptSubcube.lemma_2_4
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:12:25.974715+00:00
-- url     : https://prove2.me/submissions/bdbb6690-40bf-430c-b67b-8704de1b91c9

import Mathlib
import Definitions.hex_89.hex_e0.Def_AcceptSubcube_GInst
import Definitions.hex_4d.hex_e0.Def_AcceptSubcube_cost
import Definitions.hex_3e.hex_f4.Def_AcceptSubcube_subcubeDim
import Definitions.hex_a6.hex_14.Def_AcceptSubcube_star

namespace AS24
open AcceptSubcube

theorem testBit_patIdx : ∀ (l : List Bool) (i : ℕ), (patIdx l).testBit i = l.getD i false
  | [], i => by simp [patIdx]
  | b :: bs, 0 => by
    cases b <;> simp [patIdx, Nat.testBit_zero] <;> omega
  | b :: bs, i + 1 => by
    have ih := testBit_patIdx bs i
    have h : patIdx (b :: bs) / 2 = patIdx bs := by
      cases b <;> simp [patIdx] <;> omega
    rw [Nat.testBit_succ, h, ih]
    simp

theorem patIdx_lt : ∀ l : List Bool, patIdx l < 2 ^ l.length
  | [] => by simp [patIdx]
  | b :: bs => by
    have ih := patIdx_lt bs
    cases b <;> simp [patIdx, pow_succ] <;> omega

theorem getD_idxOf (l : List ℕ) (v : ℕ) (h : v ∈ l) : l.getD (l.idxOf v) 0 = v := by
  have hl := List.idxOf_lt_length_of_mem h
  rw [List.getD_eq_getElem _ _ hl, List.getElem_idxOf hl]

theorem idxOf_getD (l : List ℕ) (hn : l.Nodup) (e : ℕ) (he : e < l.length) :
    l.idxOf (l.getD e 0) = e := by
  rw [List.getD_eq_getElem _ _ he, hn.idxOf_getElem e he]

theorem getD_mem (l : List ℕ) (e : ℕ) (he : e < l.length) : l.getD e 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem he

theorem getD_map_idxOf (l : List ℕ) (f : ℕ → Bool) (v : ℕ) (h : v ∈ l) :
    (l.map f).getD (l.idxOf v) false = f v := by
  have hl := List.idxOf_lt_length_of_mem h
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hl), List.getElem_map,
    List.getElem_idxOf hl]

/-! restVars -/
theorem mem_rest (n : ℕ) (S : Finset ℕ) (v : ℕ) : v ∈ restVars n S ↔ v < n ∧ v ∉ S := by
  simp [restVars]

theorem rest_nodup (n : ℕ) (S : Finset ℕ) : (restVars n S).Nodup :=
  (List.nodup_range).filter _

theorem rest_len (n : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range n) :
    (restVars n S).length = n - S.card := by
  rw [← List.toFinset_card_of_nodup (rest_nodup n S)]
  have : (restVars n S).toFinset = Finset.range n \ S := by
    ext v
    simp [mem_rest]
  rw [this, Finset.card_sdiff_of_subset hS, Finset.card_range]

/-- the table function of a star constraint -/
theorem evalTab_congr (c : List ℕ × List Bool) (f g : ℕ → Bool) (h : ∀ v ∈ c.1, f v = g v) :
    evalTab c f = evalTab c g := by
  unfold evalTab
  rw [List.map_congr_left h]

theorem star_eval (n : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range n) (c : List ℕ × List Bool)
    (hc : ∀ v ∈ c.1, v < n) (z : ℕ → Bool) (y : Fin (n - S.card) → Bool)
    (hy : ∀ v, v < n → v ∉ S → extA y ((restVars n S).idxOf v) = z v)
    (A : Finset ℕ) (hA : ∀ v ∈ S, decide (v ∈ A) = z v) :
    evalTab (starCons n S A c) (extA y) = evalTab c z := by
  have hfree : ∀ v ∈ c.1.filter (fun v => decide (v ∉ S)), v < n ∧ v ∉ S := by
    intro v hv
    rw [List.mem_filter] at hv
    exact ⟨hc v hv.1, by simpa using hv.2⟩
  unfold starCons
  simp only
  unfold evalTab
  simp only [List.map_map]
  have h1 : (c.1.filter (fun v => decide (v ∉ S))).map
      ((extA y) ∘ fun v => (restVars n S).idxOf v) =
      (c.1.filter (fun v => decide (v ∉ S))).map z :=
    List.map_congr_left fun v hv => hy v (hfree v hv).1 (hfree v hv).2
  rw [h1]
  have hj := patIdx_lt ((c.1.filter (fun v => decide (v ∉ S))).map z)
  rw [List.length_map] at hj
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hj),
    List.getElem_map, List.getElem_range]
  congr 2
  refine List.map_congr_left fun v hv => ?_
  by_cases hvS : v ∈ S
  · rw [if_pos hvS]; exact hA v hvS
  · rw [if_neg hvS, testBit_patIdx]
    exact getD_map_idxOf _ z v (List.mem_filter.2 ⟨hv, by simpa using hvS⟩)

theorem part2 (I : GInst) (hwf : I.WellFormed) (S : Finset ℕ) (hS : S ⊆ Finset.range I.n)
    (x : Fin I.n → Bool) :
    cost (AcceptSubcube.star I S (onesOn S x)) (restrictTo I S x) = dS I S x := by
  unfold cost dS AcceptSubcube.star
  simp only
  rw [List.countP_map, List.countP_filter]
  refine List.countP_congr fun c hc => ?_
  simp only [Function.comp, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  have key : ∀ _ : S ⊆ c.1.toFinset,
      evalTab (starCons I.n S (onesOn S x) c) (extA (restrictTo I S x)) = evalTab c (extA x) := by
    intro _
    refine star_eval I.n S hS c (hwf c hc).1 (extA x) _ ?_ _ ?_
    · intro v hv hvS
      have hm : v ∈ restVars I.n S := (mem_rest _ _ _).2 ⟨hv, hvS⟩
      have hl := List.idxOf_lt_length_of_mem hm
      rw [rest_len I.n S hS] at hl
      show extA (restrictTo I S x) _ = _
      unfold extA
      rw [dif_pos hl]
      show (if h : (restVars I.n S).getD ((restVars I.n S).idxOf v) 0 < I.n then _ else _) = _
      simp only [getD_idxOf _ _ hm]
    · intro v hv
      simp [onesOn, hv]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, by rw [← key h2]; exact h1⟩
  · rintro ⟨h2, h1⟩; exact ⟨by rw [key h2]; exact h1, h2⟩

theorem part3 (n k t : ℕ) (x : ℕ → Bool) : ∀ (L : List (List ℕ × List Bool)),
    (∀ c ∈ L, (∀ v ∈ c.1, v < n) ∧ c.1.Nodup ∧ c.1.length = k) →
    ∑ S ∈ (Finset.range n).powersetCard t,
        L.countP (fun c => decide (S ⊆ c.1.toFinset) && !evalTab c x) =
      k.choose t * L.countP (fun c => !evalTab c x)
  | [], _ => by simp
  | a :: L, h => by
    have ih := part3 n k t x L fun c hc => h c (List.mem_cons_of_mem _ hc)
    obtain ⟨hlt, hnd, hlen⟩ := h a List.mem_cons_self
    simp only [List.countP_cons]
    rw [Finset.sum_add_distrib, ih, mul_add]
    congr 1
    cases hv : evalTab a x
    · simp only [Bool.not_false, Bool.and_true, decide_eq_true_eq, if_true]
      rw [Finset.sum_boole, mul_one]
      have hsub : a.1.toFinset ⊆ Finset.range n := fun v hv =>
        Finset.mem_range.2 (hlt v (List.mem_toFinset.1 hv))
      have : ((Finset.range n).powersetCard t).filter (fun S => S ⊆ a.1.toFinset) =
          a.1.toFinset.powersetCard t := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
        · rintro ⟨h3, h2⟩; exact ⟨⟨h3.trans hsub, h2⟩, h3⟩
      rw [this, Finset.card_powersetCard, List.toFinset_card_of_nodup hnd, hlen]
      simp
    · simp


theorem idx_inj (l : List ℕ) (u u' : ℕ) (hu : u ∈ l) (hu' : u' ∈ l)
    (h : l.idxOf u = l.idxOf u') : u = u' := by
  rw [← getD_idxOf l u hu, h, getD_idxOf l u' hu']

/-- free part of a scope -/
def fr (S : Finset ℕ) (c : List ℕ × List Bool) : List ℕ := c.1.filter (fun v => decide (v ∉ S))

theorem mem_fr (S : Finset ℕ) (c : List ℕ × List Bool) (v : ℕ) :
    v ∈ fr S c ↔ v ∈ c.1 ∧ v ∉ S := by
  simp [fr]

theorem sc_fst (n : ℕ) (S A : Finset ℕ) (c : List ℕ × List Bool) :
    (starCons n S A c).1 = (fr S c).map (fun v => (restVars n S).idxOf v) := rfl

theorem sc_snd (n : ℕ) (S A : Finset ℕ) (c : List ℕ × List Bool) :
    (starCons n S A c).2 = (List.range (2 ^ (fr S c).length)).map (fun j =>
      evalTab c (fun v => if v ∈ S then decide (v ∈ A) else Nat.testBit j ((fr S c).idxOf v))) :=
  rfl

theorem fr_len (S : Finset ℕ) (c : List ℕ × List Bool) (hnd : c.1.Nodup)
    (hS : S ⊆ c.1.toFinset) : (fr S c).length = c.1.length - S.card := by
  have hn : (fr S c).Nodup := hnd.filter _
  rw [← List.toFinset_card_of_nodup hn, ← List.toFinset_card_of_nodup hnd]
  have : (fr S c).toFinset = c.1.toFinset \ S := by
    ext v; simp [mem_fr]
  rw [this, Finset.card_sdiff_of_subset hS]

theorem fr_rest (n : ℕ) (S : Finset ℕ) (c : List ℕ × List Bool) (hc : ∀ v ∈ c.1, v < n)
    (u : ℕ) (hu : u ∈ fr S c) : u ∈ restVars n S := by
  rw [mem_fr] at hu
  exact (mem_rest _ _ _).2 ⟨hc u hu.1, hu.2⟩

theorem fr_sub (n : ℕ) (S A : Finset ℕ) (c d : List ℕ × List Bool) (hc : ∀ v ∈ c.1, v < n)
    (hd : ∀ v ∈ d.1, v < n)
    (h : (starCons n S A c).1.toFinset ⊆ (starCons n S A d).1.toFinset) :
    ∀ u ∈ fr S c, u ∈ fr S d := by
  intro u hu
  have h1 : (restVars n S).idxOf u ∈ (starCons n S A c).1.toFinset := by
    rw [sc_fst, List.mem_toFinset]
    exact List.mem_map.2 ⟨u, hu, rfl⟩
  have h2 := h h1
  rw [sc_fst, List.mem_toFinset] at h2
  obtain ⟨u', hu', he⟩ := List.mem_map.1 h2
  have := idx_inj _ u' u (fr_rest n S d hd u' hu') (fr_rest n S c hc u hu) he
  rw [← this]; exact hu'

theorem rejects (n : ℕ) (S A : Finset ℕ) (c : List ℕ × List Bool) (hnd : c.1.Nodup)
    (hS : S ⊆ c.1.toFinset) (hP : HasPt S.card (consPred c)) :
    false ∈ (starCons n S A c).2 := by
  classical
  set Spos : Finset (Fin c.1.length) := Finset.univ.filter (fun i => c.1.get i ∈ S) with hSpos
  have himg : Spos.image (fun i => c.1.get i) = S := by
    ext v
    simp only [hSpos, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hv
      obtain ⟨i, hi⟩ := List.get_of_mem (List.mem_toFinset.1 (hS hv))
      exact ⟨i, by rw [hi]; exact hv, hi⟩
  have hcard : Spos.card = S.card := by
    rw [← himg, Finset.card_image_of_injective _ hnd.injective_get]
  obtain ⟨y, hyS, hy0⟩ := hP Spos hcard (fun i => decide (c.1.get i ∈ A))
  let f : ℕ → Bool := fun v => if h : c.1.idxOf v < c.1.length then y ⟨_, h⟩ else false
  have hf : ∀ i : Fin c.1.length, f (c.1[(i : ℕ)]) = y i := by
    intro i
    have h := hnd.idxOf_getElem i.val i.isLt
    show (if h : c.1.idxOf c.1[(i : ℕ)] < c.1.length then y ⟨_, h⟩ else false) = y i
    rw [dif_pos (by rw [h]; exact i.isLt)]
    congr 1
    exact Fin.ext h
  rw [sc_snd, List.mem_map]
  refine ⟨patIdx ((fr S c).map f), ?_, ?_⟩
  · rw [List.mem_range]
    have := patIdx_lt ((fr S c).map f)
    rwa [List.length_map] at this
  · rw [← hy0]
    unfold evalTab consPred tabPred
    congr 2
    rw [← List.ofFn_getElem_eq_map]
    congr 1
    funext i
    by_cases hi : c.1[(i : ℕ)] ∈ S
    · rw [if_pos hi]
      have hi' : i ∈ Spos := by
        rw [hSpos, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hi⟩
      exact (hyS i hi').symm
    · rw [if_neg hi, testBit_patIdx,
        getD_map_idxOf _ f _ ((mem_fr S c _).2 ⟨List.getElem_mem _, hi⟩)]
      exact hf i

theorem part1 (k t : ℕ) (ht : t ≤ k - 1) (hk : 2 ≤ k) (I : GInst) (hI : I.IsComplete k)
    (hPt : InstPt t I) (S : Finset ℕ) (hSn : S ⊆ Finset.range I.n) (hSt : S.card = t)
    (A : Finset ℕ) :
    (AcceptSubcube.star I S A).IsComplete (k - t) ∧ (AcceptSubcube.star I S A).RejectsSome := by
  obtain ⟨hwf, hun, hsu, hcov⟩ := hI
  have hmem : ∀ c' ∈ (AcceptSubcube.star I S A).cons, ∃ c ∈ I.cons, S ⊆ c.1.toFinset ∧
      starCons I.n S A c = c' := by
    intro c' hc'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
    rw [List.mem_filter] at hc
    exact ⟨c, hc.1, by simpa using hc.2, rfl⟩
  have hlen : ∀ c ∈ I.cons, S ⊆ c.1.toFinset → (fr S c).length = k - t := by
    intro c hc hS
    rw [fr_len S c (hwf c hc).2.1 hS, hun c hc, hSt]
  have hρ := rest_len I.n S hSn
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro c' hc'
    obtain ⟨c, hc, hS, rfl⟩ := hmem c' hc'
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      rw [sc_fst] at hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      have := List.idxOf_lt_length_of_mem (fr_rest I.n S c (hwf c hc).1 u hu)
      rw [hρ] at this
      exact this
    · rw [sc_fst]
      refine List.Nodup.map_on (fun u hu u' hu' h => ?_) ((hwf c hc).2.1.filter _)
      exact idx_inj _ u u' (fr_rest I.n S c (hwf c hc).1 u hu)
        (fr_rest I.n S c (hwf c hc).1 u' hu') h
    · rw [sc_fst, sc_snd]
      simp
  · intro c' hc'
    obtain ⟨c, hc, hS, rfl⟩ := hmem c' hc'
    rw [sc_fst, List.length_map]
    exact hlen c hc hS
  · show List.Pairwise _ ((I.cons.filter (fun c => decide (S ⊆ c.1.toFinset))).map
      (starCons I.n S A))
    rw [List.pairwise_map]
    have hp : List.Pairwise (fun c d => c.1.toFinset ≠ d.1.toFinset)
        (I.cons.filter (fun c => decide (S ⊆ c.1.toFinset))) := List.Pairwise.filter _ hsu
    refine hp.imp_of_mem ?_
    intro c d hc hd hne heq
    rw [List.mem_filter] at hc hd
    have hSc : S ⊆ c.1.toFinset := by simpa using hc.2
    have hSd : S ⊆ d.1.toFinset := by simpa using hd.2
    have h1 := fr_sub I.n S A c d (hwf c hc.1).1 (hwf d hd.1).1 heq.subset
    have h2 := fr_sub I.n S A d c (hwf d hd.1).1 (hwf c hc.1).1 heq.symm.subset
    apply hne
    ext v
    rw [List.mem_toFinset, List.mem_toFinset]
    by_cases hv : v ∈ S
    · exact ⟨fun _ => List.mem_toFinset.1 (hSd hv), fun _ => List.mem_toFinset.1 (hSc hv)⟩
    · constructor
      · intro h; exact ((mem_fr S d v).1 (h1 v ((mem_fr S c v).2 ⟨h, hv⟩))).1
      · intro h; exact ((mem_fr S c v).1 (h2 v ((mem_fr S d v).2 ⟨h, hv⟩))).1
  · intro E hE hEc
    have hEl : ∀ e ∈ E, e < (restVars I.n S).length := by
      intro e he
      have := Finset.mem_range.1 (hE he)
      rw [hρ]; exact this
    set G : Finset ℕ := E.image (fun e => (restVars I.n S).getD e 0) with hG
    have hGmem : ∀ v ∈ G, v < I.n ∧ v ∉ S := by
      intro v hv
      rw [hG, Finset.mem_image] at hv
      obtain ⟨e, he, rfl⟩ := hv
      exact (mem_rest _ _ _).1 (getD_mem _ e (hEl e he))
    have hGc : G.card = k - t := by
      rw [hG, Finset.card_image_of_injOn, hEc]
      intro e he e' he' h
      have h' := congrArg (fun v => (restVars I.n S).idxOf v) h
      simp only at h'
      rwa [idxOf_getD _ (rest_nodup _ _) e (hEl e he),
        idxOf_getD _ (rest_nodup _ _) e' (hEl e' he')] at h'
    have hdisj : Disjoint S G := Finset.disjoint_left.2 fun v hvS hvG => (hGmem v hvG).2 hvS
    obtain ⟨c, hc, hcE⟩ := hcov (S ∪ G)
      (Finset.union_subset hSn fun v hv => Finset.mem_range.2 (hGmem v hv).1)
      (by rw [Finset.card_union_of_disjoint hdisj, hSt, hGc]; omega)
    have hSc : S ⊆ c.1.toFinset := by rw [hcE]; exact Finset.subset_union_left
    refine ⟨starCons I.n S A c, List.mem_map.2 ⟨c, List.mem_filter.2 ⟨hc, by simpa using hSc⟩,
      rfl⟩, ?_⟩
    ext e
    rw [sc_fst, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [mem_fr] at hu
      have : u ∈ S ∪ G := by rw [← hcE]; exact List.mem_toFinset.2 hu.1
      rcases Finset.mem_union.1 this with h | h
      · exact absurd h hu.2
      · rw [hG, Finset.mem_image] at h
        obtain ⟨e, he, rfl⟩ := h
        rw [idxOf_getD _ (rest_nodup _ _) e (hEl e he)]
        exact he
    · intro he
      refine ⟨(restVars I.n S).getD e 0, ?_, idxOf_getD _ (rest_nodup _ _) e (hEl e he)⟩
      have hg : (restVars I.n S).getD e 0 ∈ G := Finset.mem_image_of_mem _ he
      rw [mem_fr]
      refine ⟨?_, (hGmem _ hg).2⟩
      rw [← List.mem_toFinset, hcE]
      exact Finset.mem_union_right _ hg
  · intro c' hc'
    obtain ⟨c, hc, hS, rfl⟩ := hmem c' hc'
    exact rejects I.n S A c (hwf c hc).2.1 hS (hSt ▸ hPt c hc)

end AS24

open AcceptSubcube in
theorem solution (k t : ℕ) (hk : 2 ≤ k) (ht : t ≤ k - 1) (I : GInst) (hI : I.IsComplete k)
    (hnt : I.Nontrivial) (hn : k ≤ I.n) (hPt : InstPt t I) :
    (∀ S ∈ (Finset.range I.n).powersetCard t, ∀ A ⊆ S,
        (star I S A).IsComplete (k - t) ∧ (star I S A).RejectsSome) ∧
    (∀ x : Fin I.n → Bool, ∀ S ∈ (Finset.range I.n).powersetCard t,
        cost (star I S (onesOn S x)) (restrictTo I S x) = dS I S x) ∧
    (∀ x : Fin I.n → Bool,
        ∑ S ∈ (Finset.range I.n).powersetCard t, dS I S x = k.choose t * cost I x) ∧
    (∀ x : Fin I.n → Bool, ∃ S ∈ (Finset.range I.n).powersetCard t,
        (dS I S x : ℝ) ≤ (k.choose t : ℝ) * (cost I x : ℝ) / (I.n.choose t : ℝ)) := by
  have hwf := hI.1
  refine ⟨fun S hS A _ => ?_, fun x S hS => ?_, fun x => ?_, fun x => ?_⟩
  · rw [Finset.mem_powersetCard] at hS
    exact AS24.part1 k t ht hk I hI hPt S hS.1 hS.2 A
  · rw [Finset.mem_powersetCard] at hS
    exact AS24.part2 I hwf S hS.1 x
  · exact AS24.part3 I.n k t (extA x) I.cons fun c hc =>
      ⟨(hwf c hc).1, (hwf c hc).2.1, hI.2.1 c hc⟩
  · have h3 : ∑ S ∈ (Finset.range I.n).powersetCard t, dS I S x = k.choose t * cost I x :=
      AS24.part3 I.n k t (extA x) I.cons fun c hc =>
        ⟨(hwf c hc).1, (hwf c hc).2.1, hI.2.1 c hc⟩
    have hpos : 0 < I.n.choose t := Nat.choose_pos (by omega)
    have hne : ((Finset.range I.n).powersetCard t).Nonempty := by
      rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_range]; exact hpos
    refine Finset.exists_le_of_sum_le hne ?_
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul]
    have h3' := congrArg (Nat.cast : ℕ → ℝ) h3
    push_cast at h3'
    rw [h3']
    have : (I.n.choose t : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp
    exact le_refl _
