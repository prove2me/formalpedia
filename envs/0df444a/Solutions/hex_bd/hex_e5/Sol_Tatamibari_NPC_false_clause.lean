-- Prove2me | solution 1 for Tatamibari.NPC.false_clause
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T04:35:03.224472+00:00
-- url     : https://prove2.me/submissions/9614a390-3a9a-4b1a-8a85-a982e6bb2e58

import Definitions.hex_0b.hex_0c.Def_Tatamibari_NPC_ClauseSemantics

set_option autoImplicit false

open Tatamibari.NPC

namespace TatamibariClause

private theorem contains_iff (r : Rectangle) (x y : Nat) :
    r.contains (x, y) = true ↔ r.left ≤ x ∧ x < r.right ∧ r.top ≤ y ∧ y < r.bottom := by
  simp only [Rectangle.contains, Bool.and_eq_true, decide_eq_true_eq]
  tauto

private theorem mem_cells (r : Rectangle) (p : Cell) : p ∈ r.cells ↔ r.contains p = true := by
  obtain ⟨x, y⟩ := p
  rw [contains_iff]
  simp only [Rectangle.cells, Rectangle.width, Rectangle.height, List.mem_flatMap,
    List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨dy, hdy, dx, hdx, rfl, rfl⟩
    omega
  · rintro ⟨hl, hr, ht, hb⟩
    exact ⟨y - r.top, by omega, x - r.left, by omega, by omega, by omega⟩

private theorem disjoint_iff (r s : Rectangle) : r.disjoint s = true ↔
    r.right ≤ s.left ∨ s.right ≤ r.left ∨ r.bottom ≤ s.top ∨ s.bottom ≤ r.top := by
  simp only [Rectangle.disjoint, Bool.or_eq_true, decide_eq_true_eq]
  tauto

private theorem disjoint_of_mem {rs : List Rectangle} (h : pairwiseDisjoint rs = true)
    {r s : Rectangle} (hr : r ∈ rs) (hs : s ∈ rs) (hne : r ≠ s) : r.disjoint s = true := by
  obtain ⟨i, hi, hir⟩ := List.mem_iff_getElem.mp hr
  obtain ⟨j, hj, hjs⟩ := List.mem_iff_getElem.mp hs
  have hii : (r, i) ∈ rs.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp [List.getElem?_eq_getElem hi, hir]
  have hjj : (s, j) ∈ rs.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp [List.getElem?_eq_getElem hj, hjs]
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h _ hii) _ hjj
  have hij : i ≠ j := by
    rintro rfl
    exact hne (hir.symm.trans hjs)
  simpa [hij] using hh

private theorem forbid_corners {rs : List Rectangle} (h : noFourCorners rs = true)
    (p : Cell) {a b c d : Rectangle} (ha : a ∈ rs) (hb : b ∈ rs) (hc : c ∈ rs) (hd : d ∈ rs)
    (pa : p ∈ a.corners) (pb : p ∈ b.corners) (pc : p ∈ c.corners) (pd : p ∈ d.corners)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    False := by
  have hcount := List.all_eq_true.mp h p (List.mem_flatMap.mpr ⟨a, ha, pa⟩)
  simp only [decide_eq_true_eq] at hcount
  have hn : [a,b,c,d].Nodup := by simp [hab, hac, had, hbc, hbd, hcd]
  have hsub : [a,b,c,d] ⊆ rs.filter (fun r => r.corners.contains p) := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [ha, hb, hc, hd, pa, pb, pc, pd]
  have hlen := hn.length_le_of_subset hsub
  change 4 ≤ (rs.filter (fun r => r.corners.contains p)).length at hlen
  omega

-- The corner rule requires a rectangle spanning at least one of the four edges
-- incident to an interior vertex.
private def bridges (r : Rectangle) (x y : Nat) : Bool :=
  ((r.contains (x-1,y-1) && r.contains (x,y-1)) ||
   (r.contains (x-1,y) && r.contains (x,y)) ||
   (r.contains (x-1,y-1) && r.contains (x-1,y)) ||
   (r.contains (x,y-1) && r.contains (x,y)))

private theorem exists_bridge {rs : List Rectangle} (h : noFourCorners rs = true)
    {x y : Nat} (hx : 0 < x) (hy : 0 < y)
    (ha : ∃ r ∈ rs, r.contains (x-1,y-1) = true)
    (hb : ∃ r ∈ rs, r.contains (x,y-1) = true)
    (hc : ∃ r ∈ rs, r.contains (x-1,y) = true)
    (hd : ∃ r ∈ rs, r.contains (x,y) = true) :
    ∃ r ∈ rs, bridges r x y = true := by
  by_contra hno
  have hn : ∀ r ∈ rs, ¬ bridges r x y = true := fun r hr ht => hno ⟨r, hr, ht⟩
  obtain ⟨a, ha, ca⟩ := ha
  obtain ⟨b, hb, cb⟩ := hb
  obtain ⟨c, hc, cc⟩ := hc
  obtain ⟨d, hd, cd⟩ := hd
  have na := hn a ha
  have nb := hn b hb
  have nc := hn c hc
  have nd := hn d hd
  have ra : a.right = x ∧ a.bottom = y := by
    simp only [bridges, Bool.or_eq_true, Bool.and_eq_true, contains_iff] at na
    rw [contains_iff] at ca
    omega
  have rb : b.left = x ∧ b.bottom = y := by
    simp only [bridges, Bool.or_eq_true, Bool.and_eq_true, contains_iff] at nb
    rw [contains_iff] at cb
    omega
  have rc : c.right = x ∧ c.top = y := by
    simp only [bridges, Bool.or_eq_true, Bool.and_eq_true, contains_iff] at nc
    rw [contains_iff] at cc
    omega
  have rd : d.left = x ∧ d.top = y := by
    simp only [bridges, Bool.or_eq_true, Bool.and_eq_true, contains_iff] at nd
    rw [contains_iff] at cd
    omega
  have pa : (x,y) ∈ a.corners := by simp [Rectangle.corners, ra]
  have pb : (x,y) ∈ b.corners := by simp [Rectangle.corners, rb]
  have pc : (x,y) ∈ c.corners := by simp [Rectangle.corners, rc]
  have pd : (x,y) ∈ d.corners := by simp [Rectangle.corners, rd]
  simp only [contains_iff] at ca cb cc cd
  exact forbid_corners h (x,y) ha hb hc hd pa pb pc pd
    (fun he => by cases he; omega) (fun he => by cases he; omega)
    (fun he => by cases he; omega) (fun he => by cases he; omega)
    (fun he => by cases he; omega) (fun he => by cases he; omega)

private def rowChars (a b y : Nat) (s : String) : List Char :=
  let cs := s.toList
  cs.take 10 ++ List.replicate a (extensionChar true y) ++ (cs.drop 10).take 6 ++
    List.replicate b (extensionChar false y) ++ cs.drop 16

private def rows (a b : Nat) : List String :=
  clauseRows.zipIdx.map fun (s, y) => String.ofList (rowChars a b y s)

private def picture (a b : Nat) (p : Cell) : Char :=
  (rowChars a b p.2 (clauseRows[p.2]?.getD ""))[p.1]?.getD ' '

-- A row outside the drawing is exterior, including in the extension strips.
private theorem rowChars_empty (a b y : Nat) (hy : 22 ≤ y) :
    rowChars a b y "" = List.replicate (a+b) ' ' := by
  have h : 19 ≤ y := by omega
  simp [rowChars, extensionChar, h]

private theorem rowChars_length (a b y : Nat) (s : String) (hs : s.toList.length = 25) :
    (rowChars a b y s).length = 25+a+b := by
  simp [rowChars, hs]
  omega

private theorem base_row_length (y : Nat) (hy : y < 22) :
    (clauseRows[y]?.getD "").toList.length = 25 := by
  have h : ∀ j : Fin 22, (clauseRows[j.val]?.getD "").toList.length = 25 := by decide
  exact h ⟨y,hy⟩

private theorem picture_bounds {a b : Nat} {p : Cell} (h : picture a b p ≠ ' ') :
    p.1 < 25+a+b ∧ p.2 < 22 := by
  obtain ⟨x,y⟩ := p
  simp only [picture] at h
  have hy : y < 22 := by
    by_contra hb
    have hy : 22 ≤ y := by omega
    have he : clauseRows[y]? = none := List.getElem?_eq_none hy
    rw [he] at h
    simp only [Option.getD_none, rowChars_empty a b y hy, List.getElem?_replicate] at h
    split at h <;> simp at h
  have hl := rowChars_length a b y (clauseRows[y]?.getD "") (base_row_length y hy)
  constructor
  · by_contra! hb
    rw [List.getElem?_eq_none (by rw [hl]; omega)] at h
    exact h rfl
  · exact hy

private def mandatory (c : Char) : Bool := c != ' ' && !['a','b','c'].contains c
private def activeCell (a b : Nat) (p : Cell) : Bool := mandatory (picture a b p)
private def mark (a b : Nat) (p : Cell) : Clue := characterClue (picture a b p)

private theorem marked_active {a b : Nat} {p : Cell} (h : mark a b p ≠ .empty) :
    activeCell a b p = true := by
  unfold mark characterClue at h
  unfold activeCell mandatory
  split at h <;> rename_i h1
  · simp [h1]
  · split at h <;> rename_i h2
    · simp [h2]
    · split at h <;> simp_all

private theorem clause_unfold (a b : Nat) (negative : Bool) :
    clauseGadget a b negative =
      if negative then (diagram (rows a b) ['a','b','c']).reflect
      else diagram (rows a b) ['a','b','c'] := rfl

private theorem rows_length (a b : Nat) : (rows a b).length = 22 := by
  simp [rows]
  rfl

private theorem rows_get (a b y : Nat) (hy : y < 22) :
    (rows a b)[y]? = some (String.ofList (rowChars a b y (clauseRows[y]?.getD ""))) := by
  have he : y < clauseRows.length := hy
  simp [rows, List.getElem?_eq_getElem he]

private def gridEntries (rs : List String) : List (Cell × Char) :=
  rs.zipIdx.flatMap fun (s,y) => s.toList.zipIdx.map fun (c,x) => ((x,y),c)

private def pictureEntries (a b : Nat) : List (Cell × Char) := gridEntries (rows a b)

private theorem diagram_mandatory_eq (rs : List String) :
    (diagram rs ['a','b','c']).mandatory =
      ((gridEntries rs).filter fun (_,c) => mandatory c).map Prod.fst := rfl

private theorem diagram_clues_eq (rs : List String) :
    (diagram rs ['a','b','c']).clues = (gridEntries rs).filterMap (fun (p,c) =>
      if characterClue c != .empty then some (p,characterClue c) else none) := rfl

private theorem mem_entries (a b : Nat) (p : Cell) (c : Char) :
    (p,c) ∈ pictureEntries a b ↔ p.2 < 22 ∧
      (rowChars a b p.2 (clauseRows[p.2]?.getD ""))[p.1]? = some c := by
  obtain ⟨x,y⟩ := p
  simp only [pictureEntries, gridEntries, List.mem_flatMap, Prod.exists, List.mem_zipIdx_iff_getElem?,
    List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨s, z, hz, c', w, hw, ⟨hx,hy'⟩, rfl⟩
    subst z
    subst w
    have hy := List.getElem?_eq_some_iff.mp hz
    simp only [rows_length] at hy
    rw [rows_get a b y hy.choose] at hz
    obtain rfl := Option.some.inj hz.symm
    exact ⟨hy.choose, by simpa using hw⟩
  · rintro ⟨hy, hc⟩
    refine ⟨_, y, rows_get a b y hy, c, x, ?_, ⟨rfl,rfl⟩, rfl⟩
    simpa using hc

private theorem mem_entries_of_picture {a b : Nat} {p : Cell} (hc : picture a b p ≠ ' ') :
    (p,picture a b p) ∈ pictureEntries a b := by
  refine (mem_entries a b p _).2 ⟨(picture_bounds hc).2, ?_⟩
  unfold picture at hc ⊢
  generalize (rowChars a b p.2 (clauseRows[p.2]?.getD ""))[p.1]? = q at hc ⊢
  cases q <;> simp_all

set_option maxHeartbeats 2000000 in
private theorem mem_mandatory (a b : Nat) (p : Cell) :
    p ∈ (diagram (rows a b) ['a','b','c']).mandatory ↔ activeCell a b p = true := by
  rw [diagram_mandatory_eq]
  rw [show gridEntries (rows a b) = pictureEntries a b from rfl]
  constructor
  · intro hp
    obtain ⟨⟨q,c⟩, hm, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hm,hc⟩ := List.mem_filter.mp hm
    obtain ⟨_,hs⟩ := (mem_entries a b q c).1 hm
    have hpic : picture a b q = c := by simp only [picture, hs, Option.getD_some]
    rwa [show activeCell a b q = mandatory c from congrArg mandatory hpic]
  · intro hc
    have hs : picture a b p ≠ ' ' := by
      intro he
      simp [activeCell, mandatory, he] at hc
    exact List.mem_map.mpr ⟨(p,_), List.mem_filter.mpr ⟨mem_entries_of_picture hs, hc⟩, rfl⟩

private theorem mem_clues (a b : Nat) (p : Cell) (c : Clue) :
    (p,c) ∈ (diagram (rows a b) ['a','b','c']).clues ↔ mark a b p = c ∧ c ≠ .empty := by
  rw [diagram_clues_eq, List.mem_filterMap]
  rw [show gridEntries (rows a b) = pictureEntries a b from rfl]
  constructor
  · rintro ⟨⟨q,v⟩, hq, hv⟩
    dsimp at hv
    split at hv
    · rename_i hmark
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hv)
      obtain ⟨_,hh⟩ := (mem_entries a b q v).mp hq
      exact ⟨by simp [mark, picture, hh], by simpa using hmark⟩
    · contradiction
  · rintro ⟨rfl,hc⟩
    have hs : picture a b p ≠ ' ' := by
      intro hh
      simp [mark, characterClue, hh] at hc
    exact ⟨(p,_), mem_entries_of_picture hs, by
      change (if mark a b p != .empty then some (p, mark a b p) else none) = _
      simp [hc]⟩

private def skip (k d x : Nat) : Nat := if x < k then x else x+d
private def squeeze (k d x : Nat) : Nat := if x ≤ k then x else k+(x-k-d)

-- Remove the two inserted strips and retain the original diagram columns.
private def stretch (a b x : Nat) : Nat := skip 10 a (skip 16 b x)
private def projectX (a b x : Nat) : Nat := squeeze 16 b (squeeze 10 a x)

private theorem squeeze_le_iff (k d n x : Nat) : squeeze k d n ≤ x ↔ n ≤ skip k d x := by
  unfold squeeze skip
  split_ifs <;> omega

private theorem projectX_le_iff (a b n x : Nat) : projectX a b n ≤ x ↔ n ≤ stretch a b x := by
  simp only [projectX, stretch, squeeze_le_iff]

private theorem squeeze_diff_le (k d l r : Nat) :
    squeeze k d r - squeeze k d l ≤ r-l := by
  unfold squeeze
  split_ifs <;> omega

private theorem squeeze_diff_eq (k d l r : Nat)
    (h : ¬ (squeeze k d l ≤ k ∧ k ≤ squeeze k d r)) :
    squeeze k d r - squeeze k d l = r-l := by
  unfold squeeze at *
  split_ifs at * <;> omega

private def seamFree (x : Nat) : Bool := x != 10 && x != 16

private def touches (x : Nat) (r : Rectangle) : Bool := r.left ≤ x && x ≤ r.right

private def touchesSeam (r : Rectangle) : Bool := touches 10 r || touches 16 r

private theorem stretch_step {a b x : Nat} (hx : 0 < x) (hs : seamFree x = true) :
    stretch a b (x-1) + 1 = stretch a b x := by
  simp only [seamFree, Bool.and_eq_true, bne_iff_ne] at hs
  unfold stretch skip
  split_ifs <;> omega

private theorem projectWidth_eq {a b : Nat} {r : Rectangle}
    (h : touchesSeam ⟨projectX a b r.left, r.top, projectX a b r.right, r.bottom⟩ = false) :
    projectX a b r.right - projectX a b r.left = r.width := by
  simp only [touchesSeam, touches, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    decide_eq_false_iff_not] at h
  have h₁ : ¬ (squeeze 10 a r.left ≤ 10 ∧ 10 ≤ squeeze 10 a r.right) := by
    intro hh
    rcases h.1 with hc | hc
    · apply hc
      change squeeze 16 b (squeeze 10 a r.left) ≤ 10
      rw [squeeze_le_iff]
      exact hh.1
    · apply hc
      change 10 ≤ squeeze 16 b (squeeze 10 a r.right)
      by_contra hlt
      have he : squeeze 16 b (squeeze 10 a r.right) ≤ 9 := by omega
      rw [squeeze_le_iff] at he
      change squeeze 10 a r.right ≤ 9 at he
      omega
  have h₂ : ¬ (projectX a b r.left ≤ 16 ∧ 16 ≤ projectX a b r.right) := by
    exact fun hh => h.2.elim (fun hn => hn hh.1) (fun hn => hn hh.2)
  exact (squeeze_diff_eq 16 b _ _ h₂).trans (squeeze_diff_eq 10 a _ _ h₁)

private theorem row_lookup (a b x y : Nat) (hy : y < 22) :
    picture a b (x,y) =
      if x < 10 then (clauseRows[y]?.getD "").toList[x]?.getD ' '
      else if x < 10+a then extensionChar true y
      else if x < 16+a then (clauseRows[y]?.getD "").toList[x-a]?.getD ' '
      else if x < 16+a+b then extensionChar false y
      else (clauseRows[y]?.getD "").toList[x-a-b]?.getD ' ' := by
  have hs := base_row_length y hy
  simp only [picture, rowChars, List.getElem?_append, List.length_append, List.length_take,
    List.length_drop, List.length_replicate, hs, List.getElem?_replicate, List.getElem?_drop]
  simp only [show min 10 25 = 10 by decide, show 25-10 = 15 by decide,
    show min 6 15 = 6 by decide, List.getElem?_take, List.getElem?_drop]
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 2; omega)

private theorem picture_stretch (a b x y : Nat) (hy : y < 22) :
    picture a b (stretch a b x,y) = picture 0 0 (x,y) := by
  rw [row_lookup _ _ _ _ hy, row_lookup _ _ _ _ hy]
  unfold stretch skip
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 2; omega)

private theorem stretch_gap (a b X : Nat) :
    (∃ x, stretch a b x = X) ∨ (10 ≤ X ∧ X < 10+a) ∨ (16+a ≤ X ∧ X < 16+a+b) := by
  by_cases h₁ : X < 10
  · exact Or.inl ⟨X, by simp [stretch, skip, h₁, show X < 16 by omega]⟩
  by_cases h₂ : X < 10+a
  · exact Or.inr (Or.inl ⟨by omega, h₂⟩)
  by_cases h₃ : X < 16+a
  · refine Or.inl ⟨X-a, ?_⟩
    simp only [stretch, skip, if_pos (show X-a < 16 by omega),
      if_neg (show ¬ (X-a < 10) by omega)]
    omega
  by_cases h₄ : X < 16+a+b
  · exact Or.inr (Or.inr ⟨by omega, h₄⟩)
  refine Or.inl ⟨X-a-b, ?_⟩
  unfold stretch skip
  split_ifs <;> omega

private def orientCell (neg : Bool) (p : Cell) : Cell :=
  if neg then (p.1,21-p.2) else p

private def orientRect (neg : Bool) (r : Rectangle) : Rectangle :=
  if neg then ⟨r.left,22-r.bottom,r.right,22-r.top⟩ else r

private theorem orient_contains (neg : Bool) (r : Rectangle) {p : Cell} (hy : p.2 < 22) :
    (orientRect neg r).contains p = true ↔ r.contains (orientCell neg p) = true := by
  obtain ⟨x,y⟩ := p
  cases neg <;> simp only [orientRect, orientCell, Bool.false_eq_true, if_false, if_true]
  rw [contains_iff, contains_iff]
  simp only
  omega

private theorem orient_inj_on {neg : Bool} {p q : Cell} (hp : p.2 < 22) (hq : q.2 < 22)
    (h : orientCell neg p = orientCell neg q) : p = q := by
  obtain ⟨x,y⟩ := p
  obtain ⟨x',y'⟩ := q
  cases neg
  · exact h
  · simp only [orientCell, if_true, Prod.mk.injEq] at h ⊢
    exact ⟨h.1, by omega⟩

private theorem gadget_mandatory (a b : Nat) (neg : Bool) (p : Cell) :
    p ∈ (clauseGadget a b neg).mandatory ↔
      ∃ q, activeCell a b q = true ∧ orientCell neg q = p := by
  rw [clause_unfold]
  cases neg
  · simp [orientCell, mem_mandatory]
  · simp only [if_true, Gadget.reflect, List.mem_map, mem_mandatory, orientCell]
    rfl

private theorem gadget_clue (a b : Nat) (neg : Bool) (p : Cell) (c : Clue) :
    (p,c) ∈ (clauseGadget a b neg).clues ↔
      ∃ q, mark a b q = c ∧ c ≠ .empty ∧ orientCell neg q = p := by
  rw [clause_unfold]
  cases neg
  · simp [orientCell, mem_clues]
  · simp only [if_true, Gadget.reflect, List.mem_map, orientCell]
    constructor
    · rintro ⟨⟨q,c'⟩, hq, he⟩
      obtain ⟨hm,hne⟩ := (mem_clues a b q c').mp hq
      obtain ⟨hp,rfl⟩ := Prod.mk.inj he
      exact ⟨q,hm,hne,hp⟩
    · rintro ⟨q,hm,hne,hp⟩
      exact ⟨(q,c),(mem_clues a b q c).mpr ⟨hm,hne⟩,by exact congrArg (fun u : Cell => (u,c)) hp⟩

private theorem active_bounds {a b : Nat} {p : Cell} (h : activeCell a b p = true) :
    p.1 < 25+a+b ∧ p.2 < 22 := by
  apply picture_bounds
  intro he
  simp [activeCell, mandatory, he] at h

private theorem profile_eq (a b : Nat) (neg : Bool) :
    clauseProfile a b neg [false,false,false] = (clauseGadget a b neg).mandatory := by
  have h (os : List (List Cell)) :
      ((os.zip [false,false,false]).filterMap fun (cells, on) =>
        if on then some cells else none).flatten = [] := by
    rcases os with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp [List.zip, List.filterMap]
  simp only [clauseProfile, Gadget.profile, h, List.append_nil]

private structure Tiling (a b : Nat) (rs : List Rectangle) : Prop where
  cover : ∀ p, activeCell a b p = true → ∃ r ∈ rs, r.contains p = true
  inside : ∀ r ∈ rs, ∀ p, r.contains p = true → activeCell a b p = true
  label : ∀ r ∈ rs, ∃ p, r.contains p = true ∧ mark a b p ≠ .empty ∧
    (mark a b p).fits r = true ∧ ∀ q, r.contains q = true → mark a b q ≠ .empty → q = p
  apart : ∀ r ∈ rs, ∀ s ∈ rs, r ≠ s → r.disjoint s = true
  bridge : ∀ x y, 0 < x → 0 < y → y < 22 →
    activeCell a b (x-1,y-1) = true → activeCell a b (x,y-1) = true →
    activeCell a b (x-1,y) = true → activeCell a b (x,y) = true →
    ∃ r ∈ rs, bridges r x y = true

private theorem orient_bridge (neg : Bool) (r : Rectangle) {x y : Nat}
    (hy : 0 < y) (hy' : y < 22) :
    bridges (orientRect neg r) x y = true ↔
      bridges r x (if neg then 22-y else y) = true := by
  cases neg
  · rfl
  · simp only [bridges, Bool.or_eq_true, Bool.and_eq_true, if_true,
      orient_contains true r (p := (_,y)) hy',
      orient_contains true r (p := (_,y-1)) (by dsimp; omega), orientCell]
    rw [show 22-y-1 = 21-y by omega, show 21-(y-1) = 22-y by omega]
    tauto

set_option maxHeartbeats 1500000 in
private theorem normalize {a b : Nat} {neg : Bool} {rs : List Rectangle}
    (h : (clauseGadget a b neg).localSolution (clauseProfile a b neg [false,false,false]) rs = true) :
    Tiling a b (rs.map (orientRect neg)) := by
  rw [profile_eq] at h
  simp only [Gadget.localSolution, Bool.and_eq_true] at h
  have hlegal := List.all_eq_true.mp h.1.1.1.1.2
  have hsep := h.1.1.1.2
  have hcorner := h.2
  have hsets := h.1.1.2
  simp only [sameCells, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hsets
  have rawCover (p : Cell) (hp : activeCell a b p = true) :
      ∃ r ∈ rs, r.contains (orientCell neg p) = true := by
    have hh : orientCell neg p ∈ (clauseGadget a b neg).mandatory :=
      (gadget_mandatory a b neg _).2 ⟨p,hp,rfl⟩
    obtain ⟨r,hr,hr'⟩ := List.mem_flatMap.mp (hsets.2 _ hh)
    exact ⟨r,hr,(mem_cells r _).1 hr'⟩
  have rawInside (r : Rectangle) (hr : r ∈ rs) (p : Cell) (hp : r.contains p = true) :
      ∃ q, activeCell a b q = true ∧ orientCell neg q = p := by
    exact (gadget_mandatory a b neg p).1
      (hsets.1 _ (List.mem_flatMap.mpr ⟨r,hr,(mem_cells r _).2 hp⟩))
  have rawBounds (r : Rectangle) (hr : r ∈ rs) : r.bottom ≤ 22 := by
    have hv := hlegal r hr
    simp only [Gadget.legal, Rectangle.nonempty, Bool.and_eq_true, decide_eq_true_eq] at hv
    have hc : r.contains (r.left,r.bottom-1) = true := by
      rw [contains_iff]
      obtain ⟨⟨hl,ht⟩,_⟩ := hv.1
      omega
    obtain ⟨q,hq,he⟩ := rawInside r hr _ hc
    have hy := (active_bounds hq).2
    have he' := congrArg Prod.snd he
    cases neg <;> simp only [orientCell, Bool.false_eq_true, if_false, if_true] at he' <;> omega
  have rawLabel (r : Rectangle) (hr : r ∈ rs) :
      ∃ u : Cell × Clue, u ∈ (clauseGadget a b neg).clues ∧ r.contains u.1 = true ∧
        u.2.fits r = true ∧ ∀ v ∈ (clauseGadget a b neg).clues, r.contains v.1 = true → v = u := by
    have hv := hlegal r hr
    simp only [Gadget.legal, Bool.and_eq_true] at hv
    generalize he : (clauseGadget a b neg).clues.filter (fun c => r.contains c.1) = xs at hv
    rcases xs with _ | ⟨u, _ | ⟨v, vs⟩⟩
    · simp at hv
    · have hm : u ∈ ((clauseGadget a b neg).clues.filter fun c => r.contains c.1) := by
        rw [he]; simp
      have hm' := List.mem_filter.mp hm
      have hfit : u.2.fits r = true := by
        obtain ⟨p,c⟩ := u
        simp only [Bool.and_eq_true] at hv
        exact hv.2.2
      exact ⟨u, hm'.1, hm'.2, hfit, by
        intro v hv' hc
        have hh : v ∈ ((clauseGadget a b neg).clues.filter fun c => r.contains c.1) :=
          List.mem_filter.mpr ⟨hv',hc⟩
        rwa [he, List.mem_singleton] at hh⟩
    · simp at hv
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨r,hr,hc⟩ := rawCover p hp
    exact ⟨orientRect neg r, List.mem_map.mpr ⟨r,hr,rfl⟩,
      (orient_contains neg r (active_bounds hp).2).2 hc⟩
  · intro r hr p hp
    rcases List.mem_map.mp hr with ⟨u,hu,rfl⟩
    have hy : p.2 < 22 := by
      obtain ⟨x,y⟩ := p
      rw [contains_iff] at hp
      have hb := rawBounds u hu
      change y < 22
      cases neg <;> simp [orientRect] at hp <;> omega
    obtain ⟨q,hq,he⟩ := rawInside u hu _ ((orient_contains neg u hy).1 hp)
    rwa [orient_inj_on (active_bounds hq).2 hy he] at hq
  · intro r hr
    rcases List.mem_map.mp hr with ⟨u,hu,rfl⟩
    obtain ⟨⟨v,c⟩,hv,hcont,hfit,hunique⟩ := rawLabel u hu
    obtain ⟨p,hm,hne,hp⟩ := (gadget_clue a b neg v c).1 hv
    have hne' : mark a b p ≠ .empty := by rwa [hm]
    have hy := (active_bounds (marked_active hne')).2
    refine ⟨p,(orient_contains neg u hy).2 (hp ▸ hcont),hne',?_,?_⟩
    · rw [hm]
      have hb := rawBounds u hu
      have hw : (orientRect neg u).width = u.width := by cases neg <;> rfl
      have hh : (orientRect neg u).height = u.height := by
        cases neg
        · rfl
        · simp only [orientRect, if_true, Rectangle.height]
          omega
      cases c
      · simp [Clue.fits] at hfit
      all_goals simpa [Clue.fits, hw, hh] using hfit
    · intro q hq hqm
      have hq' := (active_bounds (marked_active hqm)).2
      have hmem : (orientCell neg q, mark a b q) ∈ (clauseGadget a b neg).clues :=
        (gadget_clue a b neg _ _).2 ⟨q,rfl,hqm,rfl⟩
      have he := congrArg Prod.fst (hunique _ hmem ((orient_contains neg u hq').1 hq))
      exact orient_inj_on hq' hy (he.trans hp.symm)
  · intro r hr s hs hne
    rcases List.mem_map.mp hr with ⟨u,hu,rfl⟩
    rcases List.mem_map.mp hs with ⟨v,hv,rfl⟩
    have hne' : u ≠ v := fun he => hne (congrArg (orientRect neg) he)
    have hd := (disjoint_iff u v).1 (disjoint_of_mem hsep hu hv hne')
    have hb := rawBounds u hu
    have hb' := rawBounds v hv
    rw [disjoint_iff]
    cases neg <;> simp only [orientRect, if_true, Bool.false_eq_true, if_false] <;> omega
  · intro x y hx hy hy' ha hb hc hd
    have hba := rawCover _ ha
    have hbb := rawCover _ hb
    have hbc := rawCover _ hc
    have hbd := rawCover _ hd
    cases neg
    · obtain ⟨r,hr,hq⟩ := exists_bridge hcorner hx hy hba hbb hbc hbd
      exact ⟨_,List.mem_map.mpr ⟨r,hr,rfl⟩,hq⟩
    · simp only [orientCell, if_true] at hba hbb hbc hbd
      have hc₁ : ∃ r ∈ rs, r.contains (x-1,(22-y)-1) = true := by
        simpa only [show 22-y-1 = 21-y by omega] using hbc
      have hc₂ : ∃ r ∈ rs, r.contains (x,(22-y)-1) = true := by
        simpa only [show 22-y-1 = 21-y by omega] using hbd
      rw [show 21-(y-1) = 22-y by omega] at hba hbb
      obtain ⟨r,hr,hq⟩ := exists_bridge hcorner hx (show 0 < 22-y by omega) hc₁ hc₂ hba hbb
      exact ⟨_,List.mem_map.mpr ⟨r,hr,rfl⟩,(orient_bridge true r hy hy').2 hq⟩

private def projectRect (a b : Nat) (r : Rectangle) : Rectangle :=
  ⟨projectX a b r.left, r.top, projectX a b r.right, r.bottom⟩

private theorem project_contains (a b : Nat) (r : Rectangle) (x y : Nat) :
    (projectRect a b r).contains (x,y) = true ↔ r.contains (stretch a b x,y) = true := by
  rw [contains_iff, contains_iff]
  change projectX a b r.left ≤ x ∧ x < projectX a b r.right ∧ _ ↔ _
  have h : x < projectX a b r.right ↔ stretch a b x < r.right := by
    rw [← Nat.not_le, ← Nat.not_le, projectX_le_iff]
  rw [projectX_le_iff,h]
  rfl

private theorem stretch_mono (a b : Nat) : ∀ {x y}, x ≤ y → stretch a b x ≤ stretch a b y := by
  intro x y h
  unfold stretch skip
  split_ifs <;> omega

private theorem projectX_mono (a b : Nat) {x y : Nat} (hxy : x ≤ y) :
    projectX a b x ≤ projectX a b y := by
  apply (projectX_le_iff a b x _).2
  exact Nat.le_trans hxy ((projectX_le_iff a b y _).1 (Nat.le_refl _))

private theorem project_disjoint {a b : Nat} {r s : Rectangle} (h : r.disjoint s = true) :
    (projectRect a b r).disjoint (projectRect a b s) = true := by
  rw [disjoint_iff] at h ⊢
  rcases h with h | h | h | h
  · exact Or.inl (projectX_mono a b h)
  · exact Or.inr (Or.inl (projectX_mono a b h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

private def coversRow (r : Rectangle) (y : Nat) : Bool := r.top ≤ y && y < r.bottom

-- If the original clue was deleted, it was in an extension column. Its
-- orientation and row still constrain the rectangle at that strip's seam.
private def ghostAt (first : Bool) (r : Rectangle) : Bool :=
  touches (if first then 10 else 16) r &&
  ((coversRow r 1 && r.width ≤ r.height) ||
    ((coversRow r 4 || coversRow r 8 || (first && coversRow r 10)) && r.width < r.height))

private def relaxedFit (c : Clue) (r : Rectangle) : Bool :=
  match c with
  | .empty => ghostAt true r || ghostAt false r
  | .square => r.width == r.height || (touchesSeam r && r.width ≤ r.height)
  | .horizontal => r.height < r.width || touchesSeam r
  | .vertical => r.width < r.height

private theorem project_narrows (a b : Nat) (r : Rectangle) :
    (projectRect a b r).width ≤ r.width :=
  Nat.le_trans (squeeze_diff_le 16 b _ _) (squeeze_diff_le 10 a _ _)

private theorem project_fits {a b : Nat} {r : Rectangle} {c : Clue} (h : c.fits r = true) :
    relaxedFit c (projectRect a b r) = true := by
  have hh : (projectRect a b r).height = r.height := rfl
  have hw := project_narrows a b r
  have hw' (h : touchesSeam (projectRect a b r) = false) :
      (projectRect a b r).width = r.width := projectWidth_eq h
  cases c with
  | empty => contradiction
  | square =>
    simp only [Clue.fits, beq_iff_eq] at h
    cases he : touchesSeam (projectRect a b r)
    · simp [relaxedFit, hw' he, hh, h]
    · simp [relaxedFit, he, hh, ← h, hw]
  | horizontal =>
    cases he : touchesSeam (projectRect a b r)
    · simpa [Clue.fits, relaxedFit, he, hw' he, hh] using h
    · simp [relaxedFit, he]
  | vertical =>
    simp only [Clue.fits, decide_eq_true_eq] at h
    simpa [relaxedFit, hh] using Nat.lt_of_le_of_lt hw h

private theorem ghost_fit {a b X Y : Nat} {r : Rectangle} {first : Bool}
    (hy : Y < 22) (hc : r.contains (X,Y) = true)
    (hg : if first then 10 ≤ X ∧ X < 10+a else 16+a ≤ X ∧ X < 16+a+b)
    (hf : (mark a b (X,Y)).fits r = true) : ghostAt first (projectRect a b r) = true := by
  have hpic : picture a b (X,Y) = extensionChar first Y := by
    cases first <;> simp only [if_true, if_false, Bool.false_eq_true] at hg
    all_goals
      rw [row_lookup _ _ _ _ hy]
      split_ifs <;> first | rfl | omega
  have hX : projectX a b X = if first then 10 else 16 := by
    cases first <;> simp only [if_true, if_false, Bool.false_eq_true] at hg ⊢
    all_goals
      unfold projectX squeeze
      split_ifs <;> omega
  have hr := (contains_iff _ _ _).1 hc
  have hl := projectX_mono a b hr.1
  have hr' := projectX_mono a b (Nat.le_of_lt hr.2.1)
  have htouch : touches (if first then 10 else 16) (projectRect a b r) = true := by
    simpa only [touches, Bool.and_eq_true, decide_eq_true_eq, projectRect, ←hX] using And.intro hl hr'
  have hrow : coversRow (projectRect a b r) Y = true := by
    change (decide (r.top ≤ Y) && decide (Y < r.bottom)) = true
    simp [hr.2.2.1, hr.2.2.2]
  have hh : (projectRect a b r).height = r.height := rfl
  have hw := project_narrows a b r
  rw [mark, hpic, extensionChar] at hf
  simp only [ghostAt, htouch, Bool.true_and]
  split at hf
  · contradiction
  · split at hf
    · rename_i hY
      subst Y
      simp only [characterClue, if_true, Clue.fits, beq_iff_eq] at hf
      simp [hrow, hh, Nat.le_trans hw (Nat.le_of_eq hf)]
    · split at hf
      · rename_i hY
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hY
        have hv : (projectRect a b r).width < (projectRect a b r).height := by
          simp [characterClue, Clue.fits] at hf
          rw [hh]
          exact Nat.lt_of_le_of_lt hw hf
        simp only [hv, decide_true, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true]
        rcases hY with (he | he) | ⟨hb, he⟩
        · exact Or.inr (Or.inl (Or.inl (he ▸ hrow)))
        · exact Or.inr (Or.inl (Or.inr (he ▸ hrow)))
        · exact Or.inr (Or.inr ⟨hb,he ▸ hrow⟩)
      · contradiction

private structure Candidate (a b : Nat) (r : Rectangle) : Prop where
  nonempty : ∃ p, r.contains p = true
  inside : ∀ p, r.contains p = true → activeCell a b p = true
  label : (∃ p, r.contains p = true ∧ mark a b p ≠ .empty ∧
    relaxedFit (mark a b p) r = true ∧ ∀ q, r.contains q = true → mark a b q ≠ .empty → q = p) ∨
    ((∀ p, r.contains p = true → mark a b p = .empty) ∧ relaxedFit .empty r = true)

set_option maxHeartbeats 2000000 in
private theorem project_candidate {a b : Nat} {rs : List Rectangle} (til : Tiling a b rs)
    {r : Rectangle} (hr : r ∈ rs) {x y : Nat} (h : (projectRect a b r).contains (x,y) = true) :
    Candidate 0 0 (projectRect a b r) := by
  have hinside (u v : Nat) (hp : (projectRect a b r).contains (u,v) = true) :
      activeCell 0 0 (u,v) = true := by
    have hh := til.inside r hr _ ((project_contains a b r u v).1 hp)
    have hv := (active_bounds hh).2
    simpa only [activeCell, picture_stretch a b u v hv] using hh
  refine ⟨⟨(x,y),h⟩, ?_, ?_⟩
  · rintro ⟨u,v⟩ hp
    exact hinside u v hp
  obtain ⟨⟨X,Y⟩, hp, hn, hf, hu⟩ := til.label r hr
  have hy := (active_bounds (marked_active hn)).2
  rcases stretch_gap a b X with ⟨u,he⟩ | hg
  · have hq : (projectRect a b r).contains (u,Y) = true :=
      (project_contains a b r u Y).2 (by rwa [he])
    have hm : mark 0 0 (u,Y) = mark a b (X,Y) := by
      rw [mark, ← picture_stretch a b u Y hy, he]
      rfl
    refine Or.inl ⟨(u,Y), hq, hm ▸ hn, hm ▸ project_fits hf, ?_⟩
    rintro ⟨v,z⟩ hv hne
    have hz := (active_bounds (marked_active hne)).2
    have hm' : mark a b (stretch a b v,z) = mark 0 0 (v,z) :=
      congrArg characterClue (picture_stretch a b v z hz)
    have he' := hu _ ((project_contains a b r v z).1 hv) (hm' ▸ hne)
    have ⟨ex,ey⟩ := Prod.mk.inj he'
    have heq : stretch a b v = stretch a b u := ex.trans he.symm
    have hvu : v = u := by
      unfold stretch skip at heq
      split_ifs at heq <;> omega
    exact congrArg₂ Prod.mk hvu ey
  · refine Or.inr ⟨?_, ?_⟩
    · rintro ⟨v,z⟩ hv
      by_contra hne
      have hz := (active_bounds (marked_active hne)).2
      have hm' : mark a b (stretch a b v,z) = mark 0 0 (v,z) :=
        congrArg characterClue (picture_stretch a b v z hz)
      have he' := hu _ ((project_contains a b r v z).1 hv) (hm' ▸ hne)
      have he'' : stretch a b v = X := (Prod.mk.inj he').1
      unfold stretch skip at he''
      split_ifs at he'' <;> omega
    · rcases hg with hg | hg
      · exact Bool.or_eq_true_iff.mpr (Or.inl (ghost_fit (first := true) hy hp hg hf))
      · exact Bool.or_eq_true_iff.mpr (Or.inr (ghost_fit (first := false) hy hp hg hf))

private def projectList (a b : Nat) (rs : List Rectangle) : List Rectangle :=
  rs.map (projectRect a b)

private theorem projects_apart {a b : Nat} {rs : List Rectangle} (til : Tiling a b rs)
    {r s : Rectangle} (hr : r ∈ projectList a b rs) (hs : s ∈ projectList a b rs)
    (hne : r ≠ s) : r.disjoint s = true := by
  obtain ⟨r',hr',he⟩ := List.mem_map.mp hr
  obtain ⟨s',hs',he'⟩ := List.mem_map.mp hs
  subst r
  subst s
  exact project_disjoint (til.apart _ hr' _ hs' (fun hh => hne (congrArg (projectRect a b) hh)))

-- Each probe is either a mandatory cell or a vertex at which some rectangle
-- must bridge two adjacent cells.
private structure Probe where
  x : Nat
  y : Nat
  vertex : Bool

private def probePositions : List Probe :=
  [⟨5,3,false⟩, ⟨5,5,false⟩, ⟨5,7,false⟩, ⟨6,9,true⟩, ⟨6,10,true⟩,
   ⟨6,11,true⟩, ⟨6,12,true⟩, ⟨6,13,true⟩, ⟨6,16,true⟩, ⟨6,17,true⟩,
   ⟨6,18,true⟩, ⟨6,19,true⟩, ⟨7,14,false⟩, ⟨7,20,false⟩, ⟨13,10,false⟩,
   ⟨13,20,false⟩, ⟨14,12,true⟩, ⟨14,13,false⟩, ⟨14,15,false⟩, ⟨14,17,false⟩,
   ⟨14,19,true⟩, ⟨19,6,false⟩, ⟨19,20,false⟩, ⟨20,8,true⟩, ⟨20,9,false⟩,
   ⟨20,11,false⟩, ⟨20,13,false⟩, ⟨20,15,false⟩, ⟨20,17,false⟩, ⟨20,19,true⟩,
   ⟨24,2,true⟩]

private def Probe.shift (a b : Nat) (p : Probe) : Probe :=
  { p with x := p.x + (if 10 ≤ p.x then a else 0) + (if 16 ≤ p.x then b else 0) }

private def Probe.valid (a b : Nat) (p : Probe) : Bool :=
  if p.vertex then
    0 < p.x && 0 < p.y && p.y < 22 && seamFree p.x &&
      activeCell a b (p.x-1,p.y-1) && activeCell a b (p.x,p.y-1) &&
      activeCell a b (p.x-1,p.y) && activeCell a b (p.x,p.y)
  else activeCell a b (p.x,p.y)

private def Probe.hit (r : Rectangle) (p : Probe) : Bool :=
  if p.vertex then bridges r p.x p.y else r.contains (p.x,p.y)

private theorem probe_witness {a b : Nat} {rs : List Rectangle} (til : Tiling a b rs)
    (p : Probe) (hv : p.valid 0 0 = true) :
    ∃ r ∈ projectList a b rs, Candidate 0 0 r ∧ p.hit r = true := by
  obtain ⟨x,y,vertex⟩ := p
  cases vertex with
  | false =>
    change activeCell 0 0 (x,y) = true at hv
    have hy := (active_bounds hv).2
    have ha : activeCell a b (stretch a b x,y) = true := by
      simpa only [activeCell, picture_stretch a b x y hy] using hv
    obtain ⟨r,hr,hc⟩ := til.cover _ ha
    have hc' := (project_contains a b r x y).2 hc
    exact ⟨_,List.mem_map.mpr ⟨r,hr,rfl⟩,project_candidate til hr hc',hc'⟩
  | true =>
    simp only [Probe.valid, if_true, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨⟨⟨⟨⟨hx,hy⟩,hy'⟩,hs⟩,ha⟩,hb⟩,hc⟩,hd⟩ := hv
    have hstep := stretch_step (a := a) (b := b) hx hs
    have hX : 0 < stretch a b x := by omega
    have hXm : stretch a b x-1 = stretch a b (x-1) := by omega
    have ha' : activeCell a b (stretch a b x-1,y-1) = true := by
      simpa only [hXm, activeCell, picture_stretch a b (x-1) (y-1) (by omega)] using ha
    have hb' : activeCell a b (stretch a b x,y-1) = true := by
      simpa only [activeCell, picture_stretch a b x (y-1) (by omega)] using hb
    have hc' : activeCell a b (stretch a b x-1,y) = true := by
      simpa only [hXm, activeCell, picture_stretch a b (x-1) y hy'] using hc
    have hd' : activeCell a b (stretch a b x,y) = true := by
      simpa only [activeCell, picture_stretch a b x y hy'] using hd
    obtain ⟨r,hr,hbr⟩ := til.bridge (stretch a b x) y hX hy hy' ha' hb' hc' hd'
    have hHit : bridges (projectRect a b r) x y = true := by
      simpa only [bridges, Bool.or_eq_true, Bool.and_eq_true, project_contains, hXm] using hbr
    have hh : ∃ u v, (projectRect a b r).contains (u,v) = true := by
      have ht := hHit
      simp only [bridges, Bool.or_eq_true, Bool.and_eq_true] at ht
      rcases ht with ((hz | hz) | hz) | hz <;> exact ⟨_,_,hz.1⟩
    obtain ⟨u,v,huv⟩ := hh
    exact ⟨_,List.mem_map.mpr ⟨r,hr,rfl⟩,project_candidate til hr huv,hHit⟩

private def probes (a b : Nat) : List Probe :=
  (probePositions.map (Probe.shift a b)).filter (Probe.valid a b)

private def rowState (a b l r y : Nat) : Option Clue :=
  let pixels := rowChars a b y (clauseRows[y]?.getD "")
  let get := fun x => pixels[x]?.getD ' '
  let cols := List.range' l (r-l)
  if cols.all (fun x => mandatory (get x)) then
    match cols.filter (fun x => characterClue (get x) != .empty) with
    | [] => some .empty
    | [x] => some (characterClue (get x))
    | _ => none
  else none

private theorem rowState_spec {a b : Nat} {r : Rectangle} (H : Candidate a b r)
    {px py : Nat} (hp : r.contains (px,py) = true) (hn : mark a b (px,py) ≠ .empty)
    (hu : ∀ q, r.contains q = true → mark a b q ≠ .empty → q = (px,py))
    {y : Nat} (ht : r.top ≤ y) (hb : y < r.bottom) :
    rowState a b r.left r.right y = some (if y = py then mark a b (px,py) else .empty) := by
  have hp' := (contains_iff _ _ _).1 hp
  have hcols (x : Nat) : x ∈ List.range' r.left (r.right-r.left) ↔ r.left ≤ x ∧ x < r.right := by
    simp only [List.mem_range'_1]
    omega
  have hall : (List.range' r.left (r.right-r.left)).all (fun x => activeCell a b (x,y)) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    have ⟨hl,hr⟩ := (hcols x).1 hx
    exact H.inside _ ((contains_iff _ _ _).2 ⟨hl,hr,ht,hb⟩)
  change (if (List.range' r.left (r.right-r.left)).all (fun x => activeCell a b (x,y)) then
    match (List.range' r.left (r.right-r.left)).filter (fun x => mark a b (x,y) != .empty) with
    | [] => some .empty
    | [x] => some (mark a b (x,y))
    | _ => none
    else none) = _
  rw [if_pos hall]
  generalize hl : (List.range' r.left (r.right-r.left)).filter (fun x => mark a b (x,y) != .empty) = xs
  have hm (x : Nat) (hx : x ∈ xs) : x = px ∧ y = py := by
    rw [←hl, List.mem_filter] at hx
    have ⟨hxl,hxr⟩ := (hcols x).1 hx.1
    exact Prod.mk.inj (hu _ ((contains_iff _ _ _).2 ⟨hxl,hxr,ht,hb⟩) (by simpa using hx.2))
  by_cases he : y = py
  · subst y
    have hpx : px ∈ xs := by
      rw [←hl, List.mem_filter]
      exact ⟨(hcols _).2 ⟨hp'.1,hp'.2.1⟩,by simpa using hn⟩
    have hnodup : xs.Nodup := by
      rw [←hl]
      exact (List.nodup_range').filter _
    have hxs : xs = [px] := by
      rcases xs with _ | ⟨x, _ | ⟨z,zs⟩⟩
      · simp at hpx
      · simp only [List.mem_singleton] at hpx
        subst x
        rfl
      · have hx := (hm x (by simp)).1
        have hz := (hm z (by simp)).1
        subst x
        subst z
        simp at hnodup
    simp [hxs]
  · have hxs : xs = [] := by
      rcases xs with _ | ⟨x, xs⟩
      · rfl
      · exact False.elim (he (hm x (by simp)).2)
    simp [he,hxs]

private def joinLabels (c d : Clue) : Option Clue :=
  if c == .empty then some d else if d == .empty then some c else none

-- Grow a rectangle downwards. A missing cell or a second clue makes all
-- further extensions invalid.
private def grow (a b l rr t : Nat) (y : Nat) (c : Clue) : List (Option Clue) → List Rectangle
  | some d :: rest =>
    match joinLabels c d with
    | none => []
    | some c' =>
      let r : Rectangle := ⟨l,t,rr,y+1⟩
      let tail := grow a b l rr t (y+1) c' rest
      if relaxedFit c' r then r :: tail else tail
  | _ => []

private def candidates (a b : Nat) : List Rectangle :=
  let w := 25+a+b
  (List.range w).flatMap fun l => (List.range' (l+1) (w-l)).flatMap fun r =>
    let data := (List.range 22).map (rowState a b l r)
    (List.range 22).flatMap fun t => grow a b l r t t .empty (data.drop t)

private theorem grow_mem (a b : Nat) (r : Rectangle) (j : Nat) (c : Clue)
    (hj : j < r.bottom) (hf : relaxedFit c r = true)
    (xs : List (Option Clue)) (y : Nat) (hy : y < r.bottom)
    (hrows : ∀ i < r.bottom-y, xs[i]? = some (some (if y+i = j then c else .empty))) :
    r ∈ grow a b r.left r.right r.top y (if j < y then c else .empty) xs := by
  induction xs generalizing y with
  | nil =>
    have h0 := hrows 0 (by omega)
    simp at h0
  | cons hd tl ih =>
    have h0 := hrows 0 (by omega)
    simp only [List.getElem?_cons_zero, Nat.add_zero, Option.some.injEq] at h0
    subst hd
    have hc : joinLabels (if j < y then c else .empty) (if y = j then c else .empty) =
        some (if j < y+1 then c else .empty) := by
      unfold joinLabels
      split_ifs <;> simp_all <;> omega
    simp only [grow, hc]
    by_cases he : y+1 = r.bottom
    · have hj' : j < y+1 := by omega
      rw [if_pos hj']
      have he' : (⟨r.left,r.top,r.right,y+1⟩ : Rectangle) = r := by cases r; simp_all
      rw [he', if_pos hf]
      exact List.mem_cons_self
    · have htl : ∀ i < r.bottom-(y+1), tl[i]? = some (some (if y+1+i = j then c else .empty)) := by
        intro i hi
        simpa only [List.getElem?_cons_succ, show y+(i+1) = y+1+i by omega] using hrows (i+1) (by omega)
      have hh := ih (y+1) (by omega) htl
      generalize (if j < y+1 then c else .empty) = d at hh ⊢
      split
      · exact List.mem_cons_of_mem _ hh
      · exact hh

private theorem rowState_no_mark {a b : Nat} {r : Rectangle} (H : Candidate a b r)
    (hu : ∀ p, r.contains p = true → mark a b p = .empty)
    {y : Nat} (ht : r.top ≤ y) (hb : y < r.bottom) :
    rowState a b r.left r.right y = some .empty := by
  have hc (x : Nat) (hx : x ∈ List.range' r.left (r.right-r.left)) : r.contains (x,y) = true := by
    rw [List.mem_range'_1] at hx
    rw [contains_iff]
    omega
  have hall : (List.range' r.left (r.right-r.left)).all (fun x => activeCell a b (x,y)) = true :=
    List.all_eq_true.mpr fun x hx => H.inside _ (hc x hx)
  have hnil : (List.range' r.left (r.right-r.left)).filter (fun x => mark a b (x,y) != .empty) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp [hu _ (hc x hx)]
  change (if (List.range' r.left (r.right-r.left)).all (fun x => activeCell a b (x,y)) then
    match (List.range' r.left (r.right-r.left)).filter (fun x => mark a b (x,y) != .empty) with
    | [] => some .empty
    | [x] => some (mark a b (x,y))
    | _ => none
    else none) = _
  rw [if_pos hall, hnil]

private theorem mem_candidates {a b : Nat} {r : Rectangle} (H : Candidate a b r) : r ∈ candidates a b := by
  obtain ⟨⟨x,y⟩,hpt⟩ := H.nonempty
  have hp := (contains_iff _ _ _).1 hpt
  have ha := active_bounds (H.inside _ ((contains_iff _ _ _).2
    (show r.left ≤ r.right-1 ∧ r.right-1 < r.right ∧ r.top ≤ r.bottom-1 ∧ r.bottom-1 < r.bottom by omega)))
  simp only at ha
  have hdata : ∃ j c, r.top ≤ j ∧ j < r.bottom ∧ relaxedFit c r = true ∧
      ∀ y, r.top ≤ y → y < r.bottom →
        rowState a b r.left r.right y = some (if y=j then c else .empty) := by
    rcases H.label with ⟨⟨px,py⟩,hpt',hn,hf,hu⟩ | ⟨hu,hf⟩
    · have hg := (contains_iff _ _ _).1 hpt'
      exact ⟨py,mark a b (px,py),hg.2.2.1,hg.2.2.2,hf,fun _ => rowState_spec H hpt' hn hu⟩
    · exact ⟨r.top,.empty,Nat.le_refl _,by omega,hf,fun y ht hb => by
        simpa using rowState_no_mark H hu ht hb⟩
  obtain ⟨j,c,hjt,hjb,hf,hs⟩ := hdata
  unfold candidates
  apply List.mem_flatMap.mpr
  refine ⟨r.left,List.mem_range.mpr (by omega),List.mem_flatMap.mpr ?_⟩
  refine ⟨r.right,List.mem_range'_1.mpr (by omega),List.mem_flatMap.mpr ?_⟩
  refine ⟨r.top,List.mem_range.mpr (by omega),?_⟩
  have hrows (i : Nat) (hi : i < r.bottom-r.top) :
      ((((List.range 22).map (rowState a b r.left r.right)).drop r.top)[i]?) =
        some (some (if r.top+i = j then c else .empty)) := by
    rw [List.getElem?_drop, List.getElem?_map, List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.some.injEq]
    exact hs _ (by omega) (by omega)
  have h := grow_mem a b r j c hjb hf _ r.top (by omega) hrows
  simpa only [if_neg (show ¬ j < r.top by omega)] using h

private def compatible (r s : Rectangle) : Bool := (r == s) || r.disjoint s

private def Witnessed (rs : List Rectangle) (domains : List (List Rectangle)) : Prop :=
  ∀ d ∈ domains, ∃ r ∈ d, r ∈ rs

private def Separated (rs : List Rectangle) : Prop :=
  ∀ r ∈ rs, ∀ s ∈ rs, r ≠ s → r.disjoint s = true

private theorem compatible_of_mem {rs : List Rectangle} (sep : Separated rs)
    {r s : Rectangle} (hr : r ∈ rs) (hs : s ∈ rs) : compatible r s = true := by
  by_cases he : r = s
  · simp [compatible, he]
  · simp [compatible, sep _ hr _ hs he]

private def domains (a b : Nat) : List (List Rectangle) :=
  let qs := candidates a b
  (probes a b).map fun p => qs.filter p.hit

private theorem projected_witnesses {a b : Nat} {rs : List Rectangle} (til : Tiling a b rs) :
    Witnessed (projectList a b rs) (domains 0 0) := by
  intro d hd
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
  have hv := (List.mem_filter.mp hp).2
  obtain ⟨r,hr,hc,hh⟩ := probe_witness til p hv
  exact ⟨r,List.mem_filter.mpr ⟨mem_candidates hc,hh⟩,hr⟩

-- The trace uses stable indices into the list of probe domains. Pruning removes
-- choices without support, splitting tries every choice, and closure requires
-- an empty domain.
private inductive Step where
  | prune (i j : Nat)
  | split (i : Nat)
  | close (i : Nat)

private abbrev Domains := List (List Rectangle)

private def checkTrace : List Step → List Domains → Bool
  | [], pending => pending.isEmpty
  | .prune i j :: steps, ds :: pending =>
    match ds[i]?, ds[j]? with
    | some xs, some ys =>
      checkTrace steps (ds.set i (xs.filter fun r => ys.any (compatible r)) :: pending)
    | _, _ => false
  | .split i :: steps, ds :: pending =>
    match ds[i]? with
    | some xs => checkTrace steps (xs.map (fun r => ds.set i [r]) ++ pending)
    | none => false
  | .close i :: steps, ds :: pending =>
    match ds[i]? with
    | some [] => checkTrace steps pending
    | _ => false
  | _ :: _, [] => false

private theorem domain_mem {ds : Domains} {i : Nat} {xs : List Rectangle}
    (h : ds[i]? = some xs) : xs ∈ ds := by
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp h
  rw [←he]
  exact List.getElem_mem _

private theorem set_witnessed {rs : List Rectangle} {ds : Domains}
    (hw : Witnessed rs ds) (i : Nat) {xs : List Rectangle} (hx : ∃ r ∈ xs, r ∈ rs) :
    Witnessed rs (ds.set i xs) := by
  intro d hd
  rcases List.mem_or_eq_of_mem_set hd with hm | rfl
  · exact hw d hm
  · exact hx

private theorem checkTrace_sound {rs : List Rectangle} (sep : Separated rs)
    (steps : List Step) (pending : List Domains) (h : checkTrace steps pending = true) :
    ∀ ds ∈ pending, ¬ Witnessed rs ds := by
  induction steps generalizing pending with
  | nil =>
    have he : pending = [] := by simpa [checkTrace] using h
    simp [he]
  | cons step steps ih =>
    cases pending with
    | nil => simp
    | cons ds pending =>
      intro qs hqs hw
      cases step with
      | prune i j =>
        simp only [checkTrace] at h
        split at h
        · rename_i xs ys hx hy
          rcases List.mem_cons.mp hqs with rfl | hm
          ·
            obtain ⟨r,hr,hr'⟩ := hw _ (domain_mem hx)
            obtain ⟨s,hs,hs'⟩ := hw _ (domain_mem hy)
            have h' := set_witnessed hw i (xs := xs.filter fun r => ys.any (compatible r))
              ⟨r,List.mem_filter.mpr ⟨hr,List.any_eq_true.mpr ⟨s,hs,compatible_of_mem sep hr' hs'⟩⟩,hr'⟩
            exact ih _ h _ List.mem_cons_self h'
          · exact ih _ h _ (List.mem_cons_of_mem _ hm) hw
        · contradiction
      | split i =>
        simp only [checkTrace] at h
        split at h
        · rename_i xs hx
          rcases List.mem_cons.mp hqs with rfl | hm
          · obtain ⟨r,hr,hr'⟩ := hw _ (domain_mem hx)
            exact ih _ h _ (List.mem_append_left _ (List.mem_map.mpr ⟨r,hr,rfl⟩))
              (set_witnessed hw i ⟨r,by simp,hr'⟩)
          · exact ih _ h _ (List.mem_append_right _ hm) hw
        · contradiction
      | close i =>
        simp only [checkTrace] at h
        split at h
        · rename_i hx
          rcases List.mem_cons.mp hqs with rfl | hm
          · obtain ⟨r,hr,_⟩ := hw _ (domain_mem hx)
            exact List.not_mem_nil hr
          · exact ih _ h _ hm hw
        · contradiction

private def allFalseTrace : List Step :=
  [.prune 0 30, .prune 21 30, .prune 23 21, .prune 20 15, .prune 12 13, .prune 14 15, .prune 16
   14, .prune 29 22, .prune 21 22, .prune 23 21, .prune 1 0, .prune 11 13, .prune 10 11, .prune
   12 10, .prune 13 10, .prune 9 11, .prune 9 10, .prune 8 9, .prune 12 8, .prune 7 12, .prune
   22 21, .prune 29 21, .split 2, .prune 1 2, .prune 21 1, .prune 23 1, .prune 14 1, .prune 16
   1, .prune 22 1, .prune 29 1, .prune 28 29, .prune 27 28, .prune 26 27, .prune 25 26, .prune
   24 25, .prune 23 24, .prune 21 23, .close 21, .prune 3 2, .prune 4 3, .prune 5 3, .split 7,
   .prune 6 7, .prune 12 6, .prune 5 6, .prune 4 5, .prune 14 4, .prune 16 4, .prune 15 4,
   .prune 20 4, .prune 3 4, .prune 19 20, .prune 18 19, .prune 17 18, .prune 16 17, .prune 14
   16, .close 14, .prune 12 7, .prune 3 12, .prune 4 3, .prune 6 12, .prune 5 12, .prune 4 5,
   .close 4]


-- Evaluate the concrete refutation with the Lean kernel.
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem allFalseTrace_checked : checkTrace allFalseTrace [domains 0 0] = true := by
  decide +kernel

end TatamibariClause

open TatamibariClause in
theorem solution (a b : Nat) (negative : Bool) :
    ¬ (clauseGadget a b negative).locallySolvable
      (clauseProfile a b negative [false,false,false]) := by
  rintro ⟨rs, h⟩
  have ht := normalize (a := a) (b := b) (neg := negative) h
  have hsep : Separated (projectList a b (rs.map (orientRect negative))) := by
    intro r hr s hs hne
    exact projects_apart ht hr hs hne
  exact checkTrace_sound hsep allFalseTrace [domains 0 0] allFalseTrace_checked
    _ List.mem_cons_self (projected_witnesses ht)
