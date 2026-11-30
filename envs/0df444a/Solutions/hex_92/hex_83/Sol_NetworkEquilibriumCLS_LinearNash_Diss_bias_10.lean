-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.Diss.bias_10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:26:12.067959+00:00
-- url     : https://prove2.me/submissions/535dec03-f416-41d5-97e3-ae041f779415

import Definitions.hex_a9.hex_3b.Def_NetworkEquilibriumCLS_LinearNash_DissColors

set_option maxHeartbeats 1000000
namespace KGAux
open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss

def bF (c : ℕ → Bool) (v : ℕ) (g : Gadget) : List (Bool × ℕ) :=
  (g.outs.filter (fun rv => rv.2 == v)).map (fun rv =>
    (!(if (g.wires (g.inputs.map (BNet.blk c))).getD rv.1 false then c 0 else !c 0), g.scale))

theorem bF_nil (c : ℕ → Bool) (v : ℕ) (g : Gadget) (h : ∀ rv ∈ g.outs, rv.2 ≠ v) : bF c v g = [] := by
  unfold bF
  simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro rv hr
  simpa using h rv hr

theorem fam_nil (c : ℕ → Bool) (v s : ℕ) (F : List Gadget) (h : ∀ g ∈ F, ∀ rv ∈ g.outs, rv.2 ≠ v) :
    (withScale s F).flatMap (bF c v) = [] := by
  rw [List.flatMap_eq_nil_iff]
  intro g hg
  simp only [withScale, List.mem_map] at hg
  obtain ⟨g0, hg0, rfl⟩ := hg
  exact bF_nil c v _ (h g0 hg0)

theorem biasNbr_dissNet (D : NorCkt) (c : ℕ → Bool) (v : ℕ) :
    (dissNet D).biasNbr c v =
      (withScale (b8 D) (gad8 D)).flatMap (bF c v) ++ (withScale (b9 D) [gad9 D 0, gad9 D 1]).flatMap (bF c v) ++
      (withScale (b10 D) [gad10 D]).flatMap (bF c v) ++ (withScale (b12 D) (gad12 D)).flatMap (bF c v) ++
      (withScale (b13 D) (gad13 D)).flatMap (bF c v) ++ (withScale (b14 D) (gad14 D)).flatMap (bF c v) ++
      (withScale b15 (gad15 D)).flatMap (bF c v) := by
  simp only [BNet.biasNbr, dissNet, List.flatMap_append]
  rfl

theorem range_single {α : Type} (n t0 : ℕ) (f : ℕ → List α) (h0 : t0 < n)
    (h : ∀ t < n, t ≠ t0 → f t = []) : (List.range n).flatMap f = f t0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases hn : t0 = n
    · subst hn
      have : (List.range t0).flatMap f = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro t ht
        rw [List.mem_range] at ht
        exact h t (by omega) (by omega)
      simp [this]
    · rw [ih (by omega) (fun t ht hne => h t (by omega) hne)]
      simp [h n (by omega) (Ne.symm hn)]

theorem tgt (c : ℕ → Bool) (h01 : c 0 ≠ c 1) (w : Bool) :
    (!(if w then c 0 else !c 0)) = rawCol c (!w) := by
  have : c 1 = !c 0 := by cases h : c 0 <;> cases h' : c 1 <;> simp_all
  cases w <;> simp [rawCol, this]

theorem blk_col (c : ℕ → Bool) (h01 : c 0 ≠ c 1) (u : ℕ) : rawCol c (BNet.blk c u) = c u := by
  have : c 1 = !c 0 := by cases h : c 0 <;> cases h' : c 1 <;> simp_all
  unfold rawCol BNet.blk
  cases h : c u <;> cases h' : c 0 <;> simp_all

theorem fam2 (c : ℕ → Bool) (v s n : ℕ) (G : ℕ → ℕ → Gadget) :
    (withScale s ([0, 1].flatMap fun κ => (List.range n).map (G κ))).flatMap (bF c v) =
      (List.range n).flatMap (fun t => bF c v {G 0 t with scale := s}) ++
      (List.range n).flatMap (fun t => bF c v {G 1 t with scale := s}) := by
  simp [withScale, List.flatMap_map, List.flatMap_append, Function.comp_def]

theorem outs8 (D : NorCkt) : ∀ g ∈ gad8 D, ∀ rv ∈ g.outs, ∃ κ < 2, ∃ t < D.n, rv.2 = vx D κ (t + 1) := by
  intro g hg rv hr
  simp only [gad8, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map, List.mem_range] at hg
  rcases hg with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> simp [copyGad] at hr <;> subst hr
  · exact ⟨0, by omega, t, ht, rfl⟩
  · exact ⟨1, by omega, t, ht, rfl⟩

theorem outs15 (D : NorCkt) : ∀ g ∈ gad15 D, ∀ rv ∈ g.outs, ∃ κ < 2, ∃ t < D.N, rv.2 = vg D κ (t + 1) 0 := by
  intro g hg rv hr
  simp only [gad15, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map, List.mem_range] at hg
  rcases hg with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> simp at hr <;> subst hr
  · exact ⟨0, by omega, t, ht, rfl⟩
  · exact ⟨1, by omega, t, ht, rfl⟩

theorem outs9 (D : NorCkt) : ∀ g ∈ [gad9 D 0, gad9 D 1], ∀ rv ∈ g.outs, ∃ κ < 2, ∃ j < 2 * D.N + 2,
    rv.2 = vy D κ j ∨ rv.2 = vz D κ j := by
  intro g hg rv hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> simp [gad9] at hr
  · rcases hr with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · exact ⟨0, by omega, j, hj, Or.inl rfl⟩
    · exact ⟨0, by omega, j, hj, Or.inr rfl⟩
  · rcases hr with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · exact ⟨1, by omega, j, hj, Or.inl rfl⟩
    · exact ⟨1, by omega, j, hj, Or.inr rfl⟩

theorem outs10 (D : NorCkt) : ∀ g ∈ [gad10 D], ∀ rv ∈ g.outs, rv.2 = vU 0 ∨ rv.2 = vU 1 := by
  intro g hg rv hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg
  simp [gad10] at hr
  rcases hr with rfl | rfl <;> simp

theorem outs12 (D : NorCkt) : ∀ g ∈ gad12 D, ∀ rv ∈ g.outs, ∃ κ < 2, ∃ t < D.N,
    ∃ s ∈ [1, 2, 6, 7, 5, 23, 24, 26, 3, 4, 8, 21, 22, 25, 27, 28], rv.2 = vg D κ (t + 1) s := by
  intro g hg rv hr
  simp only [gad12, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map, List.mem_range] at hg
  rcases hg with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> simp only [copyGad, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  · refine ⟨0, by omega, t, ht, ?_⟩
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · refine ⟨1, by omega, t, ht, ?_⟩
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

theorem outs13 (D : NorCkt) : ∀ g ∈ gad13 D, ∀ rv ∈ g.outs, ∃ κ < 2, ∃ t < D.N,
    ∃ j, 1 ≤ j ∧ j ≤ 12 ∧ rv.2 = vg D κ (t + 1) (8 + j) := by
  intro g hg rv hr
  simp only [gad13, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map, List.mem_range] at hg
  rcases hg with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  · refine ⟨0, by omega, t, ht, ?_⟩
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
    exacts [⟨1, by omega, by omega, rfl⟩, ⟨2, by omega, by omega, rfl⟩, ⟨3, by omega, by omega, rfl⟩,
      ⟨4, by omega, by omega, rfl⟩, ⟨5, by omega, by omega, rfl⟩, ⟨6, by omega, by omega, rfl⟩,
      ⟨7, by omega, by omega, rfl⟩, ⟨8, by omega, by omega, rfl⟩, ⟨9, by omega, by omega, rfl⟩,
      ⟨10, by omega, by omega, rfl⟩, ⟨11, by omega, by omega, rfl⟩, ⟨12, by omega, by omega, rfl⟩]
  · refine ⟨1, by omega, t, ht, ?_⟩
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
    exacts [⟨1, by omega, by omega, rfl⟩, ⟨2, by omega, by omega, rfl⟩, ⟨3, by omega, by omega, rfl⟩,
      ⟨4, by omega, by omega, rfl⟩, ⟨5, by omega, by omega, rfl⟩, ⟨6, by omega, by omega, rfl⟩,
      ⟨7, by omega, by omega, rfl⟩, ⟨8, by omega, by omega, rfl⟩, ⟨9, by omega, by omega, rfl⟩,
      ⟨10, by omega, by omega, rfl⟩, ⟨11, by omega, by omega, rfl⟩, ⟨12, by omega, by omega, rfl⟩]

theorem outs14 (D : NorCkt) : ∀ g ∈ gad14 D, ∀ rv ∈ g.outs, ∃ κ < 2, ∃ i, 1 ≤ i ∧ i ≤ D.m ∧
    ∃ j, 13 ≤ j ∧ j ≤ 16 ∧ rv.2 = vu D κ i j := by
  intro g hg rv hr
  simp only [gad14, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map, List.mem_range] at hg
  rcases hg with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · refine ⟨0, by omega, ?_⟩
    split_ifs at hr with h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [⟨t + 1, by omega, h, 14, by omega, by omega, rfl⟩, ⟨t + 1, by omega, h, 13, by omega, by omega, rfl⟩]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [⟨t + 1 - D.m, by omega, by omega, 15, by omega, by omega, rfl⟩,
        ⟨t + 1 - D.m, by omega, by omega, 16, by omega, by omega, rfl⟩]
  · refine ⟨1, by omega, ?_⟩
    split_ifs at hr with h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [⟨t + 1, by omega, h, 14, by omega, by omega, rfl⟩, ⟨t + 1, by omega, h, 13, by omega, by omega, rfl⟩]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [⟨t + 1 - D.m, by omega, by omega, 15, by omega, by omega, rfl⟩,
        ⟨t + 1 - D.m, by omega, by omega, 16, by omega, by omega, rfl⟩]

theorem nil8 (D : NorCkt) (c : ℕ → Bool) (v s : ℕ) (h : ∀ κ < 2, ∀ t < D.n, vx D κ (t + 1) ≠ v) :
    (withScale s (gad8 D)).flatMap (bF c v) = [] :=
  fam_nil c v s _ (fun g hg rv hr => by
    obtain ⟨κ, hκ, t, ht, he⟩ := outs8 D g hg rv hr
    rw [he]; exact h κ hκ t ht)

theorem nil9 (D : NorCkt) (c : ℕ → Bool) (v s : ℕ) (h : ∀ κ < 2, ∀ j < 2 * D.N + 2, vy D κ j ≠ v ∧ vz D κ j ≠ v) :
    (withScale s [gad9 D 0, gad9 D 1]).flatMap (bF c v) = [] :=
  fam_nil c v s _ (fun g hg rv hr => by
    obtain ⟨κ, hκ, j, hj, he⟩ := outs9 D g hg rv hr
    rcases he with he | he <;> rw [he]
    exacts [(h κ hκ j hj).1, (h κ hκ j hj).2])

theorem nil10 (D : NorCkt) (c : ℕ → Bool) (v s : ℕ) (h : vU 0 ≠ v ∧ vU 1 ≠ v) :
    (withScale s [gad10 D]).flatMap (bF c v) = [] :=
  fam_nil c v s _ (fun g hg rv hr => by
    rcases outs10 D g hg rv hr with he | he <;> rw [he]
    exacts [h.1, h.2])

theorem nil12 (D : NorCkt) (c : ℕ → Bool) (v s : ℕ)
    (h : ∀ κ < 2, ∀ t < D.N, ∀ s ∈ [1, 2, 6, 7, 5, 23, 24, 26, 3, 4, 8, 21, 22, 25, 27, 28], vg D κ (t + 1) s ≠ v) :
    (withScale s (gad12 D)).flatMap (bF c v) = [] :=
  fam_nil c v s _ (fun g hg rv hr => by
    obtain ⟨κ, hκ, t, ht, s, hs, he⟩ := outs12 D g hg rv hr
    rw [he]; exact h κ hκ t ht s hs)

theorem nil13 (D : NorCkt) (c : ℕ → Bool) (v s : ℕ)
    (h : ∀ κ < 2, ∀ t < D.N, ∀ j, 1 ≤ j → j ≤ 12 → vg D κ (t + 1) (8 + j) ≠ v) :
    (withScale s (gad13 D)).flatMap (bF c v) = [] :=
  fam_nil c v s _ (fun g hg rv hr => by
    obtain ⟨κ, hκ, t, ht, j, hj1, hj2, he⟩ := outs13 D g hg rv hr
    rw [he]; exact h κ hκ t ht j hj1 hj2)

theorem nil14 (D : NorCkt) (c : ℕ → Bool) (v s : ℕ)
    (h : ∀ κ < 2, ∀ i, 1 ≤ i → i ≤ D.m → ∀ j, 13 ≤ j → j ≤ 16 → vu D κ i j ≠ v) :
    (withScale s (gad14 D)).flatMap (bF c v) = [] :=
  fam_nil c v s _ (fun g hg rv hr => by
    obtain ⟨κ, hκ, i, hi1, hi2, j, hj1, hj2, he⟩ := outs14 D g hg rv hr
    rw [he]; exact h κ hκ i hi1 hi2 j hj1 hj2)

theorem nil15 (D : NorCkt) (c : ℕ → Bool) (v s : ℕ) (h : ∀ κ < 2, ∀ t < D.N, vg D κ (t + 1) 0 ≠ v) :
    (withScale s (gad15 D)).flatMap (bF c v) = [] :=
  fam_nil c v s _ (fun g hg rv hr => by
    obtain ⟨κ, hκ, t, ht, he⟩ := outs15 D g hg rv hr
    rw [he]; exact h κ hκ t ht)

theorem two_cases (κ : ℕ) (h : κ < 2) : κ = 0 ∨ κ = 1 := by omega

theorem bF_copy (c : ℕ → Bool) (h01 : c 0 ≠ c 1) (v src : ℕ) (same opp : List ℕ) (s : ℕ) :
    bF c v {copyGad src same opp with scale := s} =
      (same.filter (· == v)).map (fun _ => (rawCol c (BNet.blk c src), s)) ++
      (opp.filter (· == v)).map (fun _ => (rawCol c (!BNet.blk c src), s)) := by
  have hw : ∀ (g : Gadget) (b : Bool), g.gates = [(0, 0), (1, 1)] → g.wires [b] = [b, !b, b] := by
    intro g b hg; unfold Gadget.wires; rw [hg]; cases b <;> rfl
  unfold bF
  simp only [copyGad, List.filter_append, List.map_append, List.filter_map, List.map_map, List.map_cons, List.map_nil]
  rw [hw _ _ rfl]
  congr 1
  · apply List.map_congr_left
    intro u _
    simp [tgt c h01]
  · apply List.map_congr_left
    intro u _
    simp [tgt c h01]

theorem copy_outs (src : ℕ) (same opp : List ℕ) (s : ℕ) (rv : ℕ × ℕ)
    (h : rv ∈ ({copyGad src same opp with scale := s} : Gadget).outs) : rv.2 ∈ same ∨ rv.2 ∈ opp := by
  simp only [copyGad, List.mem_append, List.mem_map] at h
  rcases h with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · exact Or.inl hu
  · exact Or.inr hu

theorem vg_beq (D : NorCkt) (κ i a b : ℕ) : (vg D κ i a == vg D κ i b) = (a == b) := by
  unfold vg
  by_cases h : a = b
  · subst h; simp
  · have : (base D κ + D.n + 29 * (i - 1) + a == base D κ + D.n + 29 * (i - 1) + b) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; omega
    rw [this]; simp [h]

theorem vg_ne (D : NorCkt) (κ κ' a b s t : ℕ) (hκ : κ < 2) (hκ' : κ' < 2) (ha : a < D.N) (hb : b < D.N)
    (hs : s < 29) (ht : t < 29) (h : κ ≠ κ' ∨ a ≠ b ∨ s ≠ t) : vg D κ (a + 1) s ≠ vg D κ' (b + 1) t := by
  rcases two_cases κ hκ with rfl | rfl <;> rcases two_cases κ' hκ' with rfl | rfl <;>
    simp only [vg, base, blkSize] <;> omega

theorem bF_unfold (c : ℕ → Bool) (v s : ℕ) (g : Gadget) :
    bF c v {g with scale := s} = (g.outs.filter (fun rv => rv.2 == v)).map (fun rv =>
      (!(if (g.wires (g.inputs.map (BNet.blk c))).getD rv.1 false then c 0 else !c 0), s)) := rfl

theorem filter_range_eq (n j0 : ℕ) (h : j0 < n) : (List.range n).filter (· == j0) = [j0] := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.filter_append]
    by_cases hn : j0 = n
    · subst hn
      have : (List.range j0).filter (· == j0) = [] := by
        rw [List.filter_eq_nil_iff]
        intro t ht
        rw [List.mem_range] at ht
        simp only [beq_iff_eq]; omega
      rw [this]; simp
    · rw [ih (by omega)]
      have : (n == j0) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; omega
      simp [List.filter_cons, this]

def ev (x : List Bool) (gs : List (ℕ × ℕ)) : List Bool :=
  gs.foldl (fun acc p => acc ++ [!(acc.getD p.1 false || acc.getD p.2 false)]) x

theorem ev_append (x : List Bool) (gs hs : List (ℕ × ℕ)) : ev x (gs ++ hs) = ev (ev x gs) hs := by
  unfold ev; rw [List.foldl_append]

theorem ev_prefix (hs : List (ℕ × ℕ)) : ∀ x : List Bool, ∃ l, ev x hs = x ++ l := by
  induction hs with
  | nil => intro x; exact ⟨[], by simp [ev]⟩
  | cons h hs ih =>
    intro x
    obtain ⟨l, hl⟩ := ih (x ++ [!(x.getD h.1 false || x.getD h.2 false)])
    refine ⟨[!(x.getD h.1 false || x.getD h.2 false)] ++ l, ?_⟩
    show ev (x ++ [!(x.getD h.1 false || x.getD h.2 false)]) hs = _
    rw [hl, List.append_assoc]

theorem ev_length (gs : List (ℕ × ℕ)) : ∀ x : List Bool, (ev x gs).length = x.length + gs.length := by
  induction gs with
  | nil => intro x; simp [ev]
  | cons h hs ih =>
    intro x
    show (ev (x ++ [!(x.getD h.1 false || x.getD h.2 false)]) hs).length = _
    rw [ih]; simp; omega

theorem ev_snoc (x : List Bool) (gs : List (ℕ × ℕ)) (a b : ℕ) :
    ev x (gs ++ [(a, b)]) = ev x gs ++ [!((ev x gs).getD a false || (ev x gs).getD b false)] := by
  rw [ev_append]; rfl

def Val (x : List Bool) (B : Bld) (w : ℕ) (v : Bool) : Prop :=
  w < x.length + B.gs.length ∧ (ev x B.gs).getD w false = v

def Ext (B B' : Bld) : Prop := B'.k = B.k ∧ ∃ l, B'.gs = B.gs ++ l

theorem Ext.rfl' (B : Bld) : Ext B B := ⟨rfl, [], by simp⟩

theorem Ext.trans' {B B' B'' : Bld} (h1 : Ext B B') (h2 : Ext B' B'') : Ext B B'' := by
  obtain ⟨k1, l1, e1⟩ := h1; obtain ⟨k2, l2, e2⟩ := h2
  exact ⟨k2.trans k1, l1 ++ l2, by rw [e2, e1, List.append_assoc]⟩

theorem Val.mono {x : List Bool} {B B' : Bld} {w : ℕ} {v : Bool} (h : Ext B B') (hv : Val x B w v) :
    Val x B' w v := by
  obtain ⟨_, l, e⟩ := h
  obtain ⟨h1, h2⟩ := hv
  rw [Val, e, ev_append]
  obtain ⟨l', hl'⟩ := ev_prefix l (ev x B.gs)
  rw [hl']
  refine ⟨by simp; omega, ?_⟩
  rw [List.getD_append _ _ _ _ (by rw [ev_length]; exact h1), h2]

def Comp (x : List Bool) (B : Bld) (r : Bld × ℕ) (v : Bool) : Prop := Ext B r.1 ∧ Val x r.1 r.2 v

theorem nor_spec {x : List Bool} {B : Bld} {a b : ℕ} {va vb : Bool} (hk : x.length = B.k)
    (ha : Val x B a va) (hb : Val x B b vb) : Comp x B (B.nor a b) (!(va || vb)) := by
  refine ⟨⟨rfl, [(a, b)], rfl⟩, ?_, ?_⟩
  · simp [Bld.nor]; omega
  · simp only [Bld.nor]
    rw [ev_snoc, ha.2, hb.2, List.getD_append_right _ _ _ _ (by rw [ev_length]; omega)]
    rw [ev_length, ← hk]; simp

theorem not_spec {x : List Bool} {B : Bld} {a : ℕ} {va : Bool} (hk : x.length = B.k)
    (ha : Val x B a va) : Comp x B (B.not a) (!va) := by
  have h := nor_spec hk ha ha
  simpa [Bld.not] using h

theorem and_spec {x : List Bool} {B : Bld} {a b : ℕ} {va vb : Bool} (hk : x.length = B.k)
    (ha : Val x B a va) (hb : Val x B b vb) : Comp x B (B.and a b) (va && vb) := by
  have h1 := not_spec hk ha
  have h2 := not_spec (hk.trans h1.1.1.symm) (hb.mono h1.1)
  have h3 := nor_spec (hk.trans (h2.1.1.trans h1.1.1).symm) (h1.2.mono h2.1) h2.2
  have e : (!(!va || !vb)) = (va && vb) := by cases va <;> cases vb <;> rfl
  rw [e] at h3
  exact ⟨h1.1.trans' (h2.1.trans' h3.1), h3.2⟩

theorem or_spec {x : List Bool} {B : Bld} {a b : ℕ} {va vb : Bool} (hk : x.length = B.k)
    (ha : Val x B a va) (hb : Val x B b vb) : Comp x B (B.or a b) (va || vb) := by
  have h1 := nor_spec hk ha hb
  have h2 := not_spec (hk.trans h1.1.1.symm) h1.2
  rw [Bool.not_not] at h2
  exact ⟨h1.1.trans' h2.1, h2.2⟩

theorem xor_spec {x : List Bool} {B : Bld} {a b : ℕ} {va vb : Bool} (hk : x.length = B.k)
    (ha : Val x B a va) (hb : Val x B b vb) : Comp x B (B.xor a b) (va != vb) := by
  have h1 := or_spec hk ha hb
  have k1 : x.length = (B.or a b).1.k := hk.trans h1.1.1.symm
  have h2 := and_spec k1 (ha.mono h1.1) (hb.mono h1.1)
  have k2 : x.length = ((B.or a b).1.and a b).1.k := k1.trans h2.1.1.symm
  have h3 := not_spec k2 h2.2
  have k3 := k2.trans h3.1.1.symm
  have h4 := and_spec k3 ((h1.2.mono h2.1).mono h3.1) h3.2
  have e : ((va || vb) && !(va && vb)) = (va != vb) := by cases va <;> cases vb <;> rfl
  rw [e] at h4
  exact ⟨h1.1.trans' (h2.1.trans' (h3.1.trans' h4.1)), h4.2⟩

theorem eqb_spec {x : List Bool} {B : Bld} {a b : ℕ} {va vb : Bool} (hk : x.length = B.k)
    (ha : Val x B a va) (hb : Val x B b vb) : Comp x B (B.eqb a b) (va == vb) := by
  have h1 := xor_spec hk ha hb
  have h2 := not_spec (hk.trans h1.1.1.symm) h1.2
  have e : (!(va != vb)) = (va == vb) := by cases va <;> cases vb <;> rfl
  rw [e] at h2
  exact ⟨h1.1.trans' h2.1, h2.2⟩

theorem mux_spec {x : List Bool} {B : Bld} {s a b : ℕ} {vs va vb : Bool} (hk : x.length = B.k)
    (hs : Val x B s vs) (ha : Val x B a va) (hb : Val x B b vb) :
    Comp x B (B.mux s a b) (if vs then va else vb) := by
  have h1 := and_spec hk hs ha
  have k1 : x.length = (B.and s a).1.k := hk.trans h1.1.1.symm
  have h2 := not_spec k1 (hs.mono h1.1)
  have k2 := k1.trans h2.1.1.symm
  have h3 := and_spec k2 h2.2 ((hb.mono h1.1).mono h2.1)
  have k3 := k2.trans h3.1.1.symm
  have h4 := or_spec k3 ((h1.2.mono h2.1).mono h3.1) h3.2
  have e : ((vs && va) || (!vs && vb)) = (if vs then va else vb) := by cases vs <;> cases va <;> cases vb <;> rfl
  rw [e] at h4
  exact ⟨h1.1.trans' (h2.1.trans' (h3.1.trans' h4.1)), h4.2⟩

theorem gv_fuel (D : NorCkt) (hW : D.WF) (X : List Bool) : ∀ d, ∀ i, D.N - i = d → 1 ≤ i → i ≤ D.N →
    ∀ k, D.N + 1 ≤ k + i → D.gv X k i = D.gv X (D.N + 1) i := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i hd hi1 hi2 k hk
    obtain ⟨k0, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by omega⟩
    obtain ⟨_, h2, h3⟩ := hW
    simp only [NorCkt.gv]
    by_cases hc : i ≤ D.N - D.n
    · obtain ⟨a1, a2, b1, b2⟩ := h2 i hi1 hc
      have ea : D.gv X k0 (D.inp i).1 = D.gv X D.N (D.inp i).1 := by
        rw [ih (D.N - (D.inp i).1) (by omega) _ rfl (by omega) a2 k0 (by omega),
          ih (D.N - (D.inp i).1) (by omega) _ rfl (by omega) a2 D.N (by omega)]
      have eb : D.gv X k0 (D.inp i).2 = D.gv X D.N (D.inp i).2 := by
        rw [ih (D.N - (D.inp i).2) (by omega) _ rfl (by omega) b2 k0 (by omega),
          ih (D.N - (D.inp i).2) (by omega) _ rfl (by omega) b2 D.N (by omega)]
      simp only [a2, b2, if_true, ea, eb]
    · have e := h3 (i - (D.N - D.n)) (by omega) (by omega)
      rw [show D.N - D.n + (i - (D.N - D.n)) = i by omega] at e
      rw [e]
      simp only [show ¬ (D.N + (i - (D.N - D.n)) ≤ D.N) by omega, if_false]

theorem val_unfold (D : NorCkt) (hW : D.WF) (X : List Bool) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ D.N) :
    D.val X i = !((if (D.inp i).1 ≤ D.N then D.val X (D.inp i).1 else X.getD ((D.inp i).1 - D.N - 1) false) ||
      (if (D.inp i).2 ≤ D.N then D.val X (D.inp i).2 else X.getD ((D.inp i).2 - D.N - 1) false)) := by
  have hW' := hW
  obtain ⟨_, h2, h3⟩ := hW'
  unfold NorCkt.val
  conv_lhs => rw [NorCkt.gv]
  by_cases hc : i ≤ D.N - D.n
  · obtain ⟨a1, a2, b1, b2⟩ := h2 i hi1 hc
    simp only [a2, b2, if_true]
    rw [gv_fuel D hW X _ (D.inp i).1 rfl (by omega) a2 D.N (by omega),
      gv_fuel D hW X _ (D.inp i).2 rfl (by omega) b2 D.N (by omega)]
  · have e := h3 (i - (D.N - D.n)) (by omega) (by omega)
    rw [show D.N - D.n + (i - (D.N - D.n)) = i by omega] at e
    rw [e]
    simp only [show ¬ (D.N + (i - (D.N - D.n)) ≤ D.N) by omega, if_false]

theorem evalD_spec (D : NorCkt) (hW : D.WF) (x : List Bool) (B : Bld) (xin : ℕ → ℕ) (X : List Bool)
    (hk : x.length = B.k) (hin : ∀ kk, 1 ≤ kk → kk ≤ D.n → Val x B (xin kk) (X.getD (kk - 1) false)) :
    Ext B (B.evalD D xin) ∧ ∀ i, 1 ≤ i → i ≤ D.N →
      Val x (B.evalD D xin) (B.k + B.gs.length + (D.N - i)) (D.val X i) := by
  have hW' := hW
  obtain ⟨_, h2, h3⟩ := hW'
  set s := B.k + B.gs.length with hs
  set src : ℕ → ℕ := fun r => if r ≤ D.N then s + (D.N - r) else xin (r - D.N) with hsrc
  set g : ℕ → ℕ × ℕ := fun t => (src (D.inp (D.N - t)).1, src (D.inp (D.N - t)).2) with hg
  have main : ∀ T, T ≤ D.N → Ext B ⟨B.k, B.gs ++ (List.range T).map g⟩ ∧
      ∀ t < T, Val x ⟨B.k, B.gs ++ (List.range T).map g⟩ (s + t) (D.val X (D.N - t)) := by
    intro T
    induction T with
    | zero => intro _; exact ⟨⟨rfl, [], by simp⟩, fun t ht => by omega⟩
    | succ T ih =>
      intro hT
      obtain ⟨e1, v1⟩ := ih (by omega)
      set BT : Bld := ⟨B.k, B.gs ++ (List.range T).map g⟩ with hBT
      have hkT : x.length = BT.k := hk
      have srcv : ∀ r, (r ≤ D.N → D.N - T < r ∧ 1 ≤ r) → (D.N < r → 1 ≤ r - D.N ∧ r - D.N ≤ D.n) →
          Val x BT (src r) (if r ≤ D.N then D.val X r else X.getD (r - D.N - 1) false) := by
        intro r hr1 hr2
        by_cases hr : r ≤ D.N
        · simp only [hsrc, hr, if_true]
          have := v1 (D.N - r) (by omega)
          rwa [show D.N - (D.N - r) = r by omega] at this
        · simp only [hsrc, hr, if_false]
          obtain ⟨a, b⟩ := hr2 (by omega)
          have := hin (r - D.N) a b
          rw [show r - D.N - 1 = r - D.N - 1 from rfl]
          exact this.mono e1
      have i1 : 1 ≤ D.N - T := by omega
      have hval := val_unfold D hW X (D.N - T) i1 (by omega)
      have ha : Val x BT (g T).1 (if (D.inp (D.N - T)).1 ≤ D.N then D.val X (D.inp (D.N - T)).1
          else X.getD ((D.inp (D.N - T)).1 - D.N - 1) false) := by
        apply srcv
        · intro hr
          by_cases hc : D.N - T ≤ D.N - D.n
          · have := h2 (D.N - T) i1 hc; omega
          · have e := h3 (D.N - T - (D.N - D.n)) (by omega) (by omega)
            rw [show D.N - D.n + (D.N - T - (D.N - D.n)) = D.N - T by omega] at e
            rw [e] at hr; simp at hr; omega
        · intro hr
          by_cases hc : D.N - T ≤ D.N - D.n
          · have := h2 (D.N - T) i1 hc; omega
          · have e := h3 (D.N - T - (D.N - D.n)) (by omega) (by omega)
            rw [show D.N - D.n + (D.N - T - (D.N - D.n)) = D.N - T by omega] at e
            rw [e]; simp; omega
      have hb : Val x BT (g T).2 (if (D.inp (D.N - T)).2 ≤ D.N then D.val X (D.inp (D.N - T)).2
          else X.getD ((D.inp (D.N - T)).2 - D.N - 1) false) := by
        apply srcv
        · intro hr
          by_cases hc : D.N - T ≤ D.N - D.n
          · have := h2 (D.N - T) i1 hc; omega
          · have e := h3 (D.N - T - (D.N - D.n)) (by omega) (by omega)
            rw [show D.N - D.n + (D.N - T - (D.N - D.n)) = D.N - T by omega] at e
            rw [e] at hr; simp at hr; omega
        · intro hr
          by_cases hc : D.N - T ≤ D.N - D.n
          · have := h2 (D.N - T) i1 hc; omega
          · have e := h3 (D.N - T - (D.N - D.n)) (by omega) (by omega)
            rw [show D.N - D.n + (D.N - T - (D.N - D.n)) = D.N - T by omega] at e
            rw [e]; simp; omega
      have hn := nor_spec hkT ha hb
      rw [← hval] at hn
      have eq : (BT.nor (g T).1 (g T).2).1 = ⟨B.k, B.gs ++ (List.range (T + 1)).map g⟩ := by
        simp [Bld.nor, hBT, List.range_succ]
      have eq2 : (BT.nor (g T).1 (g T).2).2 = s + T := by
        simp [Bld.nor, hBT, hs]; omega
      obtain ⟨hn1, hn2⟩ := hn
      rw [eq] at hn1
      rw [eq, eq2] at hn2
      refine ⟨e1.trans' hn1, ?_⟩
      intro t ht
      by_cases htT : t < T
      · exact (v1 t htT).mono hn1
      · rw [show t = T by omega]; exact hn2
  obtain ⟨e, v⟩ := main D.N le_rfl
  have hB : B.evalD D xin = ⟨B.k, B.gs ++ (List.range D.N).map g⟩ := rfl
  rw [hB]
  refine ⟨e, fun i hi1 hi2 => ?_⟩
  have := v (D.N - i) (by omega)
  rwa [show D.N - (D.N - i) = i by omega] at this

def ltv (l : List (Bool × Bool)) (acc : Bool) : Bool :=
  l.foldl (fun acc p => (!p.1 && p.2) || ((p.1 == p.2) && acc)) acc

def eqv (l : List (Bool × Bool)) (acc : Bool) : Bool :=
  l.foldl (fun acc p => acc && (p.1 == p.2)) acc

def ltStep (acc : Bld × ℕ) (p : ℕ × ℕ) : Bld × ℕ :=
  let q := acc.1.not p.1
  let r := q.1.and q.2 p.2
  let e := r.1.eqb p.1 p.2
  let f := e.1.and e.2 acc.2
  f.1.or r.2 f.2

theorem ltStep_spec (x : List Bool) (f : ℕ → Bool) (S : Bld × ℕ) (p : ℕ × ℕ) (acc : Bool)
    (hk : x.length = S.1.k) (hp1 : Val x S.1 p.1 (f p.1)) (hp2 : Val x S.1 p.2 (f p.2)) (hw : Val x S.1 S.2 acc) :
    Comp x S.1 (ltStep S p) ((!f p.1 && f p.2) || ((f p.1 == f p.2) && acc)) := by
  have h1 := not_spec hk hp1
  have k1 := hk.trans h1.1.1.symm
  have h2 := and_spec k1 h1.2 (hp2.mono h1.1)
  have k2 := k1.trans h2.1.1.symm
  have h3 := eqb_spec k2 ((hp1.mono h1.1).mono h2.1) ((hp2.mono h1.1).mono h2.1)
  have k3 := k2.trans h3.1.1.symm
  have h4 := and_spec k3 h3.2 (((hw.mono h1.1).mono h2.1).mono h3.1)
  have k4 := k3.trans h4.1.1.symm
  have h5 := or_spec k4 ((h2.2.mono h3.1).mono h4.1) h4.2
  exact ⟨h1.1.trans' (h2.1.trans' (h3.1.trans' (h4.1.trans' h5.1))), h5.2⟩

theorem ltBits_spec (x : List Bool) (f : ℕ → Bool) : ∀ (ab : List (ℕ × ℕ)) (S : Bld × ℕ) (acc : Bool),
    x.length = S.1.k → (∀ p ∈ ab, Val x S.1 p.1 (f p.1) ∧ Val x S.1 p.2 (f p.2)) → Val x S.1 S.2 acc →
    Comp x S.1 (ab.foldl ltStep S) (ltv (ab.map fun p => (f p.1, f p.2)) acc) := by
  intro ab
  induction ab with
  | nil => intro S acc _ _ hw; exact ⟨Ext.rfl' S.1, hw⟩
  | cons p ab ih =>
    intro S acc hk hab hw
    obtain ⟨hp1, hp2⟩ := hab p (by simp)
    have h := ltStep_spec x f S p acc hk hp1 hp2 hw
    have := ih (ltStep S p) _ (hk.trans h.1.1.symm) (fun q hq => ⟨((hab q (by simp [hq])).1).mono h.1,
      ((hab q (by simp [hq])).2).mono h.1⟩) h.2
    rw [List.foldl_cons]
    exact ⟨h.1.trans' this.1, this.2⟩

theorem ltBits_eq (B : Bld) (w : ℕ) (ab : List (ℕ × ℕ)) : B.ltBits w ab = ab.foldl ltStep (B, w) := rfl

theorem eqVec_spec (x : List Bool) (f : ℕ → Bool) : ∀ (ab : List (ℕ × ℕ)) (B : Bld) (w : ℕ) (acc : Bool),
    x.length = B.k → (∀ p ∈ ab, Val x B p.1 (f p.1) ∧ Val x B p.2 (f p.2)) → Val x B w acc →
    Comp x B (B.eqVec w ab) (eqv (ab.map fun p => (f p.1, f p.2)) acc) := by
  intro ab
  induction ab with
  | nil => intro B w acc _ _ hw; exact ⟨Ext.rfl' B, hw⟩
  | cons p ab ih =>
    intro B w acc hk hab hw
    obtain ⟨hp1, hp2⟩ := hab p (by simp)
    have h1 := eqb_spec hk hp1 hp2
    have k1 := hk.trans h1.1.1.symm
    have h2 := and_spec k1 (hw.mono h1.1) h1.2
    have E : Ext B ((B.eqb p.1 p.2).1.and w (B.eqb p.1 p.2).2).1 := h1.1.trans' h2.1
    have := ih _ _ _ (hk.trans E.1.symm) (fun q hq => ⟨((hab q (by simp [hq])).1).mono E,
      ((hab q (by simp [hq])).2).mono E⟩) h2.2
    exact ⟨E.trans' this.1, this.2⟩

theorem ltv_correct : ∀ (l : List (Bool × Bool)) (acc : Bool),
    ltv l acc = decide (bitsVal (l.map Prod.fst) < bitsVal (l.map Prod.snd) ∨
      (bitsVal (l.map Prod.fst) = bitsVal (l.map Prod.snd) ∧ acc = true)) := by
  intro l
  induction l with
  | nil => intro acc; cases acc <;> simp [ltv, bitsVal]
  | cons p l ih =>
    intro acc
    show ltv l _ = _
    rw [ih]
    simp only [List.map_cons, bitsVal, List.foldr_cons]
    obtain ⟨a, b⟩ := p
    dsimp only
    cases a <;> cases b <;> cases acc <;> rw [Bool.eq_iff_iff] <;> simp <;> omega

theorem eqv_correct : ∀ (l : List (Bool × Bool)) (acc : Bool),
    eqv l acc = (acc && l.all (fun p => p.1 == p.2)) := by
  intro l
  induction l with
  | nil => intro acc; simp [eqv]
  | cons p l ih =>
    intro acc
    show eqv l _ = _
    rw [ih]; simp [Bool.and_assoc]

theorem Val.self {x : List Bool} {B : Bld} {w : ℕ} {v : Bool} (h : Val x B w v) :
    Val x B w ((ev x B.gs).getD w false) := by
  rw [h.2]; exact h

theorem Val0 (x : List Bool) (k w : ℕ) (hk : x.length = k) (hw : w < k) :
    Val x ⟨k, []⟩ w (x.getD w false) := ⟨by simp; omega, rfl⟩

theorem cmp_spec (D : NorCkt) (hW : D.WF) (x : List Bool) (k fw : ℕ) (hk : x.length = k)
    (X0 X1 : List Bool) (hfw : Val x ⟨k, []⟩ fw false)
    (h0 : ∀ kk, 1 ≤ kk → kk ≤ D.n → Val x ⟨k, []⟩ (kk - 1) (X0.getD (kk - 1) false))
    (h1 : ∀ kk, 1 ≤ kk → kk ≤ D.n → Val x ⟨k, []⟩ (D.n + kk - 1) (X1.getD (kk - 1) false)) :
    Comp x ⟨k, []⟩ (cmpPart D k fw) (decide (D.value X0 < D.value X1)) ∧
    ∀ i, 1 ≤ i → i ≤ D.N → Val x (cmpPart D k fw).1 (k + (D.N - i)) (D.val X0 i) ∧
      Val x (cmpPart D k fw).1 (k + D.N + (D.N - i)) (D.val X1 i) := by
  have hm : D.m ≤ D.N := by have := hW.1; omega
  set B0 : Bld := ⟨k, []⟩ with hB0
  obtain ⟨E1, V1⟩ := evalD_spec D hW x B0 (fun kk => kk - 1) X0 hk h0
  set B1 := B0.evalD D (fun kk => kk - 1) with hB1
  have hk1 : x.length = B1.k := hk.trans E1.1.symm
  have hl1 : B1.gs.length = D.N := by simp [hB1, Bld.evalD, hB0]
  obtain ⟨E2, V2⟩ := evalD_spec D hW x B1 (fun kk => D.n + kk - 1) X1 hk1
    (fun kk a b => (h1 kk a b).mono E1)
  set B2 := B1.evalD D (fun kk => D.n + kk - 1) with hB2
  have hk2 : x.length = B2.k := hk1.trans E2.1.symm
  have v0 : ∀ i, 1 ≤ i → i ≤ D.N → Val x B2 (k + (D.N - i)) (D.val X0 i) := by
    intro i a b
    have := (V1 i a b).mono E2
    simpa [hB0] using this
  have v1 : ∀ i, 1 ≤ i → i ≤ D.N → Val x B2 (k + D.N + (D.N - i)) (D.val X1 i) := by
    intro i a b
    have := V2 i a b
    rw [show B1.k = k from E1.1, hl1] at this
    exact this
  have hcmp : cmpPart D k fw = B2.ltBits fw ((List.range D.m).map fun t => (k + (D.N - (t + 1)), k + D.N + (D.N - (t + 1)))) := rfl
  set f : ℕ → Bool := fun w => (ev x B2.gs).getD w false with hf
  have hpairs : ∀ p ∈ (List.range D.m).map (fun t => (k + (D.N - (t + 1)), k + D.N + (D.N - (t + 1)))),
      Val x B2 p.1 (f p.1) ∧ Val x B2 p.2 (f p.2) := by
    intro p hp
    simp only [List.mem_map, List.mem_range] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    exact ⟨(v0 (t + 1) (by omega) (by omega)).self, (v1 (t + 1) (by omega) (by omega)).self⟩
  have L := ltBits_spec x f _ (B2, fw) false hk2 hpairs ((hfw.mono E1).mono E2)
  rw [ltBits_eq, ← hcmp] at *
  have hv : ltv (((List.range D.m).map fun t => (k + (D.N - (t + 1)), k + D.N + (D.N - (t + 1)))).map
      fun p => (f p.1, f p.2)) false = decide (D.value X0 < D.value X1) := by
    rw [ltv_correct]
    have e0 : (((List.range D.m).map fun t => (k + (D.N - (t + 1)), k + D.N + (D.N - (t + 1)))).map
        fun p => (f p.1, f p.2)).map Prod.fst = (List.range D.m).map (fun i => D.val X0 (i + 1)) := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro t ht
      rw [List.mem_range] at ht
      exact (v0 (t + 1) (by omega) (by omega)).2
    have e1 : (((List.range D.m).map fun t => (k + (D.N - (t + 1)), k + D.N + (D.N - (t + 1)))).map
        fun p => (f p.1, f p.2)).map Prod.snd = (List.range D.m).map (fun i => D.val X1 (i + 1)) := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro t ht
      rw [List.mem_range] at ht
      exact (v1 (t + 1) (by omega) (by omega)).2
    rw [e0, e1]
    unfold NorCkt.value
    simp
  rw [hv] at L
  refine ⟨⟨E1.trans' (E2.trans' L.1), L.2⟩, fun i a b => ⟨(v0 i a b).mono L.1, (v1 i a b).mono L.1⟩⟩

theorem map_beq_map {α : Type} (l : List α) (f g : α → Bool) :
    (l.map f == l.map g) = l.all (fun a => f a == g a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.cons_beq_cons, ih]

theorem all_range_congr (n : ℕ) (f g : ℕ → Bool) (h : ∀ t < n, f t = g t) :
    (List.range n).all f = (List.range n).all g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.all_append, List.all_append, ih (fun t ht => h t (by omega))]
    simp [h n (by omega)]

end KGAux

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss KGAux

theorem KGAux.sem10 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (h01 : c 0 ≠ c 1) :
    ∃ r0 r1, (gad10 D).outs = [(r0, vU 0), (r1, vU 1)] ∧
      ((gad10 D).wires ((gad10 D).inputs.map (BNet.blk c))).getD r0 false =
        !(if !decide (D.value (inX D c 0) < D.value (inX D c 1)) then BNet.blk c (vy D 0 1) else !BNet.blk c (vy D 1 1)) ∧
      ((gad10 D).wires ((gad10 D).inputs.map (BNet.blk c))).getD r1 false =
        !(if !decide (D.value (inX D c 0) < D.value (inX D c 1)) then !BNet.blk c (vy D 0 1) else BNet.blk c (vy D 1 1)) := by
  unfold gad10
  extract_lets n k fw p ge ny0 ny1 t0 t1 o0 o1
  refine ⟨o0.2, o1.2, rfl, ?_⟩
  set X : List Bool := (List.map (fun t => vx D 0 (t + 1)) (List.range n) ++ List.map (fun t => vx D 1 (t + 1)) (List.range n) ++
    [vy D 0 1, vy D 1 1, 1]).map (BNet.blk c) with hX
  show (ev X o1.1.gs).getD o0.2 false = _ ∧ (ev X o1.1.gs).getD o1.2 false = _
  have hk : X.length = k := by simp [hX, k, n]; omega
  have g0 : ∀ t < n, X.getD t false = (inX D c 0).getD t false := by
    intro t ht
    simp [hX, inX, List.getD_eq_getElem?_getD, List.getElem?_append_left, ht, n] at *
  have g1 : ∀ t < n, X.getD (n + t) false = (inX D c 1).getD t false := by
    intro t ht
    simp [hX, inX, List.getD_eq_getElem?_getD, List.getElem?_append_left, List.getElem?_append_right, ht, n] at *
  have gY0 : X.getD (2 * n) false = BNet.blk c (vy D 0 1) := by
    rw [show 2 * n = n + (n + 0) by omega]
    simp [hX, List.getD_eq_getElem?_getD, List.getElem?_append_right, n]
  have gY1 : X.getD (2 * n + 1) false = BNet.blk c (vy D 1 1) := by
    rw [show 2 * n + 1 = n + (n + 1) by omega]
    simp [hX, List.getD_eq_getElem?_getD, List.getElem?_append_right, n]
  have gF : X.getD (2 * n + 2) false = false := by
    rw [show 2 * n + 2 = n + (n + 2) by omega]
    simp [hX, List.getD_eq_getElem?_getD, List.getElem?_append_right, n, BNet.blk]
    cases h : c 0 <;> cases h' : c 1 <;> simp_all
  have hfw : Val X ⟨k, []⟩ fw false := by
    have := Val0 X k fw hk (by omega); rwa [gF] at this
  have cmp := cmp_spec D hW X k fw hk (inX D c 0) (inX D c 1) hfw
    (fun kk a b => by have := Val0 X k (kk - 1) hk (by omega); rwa [g0 (kk - 1) (by omega)] at this)
    (fun kk a b => by
      have := Val0 X k (n + (kk - 1)) hk (by omega)
      rw [g1 (kk - 1) (by omega)] at this
      rw [show D.n + kk - 1 = n + (kk - 1) by omega]
      exact this)
  set LT := decide (D.value (inX D c 0) < D.value (inX D c 1)) with hLT
  have vY0 : Val X ⟨k, []⟩ (2 * n) (BNet.blk c (vy D 0 1)) := by
    have := Val0 X k (2 * n) hk (by omega); rwa [gY0] at this
  have vY1 : Val X ⟨k, []⟩ (2 * n + 1) (BNet.blk c (vy D 1 1)) := by
    have := Val0 X k (2 * n + 1) hk (by omega); rwa [gY1] at this
  have hp : Comp X ⟨k, []⟩ p LT := cmp.1
  have hk1 : X.length = p.1.k := hk.trans hp.1.1.symm
  have hge : Comp X p.1 ge (!LT) := not_spec hk1 hp.2
  have hk2 : X.length = ge.1.k := hk1.trans hge.1.1.symm
  have C2 : Ext ⟨k, []⟩ ge.1 := hp.1.trans' hge.1
  have hny0 : Comp X ge.1 ny0 (!BNet.blk c (vy D 0 1)) := not_spec hk2 (vY0.mono C2)
  have hk3 : X.length = ny0.1.k := hk2.trans hny0.1.1.symm
  have C3 : Ext ⟨k, []⟩ ny0.1 := C2.trans' hny0.1
  have hny1 : Comp X ny0.1 ny1 (!BNet.blk c (vy D 1 1)) := not_spec hk3 (vY1.mono C3)
  have hk4 : X.length = ny1.1.k := hk3.trans hny1.1.1.symm
  have C4 : Ext ⟨k, []⟩ ny1.1 := C3.trans' hny1.1
  have ht0 : Comp X ny1.1 t0 (if !LT then BNet.blk c (vy D 0 1) else !BNet.blk c (vy D 1 1)) :=
    mux_spec hk4 ((hge.2.mono hny0.1).mono hny1.1) (vY0.mono C4) hny1.2
  have hk5 : X.length = t0.1.k := hk4.trans ht0.1.1.symm
  have ht1 : Comp X t0.1 t1 (if !LT then !BNet.blk c (vy D 0 1) else BNet.blk c (vy D 1 1)) :=
    mux_spec hk5 (((hge.2.mono hny0.1).mono hny1.1).mono ht0.1) ((hny0.2.mono hny1.1).mono ht0.1)
      ((vY1.mono C4).mono ht0.1)
  have hk6 : X.length = t1.1.k := hk5.trans ht1.1.1.symm
  have ho0 : Comp X t1.1 o0 (!(if !LT then BNet.blk c (vy D 0 1) else !BNet.blk c (vy D 1 1))) :=
    not_spec hk6 (ht0.2.mono ht1.1)
  have hk7 : X.length = o0.1.k := hk6.trans ho0.1.1.symm
  have ho1 : Comp X o0.1 o1 (!(if !LT then !BNet.blk c (vy D 0 1) else BNet.blk c (vy D 1 1))) :=
    not_spec hk7 (ht1.2.mono ho0.1)
  exact ⟨(ho0.2.mono ho1.1).2, ho1.2.2⟩

theorem KGAux.red10 (D : NorCkt) (c : ℕ → Bool) (v : ℕ) (hv : v = vU 0 ∨ v = vU 1) :
    (dissNet D).biasNbr c v = bF c v {gad10 D with scale := b10 D} := by
  rw [biasNbr_dissNet,
    nil8 D c _ _ (by
      intro κ' hκ' t ht
      rcases two_cases κ' hκ' with rfl | rfl <;> rcases hv with rfl | rfl <;>
        simp only [vx, vU, base, blkSize] <;> omega),
    nil9 D c _ _ (by
      intro κ' hκ' t ht
      rcases two_cases κ' hκ' with rfl | rfl <;> rcases hv with rfl | rfl <;>
        simp only [vy, vz, vU, base, blkSize] <;> omega),
    nil12 D c _ _ (by
      intro κ' hκ' t ht s hs
      rcases two_cases κ' hκ' with rfl | rfl <;> rcases hv with rfl | rfl <;>
        simp only [vg, vU, base, blkSize] <;> omega),
    nil13 D c _ _ (by
      intro κ' hκ' t ht j hj1 hj2
      rcases two_cases κ' hκ' with rfl | rfl <;> rcases hv with rfl | rfl <;>
        simp only [vg, vU, base, blkSize] <;> omega),
    nil14 D c _ _ (by
      intro κ' hκ' i' hi1' hi2' j hj1 hj2
      rcases two_cases κ' hκ' with rfl | rfl <;> rcases hv with rfl | rfl <;>
        simp only [vu, vU, base, blkSize] <;> omega),
    nil15 D c _ _ (by
      intro κ' hκ' t ht
      rcases two_cases κ' hκ' with rfl | rfl <;> rcases hv with rfl | rfl <;>
        simp only [vg, vU, base, blkSize] <;> omega)]
  simp [withScale]

theorem solution (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (h01 : c 0 ≠ c 1) :
    (dissNet D).biasNbr c (vU 0) =
        [(rawCol c (if D.value (inX D c 1) ≤ D.value (inX D c 0) then BNet.blk c (vy D 0 1)
          else !BNet.blk c (vy D 1 1)), b10 D)] ∧
      (dissNet D).biasNbr c (vU 1) =
        [(rawCol c (if D.value (inX D c 1) ≤ D.value (inX D c 0) then !BNet.blk c (vy D 0 1)
          else BNet.blk c (vy D 1 1)), b10 D)] := by
  obtain ⟨r0, r1, ho, h0, h1⟩ := KGAux.sem10 D hW c h01
  have e : (!decide (D.value (inX D c 0) < D.value (inX D c 1))) = decide (D.value (inX D c 1) ≤ D.value (inX D c 0)) := by
    rw [Bool.eq_iff_iff]; simp
  rw [e] at h0 h1
  constructor
  · rw [KGAux.red10 D c _ (Or.inl rfl), bF_unfold, ho]
    simp only [List.filter_cons, List.filter_nil, vU, beq_self_eq_true, ↓reduceIte, Nat.reduceAdd, Nat.reduceBEq,
      Bool.false_eq_true, List.map_cons, List.map_nil, h0, tgt c h01, Bool.not_not]
    by_cases hc : D.value (inX D c 1) ≤ D.value (inX D c 0) <;> simp [hc]
  · rw [KGAux.red10 D c _ (Or.inr rfl), bF_unfold, ho]
    simp only [List.filter_cons, List.filter_nil, vU, beq_self_eq_true, ↓reduceIte, Nat.reduceAdd, Nat.reduceBEq,
      Bool.false_eq_true, List.map_cons, List.map_nil, h1, tgt c h01, Bool.not_not]
    by_cases hc : D.value (inX D c 1) ≤ D.value (inX D c 0) <;> simp [hc]
