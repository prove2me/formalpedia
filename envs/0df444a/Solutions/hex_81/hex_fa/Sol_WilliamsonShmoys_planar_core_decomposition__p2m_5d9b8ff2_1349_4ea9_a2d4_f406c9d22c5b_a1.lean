-- Prove2me | solution 1 for WilliamsonShmoys.planar_core_decomposition__p2m_5d9b8ff2_1349_4ea9_a2d4_f406c9d22c5b_a1
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:53:38.980819+00:00
-- url     : https://prove2.me/submissions/5bc7f3e8-09e3-4128-9bca-d52b9622c249

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib
import Mathlib.Tactic

section P2MPlanarPrelude

open WilliamsonShmoys Set SimpleGraph

namespace P2MPlanar

variable {V : Type} [Fintype V] [LinearOrder V]

omit [Fintype V] in
theorem rev_arc {α : Type*} (f : ℝ → α) :
    MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) :=
  fun t ht => ⟨by dsimp only; linarith [ht.2], by dsimp only; linarith [ht.1]⟩

theorem comap {W : Type} [Fintype W] [LinearOrder W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : W → V) (hf : Function.Injective f) (hadj : ∀ a b, H.Adj a b → G.Adj (f a) (f b))
    (hG : HasPlanarDrawingOn G) : HasPlanarDrawingOn H := by
  obtain ⟨p, arc, hp, he, hc⟩ := hG
  let A : W → W → ℝ → ℝ × ℝ := fun a b t => if f a < f b then arc (f a) (f b) t else arc (f b) (f a) (1-t)
  have rv : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := rev_arc (id : ℝ → ℝ)
  -- every new arc is an old arc, possibly reversed
  have key : ∀ a b, a < b → H.Adj a b → ∃ (x y : V) (σ : ℝ → ℝ), x < y ∧ G.Adj x y ∧ s(x,y) = s(f a, f b) ∧
      (∀ t, A a b t = arc x y (σ t)) ∧ ((σ = fun t => t) ∧ x = f a ∧ y = f b ∨ (σ = fun t => 1 - t) ∧ x = f b ∧ y = f a) := by
    intro a b hab h
    have hG' := hadj a b h
    have hne : f a ≠ f b := fun e => hab.ne (hf e)
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact ⟨f a, f b, fun t => t, h1, hG', rfl, fun t => by simp [A, h1], Or.inl ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨f b, f a, fun t => 1 - t, h1, hG'.symm, Sym2.eq_swap, fun t => by simp [A, not_lt.2 h1.le],
        Or.inr ⟨rfl, rfl, rfl⟩⟩
  refine ⟨p ∘ f, A, hp.comp hf, ?_, ?_⟩
  · intro a b hab h
    obtain ⟨x, y, σ, hxy, hxyG, -, hA, hcase⟩ := key a b hab h
    obtain ⟨c1, i1, z1, o1, v1⟩ := he x y hxy hxyG
    have hA' : A a b = fun t => arc x y (σ t) := funext hA
    rw [hA']
    rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨c1, i1, z1, o1, fun t ht w => v1 t ht (f w)⟩
    · refine ⟨c1.comp (continuous_const.sub continuous_id).continuousOn rv, ?_, ?_, ?_, ?_⟩
      · intro s hs t ht e
        have := i1 (rv hs) (rv ht) e
        linarith
      · simpa using o1
      · simpa using z1
      · intro t ht w
        exact v1 (1-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (f w)
  · intro a b x y hab hxy h1 h2 hne t ht s hs heq
    obtain ⟨a1, b1, σ, l1, g1, e1, hA, hcase⟩ := key a b hab h1
    obtain ⟨x1, y1, τ, l2, g2, e2, hB, hcase2⟩ := key x y hxy h2
    rw [hA, hB] at heq
    have hne' : (a1, b1) ≠ (x1, y1) := by
      intro e
      simp only [Prod.mk.injEq] at e
      rw [e.1, e.2] at e1
      have := e1.symm.trans e2
      rcases Sym2.eq_iff.1 this with ⟨p1, p2⟩ | ⟨p1, p2⟩
      · exact hne (by rw [hf p1, hf p2])
      · have q1 := hf p1; have q2 := hf p2
        rw [q1, q2] at hab; exact lt_asymm hab hxy
    have hσ : σ t ∈ Icc (0:ℝ) 1 := by
      rcases hcase with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩
      · exact ht
      · exact rv ht
    have hτ : τ s ∈ Icc (0:ℝ) 1 := by
      rcases hcase2 with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩
      · exact hs
      · exact rv hs
    have := hc a1 b1 x1 y1 l1 l2 g1 g2 hne' _ hσ _ hτ heq
    constructor
    · rcases hcase with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩
      · exact this.1
      · rcases this.1 with h | h
        · right; dsimp only at h; linarith
        · left; dsimp only at h; linarith
    · rcases hcase2 with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩
      · exact this.2
      · rcases this.2 with h | h
        · right; dsimp only at h; linarith
        · left; dsimp only at h; linarith

theorem mono {G H : SimpleGraph V} (h : H ≤ G) (hG : HasPlanarDrawingOn G) : HasPlanarDrawingOn H :=
  comap id Function.injective_id (fun _ _ ha => h ha) hG

def EdgeData (H : SimpleGraph V) (p : V → ℝ × ℝ) (arc : V → V → ℝ → ℝ × ℝ) : Prop :=
  ∀ u v, u < v → H.Adj u v →
      ContinuousOn (arc u v) (Set.Icc 0 1) ∧
      Set.InjOn (arc u v) (Set.Icc 0 1) ∧
      arc u v 0 = p u ∧
      arc u v 1 = p v ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w, arc u v t ≠ p w

def CrossData (H : SimpleGraph V) (arc : V → V → ℝ → ℝ × ℝ) : Prop :=
  ∀ u v x y, u < v → x < y → H.Adj u v → H.Adj x y →
      (u, v) ≠ (x, y) → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∀ s ∈ Set.Icc (0 : ℝ) 1, arc u v t = arc x y s →
          (t = 0 ∨ t = 1) ∧ (s = 0 ∨ s = 1)

/-- a new curve that meets old edges only at endpoints -/
def Clean (H : SimpleGraph V) (arc : V → V → ℝ → ℝ × ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  ∀ x y, x < y → H.Adj x y → ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s ∈ Set.Icc (0:ℝ) 1, γ t = arc x y s →
    (t = 0 ∨ t = 1) ∧ (s = 0 ∨ s = 1)

omit [Fintype V] in
theorem clean_of_avoid {H : SimpleGraph V} {p : V → ℝ × ℝ} {arc : V → V → ℝ → ℝ × ℝ} {γ : ℝ → ℝ × ℝ} {u v : V}
    (he : EdgeData H p arc) (h0 : γ 0 = p u) (h1 : γ 1 = p v)
    (hav : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x y, x < y → H.Adj x y → ∀ s ∈ Set.Icc (0:ℝ) 1, γ t ≠ arc x y s) :
    Clean H arc γ := by
  intro x y hxy h t ht s hs e
  have ht' : t = 0 ∨ t = 1 := by
    rcases eq_or_lt_of_le ht.1 with h' | h'
    · exact Or.inl h'.symm
    rcases eq_or_lt_of_le ht.2 with h'' | h''
    · exact Or.inr h''
    exact absurd e (hav t ⟨h', h''⟩ x y hxy h s hs)
  refine ⟨ht', ?_⟩
  have hv : ∃ w, γ t = p w := by
    rcases ht' with rfl | rfl
    exacts [⟨u, h0⟩, ⟨v, h1⟩]
  obtain ⟨w, hw⟩ := hv
  rcases eq_or_lt_of_le hs.1 with h' | h'
  · exact Or.inl h'.symm
  rcases eq_or_lt_of_le hs.2 with h'' | h''
  · exact Or.inr h''
  exact absurd (e.symm.trans hw) ((he x y hxy h).2.2.2.2 s ⟨h', h''⟩ w)

omit [Fintype V] in
theorem ext_data {H N : SimpleGraph V} {p : V → ℝ × ℝ} {arc : V → V → ℝ → ℝ × ℝ} {γ : ℝ → ℝ × ℝ} {u v : V}
    (he : EdgeData H p arc) (hc : CrossData H arc)
    (hN : ∀ x y, x < y → N.Adj x y → ¬(x = u ∧ y = v) → H.Adj x y)
    (g1 : ContinuousOn γ (Set.Icc 0 1)) (g2 : Set.InjOn γ (Set.Icc 0 1)) (g3 : γ 0 = p u) (g4 : γ 1 = p v)
    (g5 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w, γ t ≠ p w) (g6 : Clean H arc γ)
    (A : V → V → ℝ → ℝ × ℝ) (hA : ∀ x y t, A x y t = if x = u ∧ y = v then γ t else arc x y t) :
    EdgeData N p A ∧ CrossData N A := by
  have A1 : A u v = γ := funext fun t => by rw [hA]; simp
  have A2 : ∀ x y, ¬(x = u ∧ y = v) → A x y = arc x y := by
    intro x y h
    funext t
    rw [hA, if_neg h]
  constructor
  · intro x y hxy h
    by_cases e : x = u ∧ y = v
    · obtain ⟨rfl, rfl⟩ := e
      rw [A1]; exact ⟨g1, g2, g3, g4, g5⟩
    · rw [A2 x y e]; exact he x y hxy (hN x y hxy h e)
  · intro a b x y hab hxy h1 h2 hne t ht s hs heq
    by_cases e1 : a = u ∧ b = v <;> by_cases e2 : x = u ∧ y = v
    · exact absurd (by rw [e1.1, e1.2, e2.1, e2.2]) hne
    · have h2' := hN x y hxy h2 e2
      rw [A2 x y e2, e1.1, e1.2, A1] at heq
      exact g6 x y hxy h2' t ht s hs heq
    · have h1' := hN a b hab h1 e1
      rw [A2 a b e1, e2.1, e2.2, A1] at heq
      exact (g6 a b hab h1' s hs t ht heq.symm).symm
    · rw [A2 a b e1, A2 x y e2] at heq
      exact hc a b x y hab hxy (hN a b hab h1 e1) (hN x y hxy h2 e2) hne t ht s hs heq

theorem ext {H N : SimpleGraph V} {p : V → ℝ × ℝ} {arc : V → V → ℝ → ℝ × ℝ} {γ : ℝ → ℝ × ℝ} {u v : V}
    (huv : u < v) (hp : Function.Injective p) (he : EdgeData H p arc) (hc : CrossData H arc) (hnot : ¬ H.Adj u v)
    (hN : ∀ x y, x < y → N.Adj x y → H.Adj x y ∨ (x = u ∧ y = v))
    (g1 : ContinuousOn γ (Set.Icc 0 1)) (g2 : Set.InjOn γ (Set.Icc 0 1)) (g3 : γ 0 = p u) (g4 : γ 1 = p v)
    (g5 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w, γ t ≠ p w) (g6 : Clean H arc γ) : HasPlanarDrawingOn N := by
  obtain ⟨a, b⟩ := ext_data (u := u) (v := v) (N := N) he hc (fun x y hxy h e => (hN x y hxy h).resolve_right e) g1 g2 g3 g4 g5 g6
    (fun x y t => if x = u ∧ y = v then γ t else arc x y t) (fun _ _ _ => rfl)
  exact ⟨p, _, hp, a, b⟩

/-- unoriented version -/
theorem ext_any {H N : SimpleGraph V} {p : V → ℝ × ℝ} {arc : V → V → ℝ → ℝ × ℝ} {γ : ℝ → ℝ × ℝ} {u v : V}
    (huv : u ≠ v) (hp : Function.Injective p) (he : EdgeData H p arc) (hc : CrossData H arc) (hnot : ¬ H.Adj u v)
    (hN : ∀ x y, N.Adj x y → H.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u))
    (g1 : ContinuousOn γ (Set.Icc 0 1)) (g2 : Set.InjOn γ (Set.Icc 0 1)) (g3 : γ 0 = p u) (g4 : γ 1 = p v)
    (g5 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w, γ t ≠ p w) (g6 : Clean H arc γ) : HasPlanarDrawingOn N := by
  rcases lt_or_gt_of_ne huv with h | h
  · refine ext h hp he hc hnot (fun x y hxy ha => ?_) g1 g2 g3 g4 g5 g6
    rcases hN x y ha with h1 | h1 | ⟨rfl, rfl⟩
    exacts [Or.inl h1, Or.inr h1, absurd hxy (lt_asymm h)]
  · have rv : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := rev_arc (id : ℝ → ℝ)
    refine ext (γ := fun t => γ (1-t)) h hp he hc (fun a => hnot a.symm) (fun x y hxy ha => ?_)
      (g1.comp (continuous_const.sub continuous_id).continuousOn rv) ?_ (by simpa using g4) (by simpa using g3)
      (fun t ht w => g5 (1-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ w) ?_
    · rcases hN x y ha with h1 | ⟨rfl, rfl⟩ | h1
      exacts [Or.inl h1, absurd hxy (lt_asymm h), Or.inr h1]
    · intro s hs t ht e
      have := g2 (rv hs) (rv ht) e
      linarith
    · intro x y hxy ha t ht s hs e
      have := g6 x y hxy ha (1-t) (rv ht) s hs e
      refine ⟨?_, this.2⟩
      rcases this.1 with h' | h'
      · right; linarith
      · left; linarith

/-- a finite maximal drawable supergraph -/
theorem maximal (K : SimpleGraph V) (hK : HasPlanarDrawingOn K) :
    ∃ L : SimpleGraph V, K ≤ L ∧ HasPlanarDrawingOn L ∧ ∀ M : SimpleGraph V, L ≤ M → HasPlanarDrawingOn M → M = L := by
  have hfin : ({M : SimpleGraph V | K ≤ M ∧ HasPlanarDrawingOn M}).Finite := Set.toFinite _
  obtain ⟨L, hL⟩ := hfin.exists_maximal ⟨K, le_rfl, hK⟩
  exact ⟨L, hL.1.1, hL.1.2, fun M h1 h2 => le_antisymm (hL.2 ⟨hL.1.1.trans h1, h2⟩ h1) h1⟩

/-- iterate a step that strictly enlarges disconnected drawable supergraphs -/
theorem iterate (K : SimpleGraph V) (hK : HasPlanarDrawingOn K)
    (step : ∀ G : SimpleGraph V, K ≤ G → HasPlanarDrawingOn G → ¬ G.Connected →
      ∃ G' : SimpleGraph V, G < G' ∧ HasPlanarDrawingOn G') :
    ∃ H : SimpleGraph V, K ≤ H ∧ H.Connected ∧ HasPlanarDrawingOn H := by
  obtain ⟨L, h1, h2, h3⟩ := maximal K hK
  refine ⟨L, h1, ?_, h2⟩
  by_contra h
  obtain ⟨G', hlt, hd⟩ := step L h1 h2 h
  exact hlt.ne (h3 G' hlt.le hd).symm

/-- edge bound from bounds on the connected components with at least three vertices -/
theorem edge_bound (M : SimpleGraph V) (hcard : 3 ≤ Fintype.card V)
    (hcomp : ∀ (s : Set V), 3 ≤ s.ncard → (M.induce s).Connected → (M.induce s).edgeSet.ncard + 6 ≤ 3 * s.ncard) :
    M.edgeSet.ncard + 6 ≤ 3 * Fintype.card V := by
  classical
  let cv : V → M.ConnectedComponent := M.connectedComponentMk
  let ce : Sym2 V → M.ConnectedComponent := fun e => cv e.out.1
  let n : M.ConnectedComponent → ℕ := fun c => (Finset.univ.filter (fun v => cv v = c)).card
  let m : M.ConnectedComponent → ℕ := fun c => (M.edgeFinset.filter (fun e => ce e = c)).card
  have hn : Fintype.card V = ∑ c, n c := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have hm : M.edgeSet.ncard = ∑ c, m c := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
    exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have hsupp : ∀ c : M.ConnectedComponent, c.supp.ncard = n c := by
    intro c
    show c.supp.ncard = (Finset.univ.filter (fun v => cv v = c)).card
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v; simp [cv]
  have hmind : ∀ c : M.ConnectedComponent, m c ≤ (M.induce c.supp).edgeSet.ncard := by
    intro c
    have : ((M.edgeFinset.filter (fun e => ce e = c) : Finset (Sym2 V)) : Set (Sym2 V)) ⊆
        Sym2.map (Subtype.val : c.supp → V) '' (M.induce c.supp).edgeSet := by
      intro e he
      rw [Finset.coe_filter] at he
      obtain ⟨he1, he2⟩ := he
      rw [mem_edgeFinset] at he1
      have hrep : s(e.out.1, e.out.2) = e := by
        have := Quot.out_eq e
        exact this
      have ha : M.Adj e.out.1 e.out.2 := by rwa [← hrep] at he1
      have m1 : e.out.1 ∈ c.supp := he2
      have m2 : e.out.2 ∈ c.supp := (c.mem_supp_congr_adj ha).1 m1
      refine ⟨s(⟨_, m1⟩, ⟨_, m2⟩), ha, ?_⟩
      rw [Sym2.map_mk]; exact hrep
    have h := Set.ncard_le_ncard this (Set.toFinite _)
    rw [Set.ncard_coe_finset] at h
    exact h.trans (Set.ncard_image_le (Set.toFinite _))
  have hbig : ∀ c : M.ConnectedComponent, 3 ≤ n c → m c + 6 ≤ 3 * n c := by
    intro c h
    have := hcomp c.supp (by rw [hsupp]; exact h) c.connected_toSimpleGraph
    rw [hsupp] at this
    have := hmind c
    omega
  have hsmall : ∀ c : M.ConnectedComponent, n c < 3 → 2 * m c ≤ n c := by
    intro c h
    have h1 : m c ≤ (n c).choose 2 := by
      refine (hmind c).trans ?_
      have : Fintype.card c.supp = n c := by
        rw [← hsupp, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      rw [← coe_edgeFinset, Set.ncard_coe_finset, ← this]
      exact card_edgeFinset_le_card_choose_two
    have : n c = 0 ∨ n c = 1 ∨ n c = 2 := by omega
    rcases this with h2 | h2 | h2 <;> rw [h2] at h1 ⊢ <;> simp [Nat.choose] at h1 ⊢ <;> omega
  have hall : ∀ c, m c ≤ 3 * n c := by
    intro c
    by_cases h : 3 ≤ n c
    · have := hbig c h; omega
    · have := hsmall c (by omega); omega
  rw [hm]
  by_cases hex : ∃ c, 3 ≤ n c
  · obtain ⟨c0, h0⟩ := hex
    have h1 := Finset.sum_erase_add Finset.univ m (Finset.mem_univ c0)
    have h2 := Finset.sum_erase_add Finset.univ n (Finset.mem_univ c0)
    have h3 : ∑ c ∈ Finset.univ.erase c0, m c ≤ 3 * ∑ c ∈ Finset.univ.erase c0, n c := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun c _ => hall c)
    have := hbig c0 h0
    omega
  · push Not at hex
    have h3 : 2 * ∑ c, m c ≤ ∑ c, n c := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun c _ => hsmall c (hex c))
    omega

end P2MPlanar

end P2MPlanarPrelude


open WilliamsonShmoys

set_option autoImplicit false
theorem _root_.solution
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hK : HasPlanarDrawingOn K)
    (hconn : K.Connected) :
    K.edgeSet.ncard <= Fintype.card V ∨
    ∃ S : Finset V,
      K.edgeSet.ncard <= (K.induce (↑S : Set V)).edgeSet.ncard + (Fintype.card V - S.card) ∧
      S.card <= Fintype.card V ∧
      3 <= S.card ∧
      (K.induce (↑S : Set V)).Connected ∧
      (∀ v : (↑S : Set V), 2 <= ((K.induce (↑S : Set V)).neighborSet v).ncard) ∧
      HasPlanarDrawingOn (K.induce (↑S : Set V))  := by
  classical
  by_cases hle : K.edgeSet.ncard ≤ Fintype.card V
  · exact Or.inl hle
  right
  let Good : Finset V → Prop := fun S => (K.induce (↑S : Set V)).Connected ∧
    K.edgeSet.ncard ≤ (K.induce (↑S : Set V)).edgeSet.ncard + (Fintype.card V - S.card)
  have huniv : Good Finset.univ := by
    have e : (↑(Finset.univ : Finset V) : Set V) = Set.univ := Finset.coe_univ
    refine ⟨?_, ?_⟩
    · rw [e]; exact (SimpleGraph.induceUnivIso K).connected_iff.2 hconn
    · have : (K.induce (↑(Finset.univ : Finset V) : Set V)).edgeSet.ncard = K.edgeSet.ncard := by
        rw [e, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
        exact Nat.card_congr (SimpleGraph.induceUnivIso K).mapEdgeSet
      omega
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image (Finset.univ.filter Good) Finset.card
    ⟨Finset.univ, by simpa using huniv⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hmin
  obtain ⟨hc, hineq⟩ := hS
  have hScard : S.card ≤ Fintype.card V := Finset.card_le_univ S
  have hfc : Fintype.card (↑S : Set V) = S.card := by simp
  have hne : Nonempty (↑S : Set V) := hc.nonempty
  have hpos : 0 < S.card := by
    rw [← hfc]; exact Fintype.card_pos
  have hchoose : (K.induce (↑S : Set V)).edgeSet.ncard ≤ S.card.choose 2 := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, ← hfc]
    exact SimpleGraph.card_edgeFinset_le_card_choose_two
  have h3 : 3 ≤ S.card := by
    by_contra h
    have : S.card = 1 ∨ S.card = 2 := by omega
    have c1 : Nat.choose 1 2 = 0 := rfl
    have c2 : Nat.choose 2 2 = 1 := rfl
    rcases this with h | h <;> rw [h] at hchoose <;> omega
  have hdeg : ∀ v : (↑S : Set V), 2 ≤ ((K.induce (↑S : Set V)).neighborSet v).ncard := by
    intro v
    by_contra hv
    have hnt : Nontrivial (↑S : Set V) := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    have hd : (K.induce (↑S : Set V)).degree v = ((K.induce (↑S : Set V)).neighborSet v).ncard := by
      rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    have hdpos : 0 < (K.induce (↑S : Set V)).degree v := hc.preconnected.degree_pos_of_nontrivial v
    have hd1 : (K.induce (↑S : Set V)).degree v = 1 := by omega
    have hc' := hc.induce_compl_singleton_of_degree_eq_one hd1
    set T := S.erase v.1 with hT
    have hTcard : T.card = S.card - 1 := Finset.card_erase_of_mem v.2
    have hmemT : ∀ x, x ∈ (↑T : Set V) ↔ x ≠ v.1 ∧ x ∈ S := by
      intro x; simp [hT, and_comm]
    let φ : ((K.induce (↑S : Set V)).induce ({v}ᶜ : Set (↑S : Set V))) ≃g K.induce (↑T : Set V) :=
      { toFun := fun x => ⟨x.1.1, (hmemT _).2 ⟨fun h => x.2 (Subtype.ext h), x.1.2⟩⟩
        invFun := fun y => ⟨⟨y.1, ((hmemT _).1 y.2).2⟩, fun h => ((hmemT _).1 y.2).1 (congrArg Subtype.val h)⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl
        map_rel_iff' := Iff.rfl }
    have hcT : (K.induce (↑T : Set V)).Connected := φ.connected_iff.1 hc'
    have hedges : (K.induce (↑S : Set V)).edgeSet.ncard ≤ (K.induce (↑T : Set V)).edgeSet.ncard + 1 := by
      have h1 := (K.induce (↑S : Set V)).card_edgeFinset_induce_compl_singleton v
      have h2 : ((K.induce (↑S : Set V)).induce ({v}ᶜ : Set (↑S : Set V))).edgeSet.ncard = (K.induce (↑T : Set V)).edgeSet.ncard := by
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
        exact Nat.card_congr φ.mapEdgeSet
      rw [← h2, ← SimpleGraph.coe_edgeFinset, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
      have h4 : (K.induce (↑S : Set V)).edgeFinset.card ≤
          ((K.induce (↑S : Set V)).induce ({v}ᶜ : Set (↑S : Set V))).edgeFinset.card + 1 := by
        rw [SimpleGraph.card_edgeFinset_induce_compl_singleton, SimpleGraph.card_edgeFinset_deleteIncidenceSet, hd1]
        omega
      convert h4 using 4
    have hGT : Good T := ⟨hcT, by omega⟩
    have := hmin T hGT
    omega
  exact ⟨S, by omega, hScard, h3, hc, hdeg, P2MPlanar.comap Subtype.val Subtype.val_injective (fun a b h => h) hK⟩

