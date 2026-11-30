-- Prove2me | solution 1 for SPGT.S58.outcome1_construct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:12:59.836134+00:00
-- url     : https://prove2.me/submissions/9a52a737-067f-476c-8e9d-3162401e20c1

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_83.hex_74.Def_SPGT_S58d
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
open StrongPerfectGraph.Main SPGT
namespace S58O
theorem threeConn_iso {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂]
    {J₁ : SimpleGraph W₁} {J₂ : SimpleGraph W₂} (f : J₁ ≃g J₂) (h : IsThreeConn J₁) :
    IsThreeConn J₂ := by
  refine ⟨by rw [← Fintype.card_congr f.toEquiv]; exact h.1, ?_⟩
  intro S hS
  let S₁ : Finset W₁ := S.map f.symm.toEquiv.toEmbedding
  have hS₁ : S₁.card ≤ 2 := by simp [S₁, hS]
  have hc := h.2 S₁ hS₁
  have hmem : ∀ v : W₁, v ∈ ((↑S₁ : Set W₁)ᶜ) ↔ f v ∈ ((↑S : Set W₂)ᶜ) := by
    intro v
    have : v ∈ S₁ ↔ f v ∈ S := by
      simp only [S₁, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨w, hw, rfl⟩; simpa using hw
      · intro h; exact ⟨f v, h, by simp⟩
    simp only [Set.mem_compl_iff, Finset.mem_coe]
    exact not_congr this
  let φ : (J₁.induce ((↑S₁ : Set W₁)ᶜ)) →g (J₂.induce ((↑S : Set W₂)ᶜ)) :=
    { toFun := fun v => ⟨f v.1, (hmem v.1).mp v.2⟩
      map_rel' := by
        intro a b hab
        simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply] at hab ⊢
        exact f.map_adj_iff.mpr hab }
  refine hc.map φ ?_
  rintro ⟨w, hw⟩
  refine ⟨⟨f.symm w, (hmem _).mpr (by simpa using hw)⟩, ?_⟩
  simp [φ]
theorem k4_iso {W₁ W₂ : Type*} {J₁ : SimpleGraph W₁} {J₂ : SimpleGraph W₂} (f : J₁ ≃g J₂) :
    IsK4Graph J₂ → IsK4Graph J₁ := by
  rintro ⟨g⟩; exact ⟨f.trans g⟩
theorem k33_iso {W₁ W₂ : Type*} {J₁ : SimpleGraph W₁} {J₂ : SimpleGraph W₂} (f : J₁ ≃g J₂) :
    IsK33Graph J₂ → IsK33Graph J₁ := by
  rintro ⟨g⟩; exact ⟨f.trans g⟩
theorem transport {W W' V : Type*} [Fintype W'] [DecidableEq W'] (J : SimpleGraph W)
    (G : SimpleGraph V) (J' : SimpleGraph W') (R' : W' → W' → List V)
    (hE : IsEnlargement J J') (hA : IsAppearance J' G R') (hN : ¬ IsDegenerateApp J' R') :
    EnlargementAppearsNondeg J G := by
  classical
  let e : W' ≃ Fin (Fintype.card W') := Fintype.equivFin W'
  let J'' : SimpleGraph (Fin (Fintype.card W')) := J'.map e.toEmbedding
  have hadj : ∀ a b, J''.Adj (e a) (e b) ↔ J'.Adj a b := by
    intro a b
    simp only [J'', SimpleGraph.map_adj, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨a', b', h, ha, hb⟩
      rw [e.injective ha, e.injective hb] at h; exact h
    · intro h; exact ⟨a, b, h, rfl, rfl⟩
  let iso : J' ≃g J'' := ⟨e, fun {a b} => hadj a b⟩
  let R'' : Fin (Fintype.card W') → Fin (Fintype.card W') → List V :=
    fun a b => R' (e.symm a) (e.symm b)
  have hR'' : ∀ a b, R'' (e a) (e b) = R' a b := by intro a b; simp [R'']
  have hadj' : ∀ a b, J''.Adj a b ↔ J'.Adj (e.symm a) (e.symm b) := by
    intro a b; rw [← hadj]; simp
  refine ⟨Fintype.card W', J'', R'', ?_, ?_, ?_⟩
  · 
    obtain ⟨h3, φ, T, hφ, hT, hdis, a, b, hab, hprop⟩ := hE
    refine ⟨threeConn_iso iso h3, fun w => e (φ w), fun u v => (T u v).map e,
      e.injective.comp hφ, ?_, ?_, ⟨e a, e b, (hadj a b).mpr hab, ?_⟩⟩
    · intro u v huv
      dsimp only
      obtain ⟨⟨hne, hnd, hch⟩, hh, hl, hrev, hint⟩ := hT u v huv
      refine ⟨⟨by simpa using hne, hnd.map e.injective, ?_⟩, ?_, ?_, ?_, ?_⟩
      · rw [List.isChain_map]
        exact hch.imp (fun x y hxy => (hadj x y).mpr hxy)
      · rw [List.head?_map, hh]; rfl
      · rw [List.getLast?_map, hl]; rfl
      · rw [hrev, List.map_reverse]
      · intro z hz
        rw [← List.map_tail, ← List.map_dropLast, List.mem_map] at hz
        obtain ⟨z', hz', rfl⟩ := hz
        rintro ⟨w, hw⟩
        exact hint z' hz' ⟨w, e.injective hw⟩
    · intro u v w x huv hwx hne z hz hz'
      dsimp only at hz hz'
      rw [← List.map_tail, ← List.map_dropLast, List.mem_map] at hz
      obtain ⟨z', hz', rfl⟩ := hz
      rw [List.mem_map] at hz'
      obtain ⟨z'', hz'', heq⟩ := hz'
      rw [e.injective heq] at hz''
      exact hdis u v w x huv hwx hne z' hz' hz''
    · intro u v huv t ht
      dsimp only at ht ⊢
      simp only [List.length_map] at ht
      have := hprop u v huv t ht
      simp only [List.getElem?_map, Option.map_eq_some_iff] at *
      rintro (⟨⟨x, hx, hxa⟩, ⟨y, hy, hyb⟩⟩ | ⟨⟨x, hx, hxa⟩, ⟨y, hy, hyb⟩⟩)
      · rw [e.injective hxa] at hx; rw [e.injective hyb] at hy
        exact this (Or.inl ⟨hx, hy⟩)
      · rw [e.injective hxa] at hx; rw [e.injective hyb] at hy
        exact this (Or.inr ⟨hx, hy⟩)
  · 
    obtain ⟨h1, h2, h3, h4, col, hcol⟩ := hA
    refine ⟨?_, ?_, ?_, ?_, ⟨fun a => col (e.symm a), ?_⟩⟩
    · intro u v huv
      rw [hadj'] at huv
      exact h1 _ _ huv
    · intro u v w x huv hwx hne
      rw [hadj'] at huv hwx
      refine h2 _ _ _ _ huv hwx ?_
      intro h; apply hne
      have := congrArg (Sym2.map e) h
      simpa using this
    · intro u v w x huv hwx a b c d
      rw [hadj'] at huv hwx
      exact h3 _ _ _ _ huv hwx (fun h => a (e.symm.injective h)) (fun h => b (e.symm.injective h))
        (fun h => c (e.symm.injective h)) (fun h => d (e.symm.injective h))
    · intro u v w huv huw hvw
      rw [hadj'] at huv huw
      exact h4 _ _ _ huv huw (fun h => hvw (e.symm.injective h))
    · intro u v huv
      rw [hadj'] at huv
      exact hcol _ _ huv
  · 
    intro hD
    apply hN
    rcases hD with ⟨hK, a, b, c, d, hab, hac, had, hbc, hbd, hcd, l1, l2, l3, l4⟩ | ⟨hK, hK33, hl⟩
    · left
      refine ⟨k4_iso iso hK, e.symm a, e.symm b, e.symm c, e.symm d, ?_, ?_, ?_, ?_, ?_, ?_,
        l1, l2, l3, l4⟩ <;> simpa
    · right
      refine ⟨fun h => hK (k4_iso iso.symm h), k33_iso iso hK33, ?_⟩
      · intro u v huv
        have := hl (e u) (e v) ((hadj u v).mpr huv)
        rwa [hR''] at this
end S58O
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT
namespace S58O
section general
variable {V : Type*}
theorem ip_reverse {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p) :
    IsInducedPath G p.reverse := by
  obtain ⟨hne, hnd, hA⟩ := hp
  refine ⟨by simpa using hne, List.nodup_reverse.mpr hnd, ?_⟩
  intro i j
  have hi := i.2
  have hj := j.2
  simp only [List.length_reverse] at hi hj
  simp only [List.get_eq_getElem, List.getElem_reverse]
  have := hA ⟨p.length - 1 - i, by omega⟩ ⟨p.length - 1 - j, by omega⟩
  simp only [List.get_eq_getElem] at this
  rw [this]
  omega
theorem ip_drop {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p) {t : ℕ}
    (ht : t < p.length) : IsInducedPath G (p.drop t) := by
  obtain ⟨hne, hnd, hA⟩ := hp
  refine ⟨?_, hnd.sublist (List.drop_sublist _ _), ?_⟩
  · intro h
    have := congrArg List.length h
    simp at this
    omega
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_drop] at hi hj
    simp only [List.get_eq_getElem, List.getElem_drop]
    have := hA ⟨t + i, by omega⟩ ⟨t + j, by omega⟩
    simp only [List.get_eq_getElem] at this
    rw [this]
    omega
theorem ip_take {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p) {t : ℕ}
    (ht : 0 < t) : IsInducedPath G (p.take t) := by
  obtain ⟨hne, hnd, hA⟩ := hp
  have hpos : 0 < p.length := List.length_pos_iff.mpr hne
  refine ⟨?_, hnd.sublist (List.take_sublist _ _), ?_⟩
  · rw [Ne, List.take_eq_nil_iff]
    rintro (h | h)
    · omega
    · exact hne h
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_take] at hi hj
    simp only [List.get_eq_getElem, List.getElem_take]
    exact hA ⟨i, by omega⟩ ⟨j, by omega⟩
theorem ip_take_drop_adj {G : SimpleGraph V} {r : List V} (hr : IsInducedPath G r) {m : ℕ}
    (hm : 0 < m) (hm' : m < r.length) {y y' : V} (hy : y ∈ r.take m) (hy' : y' ∈ r.drop m) :
    G.Adj y y' ↔ (y = r[m - 1]'(by omega) ∧ y' = r[m]'hm') := by
  obtain ⟨hne, hnd, hA⟩ := hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy'
  simp only [List.length_take, List.length_drop] at hi hj
  simp only [List.getElem_take, List.getElem_drop]
  have := hA ⟨i, by omega⟩ ⟨m + j, by omega⟩
  simp only [List.get_eq_getElem] at this
  rw [this]
  constructor
  · intro h
    have h1 : i = m - 1 := by omega
    have h2 : j = 0 := by omega
    subst h1 h2
    exact ⟨rfl, by simp⟩
  · rintro ⟨h1, h2⟩
    have e1 := (hnd.getElem_inj_iff).mp h1
    have e2 := (hnd.getElem_inj_iff).mp h2
    omega
end general
section defs
variable {W V : Type*}
def mid (t : W ⊕ (W × W × ℕ)) (d : W) : W × W × ℕ := Sum.elim (fun _ => (d, d, 0)) id t
def node (t : W ⊕ (W × W × ℕ)) : W := Sum.elim id (fun x => x.1) t
abbrev NN (c : Bool → W ⊕ (W × W × ℕ)) := {b : Bool // (c b).isRight = true}
def uu (c : Bool → W ⊕ (W × W × ℕ)) (i : NN c) : W := node (c i.1)
def vv (c : Bool → W ⊕ (W × W × ℕ)) (i : NN c) : W := (mid (c i.1) (node (c i.1))).2.1
def kk (c : Bool → W ⊕ (W × W × ℕ)) (i : NN c) : ℕ := (mid (c i.1) (node (c i.1))).2.2
theorem c_eq (c : Bool → W ⊕ (W × W × ℕ)) (i : NN c) :
    c i.1 = Sum.inr (uu c i, vv c i, kk c i) := by
  obtain ⟨b, hb⟩ := i
  simp only [uu, vv, kk]
  rcases h : c b with w | ⟨x, y, z⟩
  · rw [h] at hb; simp at hb
  · simp [mid, node]
def sp (c : Bool → W ⊕ (W × W × ℕ)) (i : Bool) : W ⊕ NN c :=
  if h : (c i).isRight = true then Sum.inr ⟨i, h⟩ else Sum.inl (node (c i))
theorem sp_inl (c : Bool → W ⊕ (W × W × ℕ)) (i : Bool) (w : W) (h : c i = Sum.inl w) :
    sp c i = Sum.inl w := by
  simp [sp, h, node]
theorem sp_inr (c : Bool → W ⊕ (W × W × ℕ)) (i : NN c) : sp c i.1 = Sum.inr i := by
  simp [sp, i.2]
def sub (c : Bool → W ⊕ (W × W × ℕ)) (a b : W) : Prop := ∃ i : NN c, s(uu c i, vv c i) = s(a, b)
def baseAdj (J : SimpleGraph W) (c : Bool → W ⊕ (W × W × ℕ)) : W ⊕ NN c → W ⊕ NN c → Prop
  | Sum.inl a, Sum.inl b => J.Adj a b ∧ ¬ sub c a b
  | Sum.inl a, Sum.inr i => a = uu c i ∨ a = vv c i
  | Sum.inr i, Sum.inl a => a = uu c i ∨ a = vv c i
  | Sum.inr _, Sum.inr _ => False
theorem baseAdj_symm (J : SimpleGraph W) (c : Bool → W ⊕ (W × W × ℕ)) (z z' : W ⊕ NN c) :
    baseAdj J c z z' → baseAdj J c z' z := by
  rcases z with a | i <;> rcases z' with b | j <;> simp only [baseAdj]
  · rintro ⟨h1, h2⟩
    refine ⟨h1.symm, fun ⟨i, hi⟩ => h2 ⟨i, hi.trans Sym2.eq_swap⟩⟩
  all_goals (intro h; exact h)
def J' (J : SimpleGraph W) (c : Bool → W ⊕ (W × W × ℕ)) : SimpleGraph (W ⊕ NN c) where
  Adj z z' := z ≠ z' ∧ (baseAdj J c z z' ∨ s(z, z') = s(sp c true, sp c false))
  symm := ⟨fun z z' ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun h => Or.inl (baseAdj_symm J c z z' h))
    (fun h => Or.inr (Sym2.eq_swap.trans h))⟩⟩
  loopless := ⟨fun z h => h.1 rfl⟩
def piece [DecidableEq W] (R : W → W → List V) (c : Bool → W ⊕ (W × W × ℕ)) (i : NN c) (a : W) : List V :=
  if a = uu c i then (R (uu c i) (vv c i)).take (kk c i + 1)
  else ((R (uu c i) (vv c i)).drop (kk c i + 1)).reverse
def baseR [DecidableEq W] (R : W → W → List V) (c : Bool → W ⊕ (W × W × ℕ)) : W ⊕ NN c → W ⊕ NN c → List V
  | Sum.inl a, Sum.inl b => R a b
  | Sum.inl a, Sum.inr i => piece R c i a
  | Sum.inr i, Sum.inl a => (piece R c i a).reverse
  | Sum.inr _, Sum.inr _ => []
def RR [DecidableEq W] (R : W → W → List V) (c : Bool → W ⊕ (W × W × ℕ)) (P : List V)
    (z z' : W ⊕ NN c) : List V :=
  if z = sp c true ∧ z' = sp c false then P
  else if z = sp c false ∧ z' = sp c true then P.reverse else baseR R c z z'
end defs
structure Hyp {W V : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph V) (J : SimpleGraph W)
    (R : W → W → List V) (P : List V) (c : Bool → W ⊕ (W × W × ℕ)) (p : Bool → V) : Prop where
  hJ : IsThreeConn J
  hR : IsAppearance J G R
  hP : IsInducedPath G P
  hPd : ∀ z ∈ P, z ∉ appVerts J R
  hh : P.head? = some (p true)
  hl : P.getLast? = some (p false)
  hc : ∀ i, IsHVertex J R (c i)
  hnb : ∀ a b, J.Adj a b → HOnBranch (c true) a b → HOnBranch (c false) a b → False
  hd : ∀ i, ∀ x ∈ HDelta J R (c i), G.Adj (p i) x
  hoth : ∀ z ∈ P, ∀ x ∈ appVerts J R, G.Adj z x → ∃ i, z = p i ∧ x ∈ HDelta J R (c i)
section facts
variable {W V : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph V} {J : SimpleGraph W}
  {R : W → W → List V} {P : List V} {c : Bool → W ⊕ (W × W × ℕ)} {p : Bool → V}
theorem deg3 (hJ : IsThreeConn J) (w : W) :
    ∃ v₁ v₂ v₃, J.Adj w v₁ ∧ J.Adj w v₂ ∧ J.Adj w v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ := by
  classical
  by_contra hcon
  push Not at hcon
  let T : Finset W := Finset.univ.filter (fun v => J.Adj w v)
  have hT : T.card ≤ 2 := by
    by_contra hT
    push Not at hT
    obtain ⟨v₁, h1, v₂, h2, v₃, h3, h12, h13, h23⟩ := Finset.two_lt_card.mp hT
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 h3
    exact h23 (hcon v₁ v₂ v₃ h1 h2 h3 h12 h13)
  have hc := hJ.2 T hT
  have hwT : w ∉ T := by simp [T]
  obtain ⟨z, hz⟩ : ∃ z, z ∉ T ∧ z ≠ w := by
    by_contra hz
    push Not at hz
    have : (Finset.univ : Finset W) ⊆ insert w T := by
      intro z _
      by_cases h : z ∈ T
      · exact Finset.mem_insert_of_mem h
      · rw [hz z h]; exact Finset.mem_insert_self _ _
    have := Finset.card_le_card this
    have h2 := Finset.card_insert_le w T
    have h4 := hJ.1
    simp only [Finset.card_univ] at this
    omega
  obtain ⟨p⟩ := hc.preconnected ⟨w, by simpa using hwT⟩ ⟨z, by simpa using hz.1⟩
  cases p with
  | nil => exact hz.2 rfl
  | @cons _ x _ h _ =>
    rw [SimpleGraph.comap_adj] at h
    have hx := x.2
    simp only [Function.Embedding.subtype_apply] at h
    exact hx (by simp [T, h])
theorem nbr2 (hJ : IsThreeConn J) (w a b : W) : ∃ t, J.Adj w t ∧ t ≠ a ∧ t ≠ b := by
  obtain ⟨v₁, v₂, v₃, h1, h2, h3, h12, h13, h23⟩ := deg3 hJ w
  by_cases e1 : v₁ = a ∨ v₁ = b
  · by_cases e2 : v₂ = a ∨ v₂ = b
    · refine ⟨v₃, h3, ?_, ?_⟩ <;> rintro rfl <;> rcases e1 with rfl | rfl <;>
        rcases e2 with rfl | rfl <;> simp_all
    · push Not at e2; exact ⟨v₂, h2, e2.1, e2.2⟩
  · push Not at e1; exact ⟨v₁, h1, e1.1, e1.2⟩
theorem same_edge (hR : IsAppearance J G R) {u v w x : W} (huv : J.Adj u v) (hwx : J.Adj w x)
    {z : V} (h1 : z ∈ R u v) (h2 : z ∈ R w x) : s(u, v) = s(w, x) := by
  by_contra h
  exact hR.2.1 u v w x huv hwx h z h1 h2
theorem bool_two {b1 b2 : Bool} (h : b1 ≠ b2) (b : Bool) : b = b1 ∨ b = b2 := by
  cases b <;> cases b1 <;> cases b2 <;> simp_all
theorem honb_mid (i : NN c) (a b : W) : HOnBranch (c i.1) a b ↔ s(uu c i, vv c i) = s(a, b) := by
  rw [c_eq c i]; rfl
theorem honb_node {b : Bool} {w : W} (h : c b = Sum.inl w) (a a' : W) :
    HOnBranch (c b) a a' ↔ (w = a ∨ w = a') := by
  rw [h]; rfl
theorem cases_c (b : Bool) :
    (c b = Sum.inl (node (c b)) ∧ sp c b = Sum.inl (node (c b))) ∨ ∃ i : NN c, i.1 = b := by
  rcases h : c b with w | x
  · left; simp [node, sp, h]
  · right; exact ⟨⟨b, by simp [h]⟩, rfl⟩
theorem F1 (H : Hyp G J R P c p) (i : NN c) :
    J.Adj (uu c i) (vv c i) ∧ kk c i + 1 < (R (uu c i) (vv c i)).length := by
  have := H.hc i.1
  rw [c_eq c i] at this
  exact this
theorem F4 (H : Hyp G J R P c p) {i j : NN c} (h : s(uu c i, vv c i) = s(uu c j, vv c j)) :
    i = j := by
  by_contra hne
  have hne' : i.1 ≠ j.1 := fun e => hne (Subtype.ext e)
  have key : ∀ b, HOnBranch (c b) (uu c i) (vv c i) := by
    intro b
    rcases bool_two hne' b with rfl | rfl
    · exact (honb_mid i _ _).2 rfl
    · exact (honb_mid j _ _).2 h.symm
  exact H.hnb _ _ (F1 H i).1 (key true) (key false)
theorem F5 (H : Hyp G J R P c p) {b : Bool} {w : W} (hw : c b = Sum.inl w) (i : NN c) :
    w ≠ uu c i ∧ w ≠ vv c i := by
  have hib : i.1 ≠ b := by
    intro e; have := i.2; rw [e, hw] at this; simp at this
  have key : (w = uu c i ∨ w = vv c i) → ∀ b', HOnBranch (c b') (uu c i) (vv c i) := by
    intro hwo b'
    rcases bool_two hib b' with rfl | rfl
    · exact (honb_mid i _ _).2 rfl
    · exact (honb_node hw _ _).2 hwo
  constructor
  · intro e; exact H.hnb _ _ (F1 H i).1 (key (Or.inl e) true) (key (Or.inl e) false)
  · intro e; exact H.hnb _ _ (F1 H i).1 (key (Or.inr e) true) (key (Or.inr e) false)
theorem F6 (H : Hyp G J R P c p) {w1 w2 : W} (h1 : c true = Sum.inl w1)
    (h2 : c false = Sum.inl w2) : w1 ≠ w2 ∧ ¬ J.Adj w1 w2 := by
  constructor
  · rintro rfl
    obtain ⟨t, -, -, ht, -, -, -, -, -⟩ := deg3 H.hJ w1
    exact H.hnb w1 t ht ((honb_node h1 _ _).2 (Or.inl rfl)) ((honb_node h2 _ _).2 (Or.inl rfl))
  · intro hadj
    exact H.hnb w1 w2 hadj ((honb_node h1 _ _).2 (Or.inl rfl)) ((honb_node h2 _ _).2 (Or.inr rfl))
def hv (c : Bool → W ⊕ (W × W × ℕ)) : W ⊕ NN c → W ⊕ (W × W × ℕ)
  | Sum.inl w => Sum.inl w
  | Sum.inr i => c i.1
theorem hv_sp (b : Bool) : hv c (sp c b) = c b := by
  rcases cases_c (c := c) b with ⟨h1, h2⟩ | ⟨i, rfl⟩
  · rw [h2]; exact h1.symm
  · rw [sp_inr]; rfl
theorem onb_exists (H : Hyp G J R P c p) (b : Bool) : ∃ a a', J.Adj a a' ∧ HOnBranch (c b) a a' := by
  have hc := H.hc b
  rcases h : c b with w | ⟨u, v, k⟩
  · obtain ⟨t, -, -, ht, -, -, -, -, -⟩ := deg3 H.hJ w
    exact ⟨w, t, ht, Or.inl rfl⟩
  · rw [h] at hc
    exact ⟨u, v, hc.1, rfl⟩
theorem c_ne (H : Hyp G J R P c p) : c true ≠ c false := by
  intro e
  obtain ⟨a, a', h, h1⟩ := onb_exists H true
  exact H.hnb a a' h h1 (e ▸ h1)
theorem F7 (H : Hyp G J R P c p) : sp c true ≠ sp c false := by
  intro e; have := congrArg (hv c) e; rw [hv_sp, hv_sp] at this; exact c_ne H this
theorem new_not_base (H : Hyp G J R P c p) : ¬ baseAdj J c (sp c true) (sp c false) := by
  rcases cases_c (c := c) true with ⟨h1, e1⟩ | ⟨i, hi⟩ <;>
    rcases cases_c (c := c) false with ⟨h2, e2⟩ | ⟨j, hj⟩
  · rw [e1, e2]; exact fun h => (F6 H h1 h2).2 h.1
  · rw [e1, ← hj, sp_inr]; simp only [baseAdj]; rintro (h | h)
    · exact (F5 H h1 j).1 h
    · exact (F5 H h1 j).2 h
  · rw [e2, ← hi, sp_inr]; simp only [baseAdj]; rintro (h | h)
    · exact (F5 H h2 i).1 h
    · exact (F5 H h2 i).2 h
  · rw [← hi, ← hj, sp_inr, sp_inr]; simp only [baseAdj]; exact id
theorem new_not_base' (H : Hyp G J R P c p) : ¬ baseAdj J c (sp c false) (sp c true) :=
  fun h => new_not_base H (baseAdj_symm _ _ _ _ h)
theorem baseAdj_ne {z z' : W ⊕ NN c} (h : baseAdj J c z z') : z ≠ z' := by
  rintro rfl
  rcases z with a | i
  · exact h.1.ne rfl
  · exact h
theorem new_iff {z z' : W ⊕ NN c} : s(z, z') = s(sp c true, sp c false) ↔
    (z = sp c true ∧ z' = sp c false) ∨ (z = sp c false ∧ z' = sp c true) := Sym2.eq_iff
theorem base_not_new (H : Hyp G J R P c p) {z z' : W ⊕ NN c} (h : baseAdj J c z z') :
    s(z, z') ≠ s(sp c true, sp c false) := by
  intro e
  rcases new_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact new_not_base H h
  · exact new_not_base' H h
theorem adj_iff (H : Hyp G J R P c p) {z z' : W ⊕ NN c} :
    (J' J c).Adj z z' ↔ baseAdj J c z z' ∨ s(z, z') = s(sp c true, sp c false) := by
  constructor
  · rintro ⟨-, h⟩; exact h
  · rintro (h | h)
    · exact ⟨baseAdj_ne h, Or.inl h⟩
    · refine ⟨?_, Or.inr h⟩
      rintro rfl
      rcases new_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact F7 H (h1.symm.trans h2)
      · exact F7 H (h2.symm.trans h1)
theorem RR_base (H : Hyp G J R P c p) {z z' : W ⊕ NN c} (h : baseAdj J c z z') :
    RR R c P z z' = baseR R c z z' := by
  unfold RR
  rw [if_neg, if_neg]
  · rintro ⟨rfl, rfl⟩; exact new_not_base' H h
  · rintro ⟨rfl, rfl⟩; exact new_not_base H h
theorem RR_tf : RR R c P (sp c true) (sp c false) = P := by simp [RR]
theorem RR_ft (H : Hyp G J R P c p) : RR R c P (sp c false) (sp c true) = P.reverse := by
  unfold RR
  rw [if_neg, if_pos ⟨rfl, rfl⟩]
  rintro ⟨h, -⟩; exact F7 H h.symm
theorem nodupR (H : Hyp G J R P c p) {a b : W} (h : J.Adj a b) : (R a b).Nodup :=
  (H.hR.1 a b h).1.2.1
theorem neR (H : Hyp G J R P c p) {a b : W} (h : J.Adj a b) : R a b ≠ [] :=
  (H.hR.1 a b h).1.1
theorem revR (H : Hyp G J R P c p) {a b : W} (h : J.Adj a b) : R b a = (R a b).reverse :=
  (H.hR.1 a b h).2
theorem memR_swap (H : Hyp G J R P c p) {a b : W} (h : J.Adj a b) {y : V} :
    y ∈ R b a ↔ y ∈ R a b := by
  rw [revR H h, List.mem_reverse]
theorem piece_uu (i : NN c) : piece R c i (uu c i) = (R (uu c i) (vv c i)).take (kk c i + 1) := by
  simp [piece]
theorem piece_vv (H : Hyp G J R P c p) (i : NN c) :
    piece R c i (vv c i) = ((R (uu c i) (vv c i)).drop (kk c i + 1)).reverse := by
  simp [piece, (F1 H i).1.ne.symm]
theorem mem_piece {i : NN c} {a : W} {y : V} (h : y ∈ piece R c i a) :
    y ∈ R (uu c i) (vv c i) := by
  unfold piece at h; split_ifs at h
  · exact List.mem_of_mem_take h
  · exact List.mem_of_mem_drop (List.mem_reverse.mp h)
theorem take_drop_disj {l : List V} (hl : l.Nodup) (m : ℕ) {y : V} (h1 : y ∈ l.take m)
    (h2 : y ∈ l.drop m) : False := by
  have := List.take_append_drop m l
  rw [← this, List.nodup_append] at hl
  exact hl.2.2 y h1 y h2 rfl
theorem head_mem_take {l : List V} {y : V} (h : l.head? = some y) {m : ℕ} (hm : 0 < m) :
    y ∈ l.take m := by
  apply List.mem_of_mem_head?
  rw [List.head?_take, if_neg (by omega), h]; rfl
theorem last_mem_drop {l : List V} {y : V} (h : l.getLast? = some y) {m : ℕ} (hm : m < l.length) :
    y ∈ l.drop m := by
  apply List.mem_of_getLast?
  rw [List.getLast?_drop, if_neg (by omega), h]
theorem norm {z z' : W ⊕ NN c} (h : baseAdj J c z z') : ∃ a z'', baseAdj J c (Sum.inl a) z'' ∧
    s(z, z') = s(Sum.inl a, z'') ∧ ∀ y, y ∈ baseR R c z z' ↔ y ∈ baseR R c (Sum.inl a) z'' := by
  rcases z with a | i
  · exact ⟨a, z', h, rfl, fun _ => Iff.rfl⟩
  · rcases z' with a | j
    · exact ⟨a, Sum.inr i, baseAdj_symm _ _ _ _ h, Sym2.eq_swap, fun y => by simp [baseR]⟩
    · exact h.elim
def tOf (c : Bool → W ⊕ (W × W × ℕ)) (a : W) : W ⊕ NN c → W
  | Sum.inl b => b
  | Sum.inr i => if a = uu c i then vv c i else uu c i
theorem tOf_inr {a : W} {i : NN c} (h : a = uu c i ∨ a = vv c i) :
    s(uu c i, vv c i) = s(a, tOf c a (Sum.inr i)) := by
  simp only [tOf]
  split_ifs with h1
  · rw [h1]
  · rcases h with h | h
    · exact absurd h h1
    · rw [h]; exact Sym2.eq_swap
theorem at_inl (H : Hyp G J R P c p) {a : W} {z : W ⊕ NN c} (h : baseAdj J c (Sum.inl a) z) :
    J.Adj a (tOf c a z) ∧ (∀ y ∈ baseR R c (Sum.inl a) z, y ∈ R a (tOf c a z)) ∧
    (baseR R c (Sum.inl a) z).head? = (R a (tOf c a z)).head? ∧ baseR R c (Sum.inl a) z ≠ [] := by
  rcases z with b | i
  · exact ⟨h.1, fun y hy => hy, rfl, neR H h.1⟩
  · have hi := F1 H i
    simp only [baseAdj] at h
    rcases h with rfl | rfl
    · have et : tOf c (uu c i) (Sum.inr i) = vv c i := by simp [tOf]
      rw [et]
      simp only [baseR, piece_uu]
      refine ⟨hi.1, fun y hy => List.mem_of_mem_take hy, ?_, ?_⟩
      · rw [List.head?_take, if_neg (by omega)]
      · intro e; rw [List.take_eq_nil_iff] at e
        rcases e with e | e
        · omega
        · exact neR H hi.1 e
    · have hne : vv c i ≠ uu c i := hi.1.ne.symm
      simp only [tOf, if_neg hne, baseR, piece_vv H]
      refine ⟨hi.1.symm, fun y hy => ?_, ?_, ?_⟩
      · rw [memR_swap H hi.1]; exact List.mem_of_mem_drop (List.mem_reverse.mp hy)
      · rw [revR H hi.1, List.head?_reverse, List.head?_reverse, List.getLast?_drop,
          if_neg (by omega)]
      · intro e
        rw [List.reverse_eq_nil_iff, List.drop_eq_nil_iff] at e
        omega
theorem at_inl_inj (H : Hyp G J R P c p) {a : W} {z1 z2 : W ⊕ NN c}
    (h1 : baseAdj J c (Sum.inl a) z1) (h2 : baseAdj J c (Sum.inl a) z2)
    (ht : tOf c a z1 = tOf c a z2) : z1 = z2 := by
  rcases z1 with b1 | i <;> rcases z2 with b2 | j
  · simp only [tOf] at ht; rw [ht]
  · exfalso; exact h1.2 ⟨j, (tOf_inr h2).trans (by rw [← ht]; rfl)⟩
  · exfalso; exact h2.2 ⟨i, (tOf_inr h1).trans (by rw [ht]; rfl)⟩
  · congr 1
    exact F4 H ((tOf_inr h1).trans (ht ▸ (tOf_inr h2).symm))
theorem head_end (H : Hyp G J R P c p) {z z' : W ⊕ NN c} (h : baseAdj J c z z') {w t : W}
    (hwt : J.Adj w t) {y : V} (hy : (R w t).head? = some y) (hm : y ∈ baseR R c z z') :
    z = Sum.inl w ∨ z' = Sum.inl w := by
  obtain ⟨a, z'', h', hs, hmem⟩ := norm (R := R) h
  rw [hmem] at hm
  suffices hh : Sum.inl a = (Sum.inl w : W ⊕ NN c) ∨ z'' = Sum.inl w by
    rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> tauto
  obtain ⟨hadj, hsub, -, -⟩ := at_inl H h'
  have hyw : y ∈ R w t := List.mem_of_mem_head? hy
  have he := same_edge H.hR hwt hadj hyw (hsub y hm)
  rcases Sym2.eq_iff.mp he with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · left; rw [e1]
  · right
    rcases z'' with b | i
    · simp only [tOf] at e1; rw [e1]
    · exfalso
      have hi := F1 H i
      have hnd := nodupR H hi.1
      simp only [baseAdj] at h'
      subst e2
      rcases h' with ha | ha
      · simp only [tOf, if_pos ha] at e1
        subst e1
        rw [ha, revR H hi.1, List.head?_reverse] at hy
        simp only [baseR, ha, piece_uu] at hm
        exact take_drop_disj hnd _ hm (last_mem_drop hy hi.2)
      · have hne : vv c i ≠ uu c i := hi.1.ne.symm
        rw [ha] at e1
        simp only [tOf, if_neg hne] at e1
        subst e1
        simp only [baseR, ha, piece_vv H, List.mem_reverse] at hm
        rw [ha] at hy
        exact take_drop_disj hnd (kk c i + 1) (head_mem_take hy (Nat.succ_pos _)) hm
theorem mid_end (H : Hyp G J R P c p) {z z' : W ⊕ NN c} (h : baseAdj J c z z') (j : NN c) {y : V}
    (hy : y ∈ R (uu c j) (vv c j)) (hm : y ∈ baseR R c z z') : z = Sum.inr j ∨ z' = Sum.inr j := by
  obtain ⟨a, z'', h', hs, hmem⟩ := norm (R := R) h
  rw [hmem] at hm
  suffices hh : z'' = Sum.inr j by
    rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> tauto
  obtain ⟨hadj, hsub, -, -⟩ := at_inl H h'
  have he := same_edge H.hR (F1 H j).1 hadj hy (hsub y hm)
  rcases z'' with b | i
  · exact absurd ⟨j, he⟩ h'.2
  · rw [F4 H (he.trans (tOf_inr h').symm).symm]
theorem delta_end (H : Hyp G J R P c p) {z z' : W ⊕ NN c} (h : baseAdj J c z z') (b : Bool)
    {x : V} (hx : x ∈ HDelta J R (c b)) (hm : x ∈ baseR R c z z') : z = sp c b ∨ z' = sp c b := by
  rcases cases_c (c := c) b with ⟨h1, h2⟩ | ⟨i, rfl⟩
  · rw [h2]
    rw [h1] at hx
    obtain ⟨u, hu, hx⟩ := hx
    exact head_end H h hu hx hm
  · rw [sp_inr]
    rw [c_eq c i] at hx
    simp only [HDelta, Set.mem_setOf_eq] at hx
    have hy : x ∈ R (uu c i) (vv c i) := by
      rcases hx with hx | hx <;> exact List.mem_of_getElem? hx
    exact mid_end H h i hy hm
end facts
end S58O
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT SPGT.S58
namespace S58O
section appear
variable {W V : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph V} {J : SimpleGraph W}
  {R : W → W → List V} {P : List V} {c : Bool → W ⊕ (W × W × ℕ)} {p : Bool → V}
theorem ip_piece (H : Hyp G J R P c p) (i : NN c) {a : W} (ha : a = uu c i ∨ a = vv c i) :
    IsInducedPath G (piece R c i a) := by
  have hi := F1 H i
  have hip := (H.hR.1 _ _ hi.1).1
  rcases ha with rfl | rfl
  · rw [piece_uu]; exact ip_take hip (Nat.succ_pos _)
  · rw [piece_vv H]; exact ip_reverse (ip_drop hip hi.2)
theorem ip_base (H : Hyp G J R P c p) {z z' : W ⊕ NN c} (h : baseAdj J c z z') :
    IsInducedPath G (baseR R c z z') ∧ baseR R c z' z = (baseR R c z z').reverse := by
  rcases z with a | i <;> rcases z' with b | j
  · exact H.hR.1 a b h.1
  · exact ⟨ip_piece H j h, rfl⟩
  · exact ⟨ip_reverse (ip_piece H i h), by simp [baseR]⟩
  · exact h.elim
theorem base_app (H : Hyp G J R P c p) {z z' : W ⊕ NN c} (h : baseAdj J c z z') {y : V}
    (hy : y ∈ baseR R c z z') : y ∈ appVerts J R := by
  obtain ⟨a, z'', h', -, hmem⟩ := norm (R := R) h
  obtain ⟨hadj, hsub, -, -⟩ := at_inl H h'
  exact ⟨a, _, hadj, hsub y ((hmem y).1 hy)⟩
theorem getElem_mem_take {l : List V} {k : ℕ} {y : V} (h : l[k]? = some y) :
    y ∈ l.take (k + 1) := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.mem_iff_getElem]
  exact ⟨k, by simp; omega, by simp⟩
theorem getElem_mem_drop {l : List V} {k : ℕ} {y : V} (h : l[k]? = some y) : y ∈ l.drop k := by
  apply List.mem_of_mem_head?
  rw [List.head?_drop, h]; rfl
theorem delta_head (H : Hyp G J R P c p) {z z1 : W ⊕ NN c} (h : baseAdj J c z z1) {y : V}
    (hy : y ∈ baseR R c z z1) : y ∈ HDelta J R (hv c z) ↔ (baseR R c z z1).head? = some y := by
  rcases z with w | i
  · obtain ⟨hadj, hsub, hhead, -⟩ := at_inl H h
    change y ∈ appN J R w ↔ _
    rw [hhead]
    constructor
    · rintro ⟨u, hu, hh⟩
      have he := same_edge H.hR hu hadj (List.mem_of_mem_head? hh) (hsub y hy)
      rcases Sym2.eq_iff.mp he with ⟨-, e⟩ | ⟨e, -⟩
      · rw [← e]; exact hh
      · exact absurd e hadj.ne
    · intro hh; exact ⟨_, hadj, hh⟩
  · rcases z1 with a | j
    · have hi := F1 H i
      have hnd := nodupR H hi.1
      simp only [hv]
      rw [c_eq c i]
      simp only [HDelta, Set.mem_setOf_eq]
      simp only [baseAdj] at h
      rcases h with rfl | rfl
      · simp only [baseR, piece_uu, List.mem_reverse] at hy ⊢
        rw [List.head?_reverse, List.getLast?_take, if_neg (by omega), Nat.add_sub_cancel,
          List.getElem?_eq_getElem (by omega)]
        simp only [Option.some_or]
        constructor
        · rintro (h1 | h1)
          · exact h1
          · exact (take_drop_disj hnd _ hy (getElem_mem_drop h1)).elim
        · intro h1; left; exact h1
      · simp only [baseR, piece_vv H, List.reverse_reverse] at hy ⊢
        rw [List.head?_drop]
        constructor
        · rintro (h1 | h1)
          · exact (take_drop_disj hnd _ (getElem_mem_take h1) hy).elim
          · exact h1
        · intro h1; exact Or.inr h1
    · exact h.elim
theorem disj_base (H : Hyp G J R P c p) {z1 z2 z3 z4 : W ⊕ NN c} (h1 : baseAdj J c z1 z2)
    (h2 : baseAdj J c z3 z4) (hne : s(z1, z2) ≠ s(z3, z4)) {y : V} (hy1 : y ∈ baseR R c z1 z2)
    (hy2 : y ∈ baseR R c z3 z4) : False := by
  obtain ⟨a, zz, h1', hs1, hm1⟩ := norm (R := R) h1
  obtain ⟨a', zz', h2', hs2, hm2⟩ := norm (R := R) h2
  rw [hm1] at hy1
  rw [hm2] at hy2
  rw [hs1, hs2] at hne
  obtain ⟨hadj1, hsub1, -, -⟩ := at_inl H h1'
  obtain ⟨hadj2, hsub2, -, -⟩ := at_inl H h2'
  have he := same_edge H.hR hadj1 hadj2 (hsub1 y hy1) (hsub2 y hy2)
  rcases zz with b | i <;> rcases zz' with b' | j
  · apply hne
    have := congrArg (Sym2.map (Sum.inl : W → W ⊕ NN c)) he
    simpa [tOf] using this
  · exact h1'.2 ⟨j, (tOf_inr h2').trans he.symm⟩
  · exact h2'.2 ⟨i, (tOf_inr h1').trans he⟩
  · have hij : i = j := F4 H ((tOf_inr h1').trans (he.trans (tOf_inr h2').symm))
    subst hij
    have hi := F1 H i
    have hnd := nodupR H hi.1
    have hne' : a ≠ a' := by rintro rfl; exact hne rfl
    simp only [baseAdj] at h1' h2'
    simp only [baseR] at hy1 hy2
    rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl
    · exact hne' rfl
    · rw [piece_uu] at hy1; rw [piece_vv H, List.mem_reverse] at hy2
      exact take_drop_disj hnd _ hy1 hy2
    · rw [piece_uu] at hy2; rw [piece_vv H, List.mem_reverse] at hy1
      exact take_drop_disj hnd _ hy2 hy1
    · exact hne' rfl
theorem share_heads (H : Hyp G J R P c p) {z1 z2 z3 z4 : W ⊕ NN c} (h1 : baseAdj J c z1 z2)
    (h2 : baseAdj J c z3 z4) {w t1 t2 : W} (ha1 : J.Adj w t1) (ha2 : J.Adj w t2) (hne : t1 ≠ t2)
    {y x : V} (hy : y ∈ R w t1) (hx : x ∈ R w t2) (hy' : y ∈ baseR R c z1 z2)
    (hx' : x ∈ baseR R c z3 z4) (hadj : G.Adj y x) :
    ∃ q, q ∈ s(z1, z2) ∧ q ∈ s(z3, z4) := by
  obtain ⟨e1, e2⟩ := (H.hR.2.2.2.1 w t1 t2 ha1 ha2 hne y hy x hx).mp hadj
  have k1 := head_end H h1 ha1 e1 hy'
  have k2 := head_end H h2 ha2 e2 hx'
  refine ⟨Sum.inl w, ?_, ?_⟩
  · rcases k1 with k | k <;> rw [k] <;> simp
  · rcases k2 with k | k <;> rw [k] <;> simp
theorem base_noadj (H : Hyp G J R P c p) {z1 z2 z3 z4 : W ⊕ NN c} (h1 : baseAdj J c z1 z2)
    (h2 : baseAdj J c z3 z4) {y x : V} (hy1 : y ∈ baseR R c z1 z2)
    (hx2 : x ∈ baseR R c z3 z4) (hadj : G.Adj y x) : ∃ q, q ∈ s(z1, z2) ∧ q ∈ s(z3, z4) := by
  obtain ⟨a, zz, h1', hs1, hm1⟩ := norm (R := R) h1
  obtain ⟨a', zz', h2', hs2, hm2⟩ := norm (R := R) h2
  have hy := (hm1 y).1 hy1
  have hx := (hm2 x).1 hx2
  obtain ⟨hadj1, hsub1, -, -⟩ := at_inl H h1'
  obtain ⟨hadj2, hsub2, -, -⟩ := at_inl H h2'
  have my := hsub1 y hy
  have mx := hsub2 x hx
  set t := tOf c a zz
  set t' := tOf c a' zz'
  by_cases he : s(a, t) = s(a', t')
  · rw [hs1, hs2]
    rcases zz with b | i <;> rcases zz' with b' | j
    · refine ⟨Sum.inl a, by simp, ?_⟩
      have := congrArg (Sym2.map (Sum.inl : W → W ⊕ NN c)) he
      simp only [Sym2.map_pair_eq] at this
      change s(Sum.inl a, Sum.inl b) = s(Sum.inl a', Sum.inl b') at this
      rw [← this]; simp
    · exact (h1'.2 ⟨j, (tOf_inr h2').trans he.symm⟩).elim
    · exact (h2'.2 ⟨i, (tOf_inr h1').trans he⟩).elim
    · have hij : i = j := F4 H ((tOf_inr h1').trans (he.trans (tOf_inr h2').symm))
      subst hij
      exact ⟨Sum.inr i, by simp, by simp⟩
  · clear_value t t'
    by_cases c1 : a = a'
    · subst c1
      exact share_heads H h1 h2 hadj1 hadj2 (fun e => he (by rw [e])) my mx hy1 hx2 hadj
    by_cases c2 : a = t'
    · subst c2
      exact share_heads H h1 h2 hadj1 hadj2.symm (fun e => he (by rw [e, Sym2.eq_swap])) my
        ((memR_swap H hadj2).2 mx) hy1 hx2 hadj
    by_cases c3 : t = a'
    · subst c3
      exact share_heads H h1 h2 hadj1.symm hadj2 (fun e => he (by rw [e, Sym2.eq_swap])) ((memR_swap H hadj1).2 my)
        mx hy1 hx2 hadj
    by_cases c4 : t = t'
    · subst c4
      exact share_heads H h1 h2 hadj1.symm hadj2.symm (fun e => he (by rw [e])) ((memR_swap H hadj1).2 my)
        ((memR_swap H hadj2).2 mx) hy1 hx2 hadj
    exact (H.hR.2.2.1 a t a' t' hadj1 hadj2 c1 c2 c3 c4 y my x mx hadj).elim
theorem base_at (H : Hyp G J R P c p) {z z1 z2 : W ⊕ NN c} (h1 : baseAdj J c z z1)
    (h2 : baseAdj J c z z2) (hne : z1 ≠ z2) {y x : V} (hy : y ∈ baseR R c z z1)
    (hx : x ∈ baseR R c z z2) :
    G.Adj y x ↔ (baseR R c z z1).head? = some y ∧ (baseR R c z z2).head? = some x := by
  rcases z with w | i
  · obtain ⟨hadj1, hsub1, hh1, -⟩ := at_inl H h1
    obtain ⟨hadj2, hsub2, hh2, -⟩ := at_inl H h2
    have ht : tOf c w z1 ≠ tOf c w z2 := fun e => hne (at_inl_inj H h1 h2 e)
    rw [hh1, hh2]
    exact H.hR.2.2.2.1 w _ _ hadj1 hadj2 ht y (hsub1 y hy) x (hsub2 x hx)
  · rcases z1 with a1 | j1
    · rcases z2 with a2 | j2
      · have hi := F1 H i
        have hip := (H.hR.1 _ _ hi.1).1
        have hnd := nodupR H hi.1
        have hne' : a1 ≠ a2 := fun e => hne (by rw [e])
        simp only [baseAdj] at h1 h2
        have key : ∀ {y x : V}, y ∈ (R (uu c i) (vv c i)).take (kk c i + 1) →
            x ∈ (R (uu c i) (vv c i)).drop (kk c i + 1) →
            (G.Adj y x ↔ (((R (uu c i) (vv c i)).take (kk c i + 1)).reverse.head? = some y ∧
              ((R (uu c i) (vv c i)).drop (kk c i + 1)).head? = some x)) := by
          intro y x hy hx
          rw [ip_take_drop_adj hip (Nat.succ_pos _) hi.2 hy hx, List.head?_reverse,
            List.getLast?_take, if_neg (by omega), Nat.add_sub_cancel,
            List.getElem?_eq_getElem (by omega), List.head?_drop,
            List.getElem?_eq_getElem (by omega)]
          simp only [Option.some_or, Option.some.injEq, Nat.add_sub_cancel]
          constructor
          · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
          · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
        simp only [baseR] at hy hx ⊢
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact absurd rfl hne'
        · rw [piece_uu] at hy ⊢
          rw [piece_vv H, List.reverse_reverse] at hx ⊢
          exact key (List.mem_reverse.mp hy) hx
        · rw [piece_uu] at hx ⊢
          rw [piece_vv H, List.reverse_reverse] at hy ⊢
          rw [G.adj_comm, key (List.mem_reverse.mp hx) hy, And.comm]
        · exact absurd rfl hne'
      · exact h2.elim
    · exact h1.elim
theorem sp_ne (H : Hyp G J R P c p) (b : Bool) : sp c b ≠ sp c (!b) := by
  cases b
  · exact fun e => F7 H e.symm
  · exact F7 H
theorem nnb (H : Hyp G J R P c p) (b : Bool) : ¬ baseAdj J c (sp c b) (sp c (!b)) := by
  cases b
  · exact new_not_base' H
  · exact new_not_base H
theorem RR_new (H : Hyp G J R P c p) (b : Bool) :
    (RR R c P (sp c b) (sp c (!b))).head? = some (p b) ∧
    ∀ y, y ∈ RR R c P (sp c b) (sp c (!b)) ↔ y ∈ P := by
  cases b
  · simp only [Bool.not_false]
    rw [RR_ft H, List.head?_reverse]
    exact ⟨H.hl, fun y => List.mem_reverse⟩
  · simp only [Bool.not_true]
    rw [RR_tf]
    exact ⟨H.hh, fun y => Iff.rfl⟩
theorem new_dir {z z' : W ⊕ NN c} (h : s(z, z') = s(sp c true, sp c false)) :
    ∃ b, z = sp c b ∧ z' = sp c (!b) := by
  rcases new_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨true, rfl, rfl⟩
  · exact ⟨false, rfl, rfl⟩
theorem new_base_at (H : Hyp G J R P c p) (b : Bool) {z2 : W ⊕ NN c}
    (h2 : baseAdj J c (sp c b) z2) {y x : V} (hy : y ∈ RR R c P (sp c b) (sp c (!b)))
    (hx : x ∈ baseR R c (sp c b) z2) :
    G.Adj y x ↔ (RR R c P (sp c b) (sp c (!b))).head? = some y ∧
      (baseR R c (sp c b) z2).head? = some x := by
  obtain ⟨hh, hm⟩ := RR_new H b
  rw [hm] at hy
  rw [hh, ← delta_head H h2 hx, hv_sp]
  constructor
  · intro hadj
    obtain ⟨j, rfl, hj⟩ := H.hoth y hy x (base_app H h2 hx) hadj
    have hjb : j = b := by
      by_contra hjb
      have e : j = !b := by cases j <;> cases b <;> simp_all
      subst e
      rcases delta_end H h2 _ hj hx with e | e
      · exact sp_ne H b e
      · rw [e] at h2; exact nnb H b h2
    subst hjb
    exact ⟨rfl, hj⟩
  · rintro ⟨e, hx'⟩
    cases Option.some.inj e
    exact H.hd b x hx'
theorem new_base_noadj (H : Hyp G J R P c p) {z3 z4 : W ⊕ NN c} (h : baseAdj J c z3 z4)
    {y x : V} (hy : y ∈ P) (hx : x ∈ baseR R c z3 z4) (hadj : G.Adj y x) :
    ∃ q, q ∈ s(sp c true, sp c false) ∧ q ∈ s(z3, z4) := by
  obtain ⟨j, -, hj⟩ := H.hoth y hy x (base_app H h hx) hadj
  refine ⟨sp c j, ?_, ?_⟩
  · cases j <;> simp
  · rcases delta_end H h j hj hx with e | e <;> rw [← e] <;> simp
theorem rung_cases (H : Hyp G J R P c p) {u v : W ⊕ NN c} (h : (J' J c).Adj u v) :
    (baseAdj J c u v ∧ RR R c P u v = baseR R c u v) ∨
    (s(u, v) = s(sp c true, sp c false) ∧ ∀ y, y ∈ RR R c P u v ↔ y ∈ P) := by
  rcases (adj_iff H).mp h with h | h
  · exact Or.inl ⟨h, RR_base H h⟩
  · refine Or.inr ⟨h, ?_⟩
    obtain ⟨b, rfl, rfl⟩ := new_dir h
    exact (RR_new H b).2
theorem common_false {u v w x : W ⊕ NN c} (hc : ∃ q, q ∈ s(u, v) ∧ q ∈ s(w, x)) (h1 : u ≠ w)
    (h2 : u ≠ x) (h3 : v ≠ w) (h4 : v ≠ x) : False := by
  obtain ⟨q, hq1, hq2⟩ := hc
  rw [Sym2.mem_iff] at hq1 hq2
  rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl <;> simp_all
theorem appearance (H : Hyp G J R P c p) (col : W → ZMod 2)
    (hcol1 : ∀ u v, J.Adj u v → col u + col v = ((R u v).length : ZMod 2))
    (hcol2 : hcol col (c true) + hcol col (c false) = (P.length : ZMod 2)) :
    IsAppearance (J' J c) G (RR R c P) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u v h
    rcases rung_cases H h with ⟨hb, e⟩ | ⟨hn, -⟩
    · rw [e, RR_base H (baseAdj_symm _ _ _ _ hb)]
      exact ip_base H hb
    · obtain ⟨b, rfl, rfl⟩ := new_dir hn
      cases b
      · simp only [Bool.not_false]
        rw [RR_ft H, RR_tf]
        exact ⟨ip_reverse H.hP, (List.reverse_reverse P).symm⟩
      · simp only [Bool.not_true]
        rw [RR_ft H, RR_tf]
        exact ⟨H.hP, rfl⟩
  · intro u v w x h1 h2 hne y hy1 hy2
    rcases rung_cases H h1 with ⟨hb1, e1⟩ | ⟨hn1, m1⟩ <;>
      rcases rung_cases H h2 with ⟨hb2, e2⟩ | ⟨hn2, m2⟩
    · rw [e1] at hy1; rw [e2] at hy2
      exact disj_base H hb1 hb2 hne hy1 hy2
    · rw [e1] at hy1
      exact H.hPd y ((m2 y).1 hy2) (base_app H hb1 hy1)
    · rw [e2] at hy2
      exact H.hPd y ((m1 y).1 hy1) (base_app H hb2 hy2)
    · exact hne (hn1.trans hn2.symm)
  · intro u v w x h1 h2 n1 n2 n3 n4 y hy x' hx hadj
    rcases rung_cases H h1 with ⟨hb1, e1⟩ | ⟨hn1, m1⟩ <;>
      rcases rung_cases H h2 with ⟨hb2, e2⟩ | ⟨hn2, m2⟩
    · rw [e1] at hy; rw [e2] at hx
      exact common_false (base_noadj H hb1 hb2 hy hx hadj) n1 n2 n3 n4
    · rw [e1] at hy
      obtain ⟨q, q1, q2⟩ := new_base_noadj H hb1 ((m2 x').1 hx) hy ((G.adj_comm _ _).mp hadj)
      exact common_false ⟨q, q2, hn2 ▸ q1⟩ n1 n2 n3 n4
    · rw [e2] at hx
      obtain ⟨q, q1, q2⟩ := new_base_noadj H hb2 ((m1 y).1 hy) hx hadj
      exact common_false ⟨q, hn1 ▸ q1, q2⟩ n1 n2 n3 n4
    · exact common_false ⟨u, by simp, hn2 ▸ hn1 ▸ (by simp)⟩ n1 n2 n3 n4
  · intro u v w h1 h2 hne y hy x hx
    rcases rung_cases H h1 with ⟨hb1, e1⟩ | ⟨hn1, -⟩ <;>
      rcases rung_cases H h2 with ⟨hb2, e2⟩ | ⟨hn2, -⟩
    · rw [e1] at hy ⊢; rw [e2] at hx ⊢
      exact base_at H hb1 hb2 hne hy hx
    · obtain ⟨b, rfl, rfl⟩ := new_dir hn2
      rw [e1] at hy ⊢
      rw [G.adj_comm, new_base_at H b hb1 hx hy, And.comm]
    · obtain ⟨b, rfl, rfl⟩ := new_dir hn1
      rw [e2] at hx ⊢
      exact new_base_at H b hb2 hy hx
    · obtain ⟨b, rfl, rfl⟩ := new_dir hn1
      obtain ⟨b', e, rfl⟩ := new_dir hn2
      have : b' = b := by
        by_contra hb
        have e2 : b' = !b := by cases b <;> cases b' <;> simp_all
        rw [e2] at e
        exact sp_ne H b e
      subst this
      exact absurd rfl hne
  · have h2 : (2 : ZMod 2) = 0 := rfl
    refine ⟨fun z => hcol col (hv c z), ?_⟩
    intro u v h
    rcases rung_cases H h with ⟨hb, e⟩ | ⟨hn, -⟩
    · rw [e]
      have key : ∀ (a : W) (i : NN c), (a = uu c i ∨ a = vv c i) →
          col a + hcol col (c i.1) = ((piece R c i a).length : ZMod 2) := by
        intro a i ha
        have hi := F1 H i
        have hL := hcol1 _ _ hi.1
        rw [c_eq c i]
        simp only [hcol]
        rcases ha with rfl | rfl
        · rw [piece_uu, List.length_take, min_eq_left (by omega)]
          linear_combination (col (uu c i)) * h2
        · rw [piece_vv H, List.length_reverse, List.length_drop, Nat.cast_sub (by omega)]
          push_cast
          linear_combination hL + ((kk c i : ZMod 2) + 1) * h2
      rcases u with a | i <;> rcases v with b | j
      · exact hcol1 a b hb.1
      · exact key a j hb
      · simp only [baseR, List.length_reverse]
        rw [add_comm]; exact key b i hb
      · exact hb.elim
    · obtain ⟨b, rfl, rfl⟩ := new_dir hn
      dsimp only
      rw [hv_sp, hv_sp]
      cases b
      · simp only [Bool.not_false]
        rw [RR_ft H, List.length_reverse, add_comm]; exact hcol2
      · simp only [Bool.not_true]
        rw [RR_tf]; exact hcol2
end appear
end S58O
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT SPGT.S58
namespace S58O
section conn
variable {W V : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph V} {J : SimpleGraph W}
  {R : W → W → List V} {P : List V} {c : Bool → W ⊕ (W × W × ℕ)} {p : Bool → V}
def blk (S : Finset (W ⊕ NN c)) (a b : W) : Prop :=
  ∃ i : NN c, Sum.inr i ∈ S ∧ s(uu c i, vv c i) = s(a, b)
theorem jadj (H : Hyp G J R P c p) {z z' : W ⊕ NN c} (h : baseAdj J c z z') :
    (J' J c).Adj z z' := (adj_iff H).2 (Or.inl h)
theorem new_adj (H : Hyp G J R P c p) (b : Bool) : (J' J c).Adj (sp c b) (sp c (!b)) :=
  (adj_iff H).2 (Or.inr (by cases b; exact Sym2.eq_swap; rfl))
theorem mem_e {a b x y : W} (h : s(a, b) = s(x, y)) : x = a ∨ x = b := by
  have : x ∈ s(a, b) := by rw [h]; simp
  simpa using this
theorem iadj {X : Type*} {G' : SimpleGraph X} {S : Set X} {u v : X} (hu : u ∈ S) (hv : v ∈ S)
    (h : G'.Adj u v) : (G'.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr h)
theorem lift (H : Hyp G J R P c p) (S : Finset (W ⊕ NN c)) {a b : W}
    (ha : (Sum.inl a : W ⊕ NN c) ∈ ((↑S : Set (W ⊕ NN c))ᶜ))
    (hb : (Sum.inl b : W ⊕ NN c) ∈ ((↑S : Set (W ⊕ NN c))ᶜ)) (hab : J.Adj a b)
    (hbl : ¬ blk S a b) : ((J' J c).induce (↑S)ᶜ).Reachable ⟨Sum.inl a, ha⟩ ⟨Sum.inl b, hb⟩ := by
  by_cases hs : sub c a b
  · obtain ⟨i, hi⟩ := hs
    have hiS : (Sum.inr i : W ⊕ NN c) ∈ ((↑S : Set (W ⊕ NN c))ᶜ) := by
      simp only [Set.mem_compl_iff, Finset.mem_coe]; exact fun h => hbl ⟨i, h, hi⟩
    have hai : a = uu c i ∨ a = vv c i := mem_e hi
    have hbi : b = uu c i ∨ b = vv c i := mem_e (hi.trans Sym2.eq_swap)
    exact (iadj ha hiS (jadj H hai)).trans (iadj hiS hb (jadj H (baseAdj_symm J c _ _ hbi)))
  · exact iadj ha hb (jadj H ⟨hab, hs⟩)
theorem core (H : Hyp G J R P c p) (S : Finset (W ⊕ NN c)) (F : Finset W)
    (hXF : ∀ a, Sum.inl a ∈ S → a ∈ F) (hF : F.card ≤ 2)
    (hbl : ∀ a b, J.Adj a b → blk S a b → a ∈ F ∨ b ∈ F)
    (hesc : ∀ f ∈ F, Sum.inl f ∉ S → ∃ t, t ∉ F ∧ J.Adj f t ∧ ¬ blk S f t)
    (a b : W) (ha : (Sum.inl a : W ⊕ NN c) ∈ ((↑S : Set (W ⊕ NN c))ᶜ))
    (hb : (Sum.inl b : W ⊕ NN c) ∈ ((↑S : Set (W ⊕ NN c))ᶜ)) :
    ((J' J c).induce (↑S)ᶜ).Reachable ⟨Sum.inl a, ha⟩ ⟨Sum.inl b, hb⟩ := by
  have hnF : ∀ a, a ∉ F → (Sum.inl a : W ⊕ NN c) ∈ ((↑S : Set (W ⊕ NN c))ᶜ) := by
    intro a h
    simp only [Set.mem_compl_iff, Finset.mem_coe]
    exact fun h' => h (hXF a h')
  have nm : ∀ x : ↥((↑F : Set W)ᶜ), (Sum.inl x.1 : W ⊕ NN c) ∈ ((↑S : Set (W ⊕ NN c))ᶜ) := by
    intro x
    have := x.2
    simp only [Set.mem_compl_iff, Finset.mem_coe] at this
    exact hnF _ this
  have key : ∀ (x y : ↥((↑F : Set W)ᶜ)), Relation.ReflTransGen (J.induce (↑F)ᶜ).Adj x y →
      ((J' J c).induce (↑S)ᶜ).Reachable ⟨Sum.inl x.1, nm x⟩ ⟨Sum.inl y.1, nm y⟩ := by
    intro x y h
    induction h with
    | refl => rfl
    | @tail y z _ hyz ih =>
      refine ih.trans (lift H S (nm y) (nm z) (SimpleGraph.induce_adj.mp hyz) ?_)
      intro hb
      have hy := y.2
      have hz := z.2
      simp only [Set.mem_compl_iff, Finset.mem_coe] at hy hz
      rcases hbl _ _ (SimpleGraph.induce_adj.mp hyz) hb with h | h
      · exact hy h
      · exact hz h
  have step1 : ∀ a b (ha : a ∉ F) (hb : b ∉ F),
      ((J' J c).induce (↑S)ᶜ).Reachable ⟨Sum.inl a, hnF a ha⟩ ⟨Sum.inl b, hnF b hb⟩ := by
    intro a b ha hb
    have hr := (H.hJ.2 F hF).preconnected ⟨a, by simpa using ha⟩ ⟨b, by simpa using hb⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    exact key _ _ hr
  have rep : ∀ a (ha : (Sum.inl a : W ⊕ NN c) ∈ ((↑S : Set (W ⊕ NN c))ᶜ)), ∃ a', ∃ ha' : a' ∉ F,
      ((J' J c).induce (↑S)ᶜ).Reachable ⟨Sum.inl a, ha⟩ ⟨Sum.inl a', hnF a' ha'⟩ := by
    intro a ha
    by_cases haF : a ∈ F
    · have ha2 := ha
      simp only [Set.mem_compl_iff, Finset.mem_coe] at ha2
      obtain ⟨t, ht, hat, hbt⟩ := hesc a haF ha2
      exact ⟨t, ht, lift H S ha (hnF t ht) hat hbt⟩
    · exact ⟨a, haF, SimpleGraph.Reachable.refl _⟩
  obtain ⟨a', ha', r1⟩ := rep a ha
  obtain ⟨b', hb', r2⟩ := rep b hb
  exact (r1.trans (step1 a' b' ha' hb')).trans r2.symm
theorem e_ne (H : Hyp G J R P c p) {i j : NN c} (h : i ≠ j) :
    s(uu c i, vv c i) ≠ s(uu c j, vv c j) := fun e => h (F4 H e)
theorem conn_inl (H : Hyp G J R P c p) (S : Finset (W ⊕ NN c)) (hS : S.card ≤ 2) (a b : W)
    (ha : (Sum.inl a : W ⊕ NN c) ∈ ((↑S : Set (W ⊕ NN c))ᶜ))
    (hb : (Sum.inl b : W ⊕ NN c) ∈ ((↑S : Set (W ⊕ NN c))ᶜ)) :
    ((J' J c).induce (↑S)ᶜ).Reachable ⟨Sum.inl a, ha⟩ ⟨Sum.inl b, hb⟩ := by
  have hcard := Finset.card_toLeft_add_card_toRight (u := S)
  have hR : S.toRight.card ≤ 2 := by omega
  interval_cases hr : S.toRight.card
  · 
    rw [Finset.card_eq_zero] at hr
    refine core H S S.toLeft (fun a h => Finset.mem_toLeft.mpr h) (by omega) ?_ ?_ a b ha hb
    · rintro a b - ⟨i, hi, -⟩
      have : i ∈ S.toRight := Finset.mem_toRight.mpr hi
      rw [hr] at this; simp at this
    · intro f hf hfS; exact absurd (Finset.mem_toLeft.mp hf) hfS
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hr
    have hblk : ∀ a b, blk S a b → s(uu c i, vv c i) = s(a, b) := by
      rintro a b ⟨j, hj, e⟩
      have : j ∈ S.toRight := Finset.mem_toRight.mpr hj
      rw [hi, Finset.mem_singleton] at this
      rw [← this]; exact e
    have hL : S.toLeft.card ≤ 1 := by omega
    have hadj := (F1 H i).1
    by_cases hX : Sum.inl (uu c i) ∈ S ∨ Sum.inl (vv c i) ∈ S
    · refine core H S S.toLeft (fun a h => Finset.mem_toLeft.mpr h) (by omega) ?_ ?_ a b ha hb
      · intro a b _ hb
        have e := hblk a b hb
        simp only [Finset.mem_toLeft]
        rcases Sym2.eq_iff.mp e with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e1, ← e2] <;> tauto
      · intro f hf hfS; exact absurd (Finset.mem_toLeft.mp hf) hfS
    · push Not at hX
      have : Nonempty W := ⟨uu c i⟩
      obtain ⟨x0, hx0⟩ := Finset.card_le_one_iff_subset_singleton.mp hL
      refine core H S (insert (uu c i) S.toLeft)
        (fun a h => Finset.mem_insert_of_mem (Finset.mem_toLeft.mpr h))
        (by have := Finset.card_insert_le (uu c i) S.toLeft; omega) ?_ ?_ a b ha hb
      · intro a b _ hb
        rcases mem_e (hblk a b hb).symm with e | e
        · left; rw [← e]; exact Finset.mem_insert_self _ _
        · right; rw [← e]; exact Finset.mem_insert_self _ _
      · intro f hf hfS
        rcases Finset.mem_insert.mp hf with rfl | hf'
        · obtain ⟨t, ht, ht1, ht2⟩ := nbr2 H.hJ (uu c i) x0 (vv c i)
          refine ⟨t, ?_, ht, ?_⟩
          · rw [Finset.mem_insert]
            rintro (e | e)
            · exact ht.ne e.symm
            · exact ht1 (Finset.mem_singleton.mp (hx0 e))
          · intro hb
            rcases Sym2.eq_iff.mp (hblk _ _ hb) with ⟨-, e2⟩ | ⟨e1, -⟩
            · exact ht2 e2.symm
            · exact ht.ne e1
        · exact absurd (Finset.mem_toLeft.mp hf') hfS
  · obtain ⟨i, j, hij, hi⟩ := Finset.card_eq_two.mp hr
    have hL : S.toLeft = ∅ := by rw [← Finset.card_eq_zero]; omega
    have hnoL : ∀ a, Sum.inl a ∉ S := by
      intro a h
      have : a ∈ S.toLeft := Finset.mem_toLeft.mpr h
      rw [hL] at this; simp at this
    have hblk : ∀ a b, blk S a b → s(uu c i, vv c i) = s(a, b) ∨ s(uu c j, vv c j) = s(a, b) := by
      rintro a b ⟨k, hk, e⟩
      have : k ∈ S.toRight := Finset.mem_toRight.mpr hk
      rw [hi, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact Or.inl e
      · exact Or.inr e
    have hne := e_ne H hij
    have hai := (F1 H i).1
    have haj := (F1 H j).1
    by_cases hu : uu c i = uu c j ∨ uu c i = vv c j
    · obtain ⟨t0, ht0, hej⟩ : ∃ t0, t0 ≠ uu c i ∧ s(uu c j, vv c j) = s(uu c i, t0) := by
        rcases hu with e | e
        · exact ⟨vv c j, by rw [e]; exact haj.ne.symm, by rw [e]⟩
        · exact ⟨uu c j, by rw [e]; exact haj.ne, by rw [e]; exact Sym2.eq_swap⟩
      refine core H S {uu c i, t0} (fun a h => absurd h (hnoL a)) (Finset.card_le_two) ?_ ?_ a b ha hb
      · intro a b _ hb
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hblk a b hb with e | e
        · rcases mem_e e.symm with e' | e' <;> simp [← e']
        · rcases mem_e (hej.symm.trans e).symm with e' | e' <;> simp [← e']
      · intro f hf _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl
        · obtain ⟨t, ht, ht1, ht2⟩ := nbr2 H.hJ (uu c i) t0 (vv c i)
          refine ⟨t, ?_, ht, ?_⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (e | e)
            · exact ht.ne e.symm
            · exact ht1 e
          · intro hb
            rcases hblk _ _ hb with e | e
            · rcases Sym2.eq_iff.mp e with ⟨-, e2⟩ | ⟨e1, -⟩
              · exact ht2 e2.symm
              · exact ht.ne e1
            · rcases Sym2.eq_iff.mp (hej.symm.trans e) with ⟨-, e2⟩ | ⟨e1, -⟩
              · exact ht1 e2.symm
              · exact ht.ne e1
        · obtain ⟨t, ht, ht1, -⟩ := nbr2 H.hJ f (uu c i) (uu c i)
          refine ⟨t, ?_, ht, ?_⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (e | e)
            · exact ht1 e
            · exact ht.ne e.symm
          · intro hb
            rcases hblk _ _ hb with e | e
            · rcases Sym2.eq_iff.mp e with ⟨e1, -⟩ | ⟨e1, -⟩
              · exact ht0 e1.symm
              · exact ht1 e1.symm
            · rcases Sym2.eq_iff.mp (hej.symm.trans e) with ⟨e1, -⟩ | ⟨e1, -⟩
              · exact ht0 e1.symm
              · exact ht1 e1.symm
    · push Not at hu
      refine core H S {uu c i, uu c j} (fun a h => absurd h (hnoL a)) (Finset.card_le_two) ?_ ?_ a b ha hb
      · intro a b _ hb
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hblk a b hb with e | e
        · rcases mem_e e.symm with e' | e' <;> simp [← e']
        · rcases mem_e e.symm with e' | e' <;> simp [← e']
      · intro f hf _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl
        · obtain ⟨t, ht, ht1, ht2⟩ := nbr2 H.hJ (uu c i) (uu c j) (vv c i)
          refine ⟨t, ?_, ht, ?_⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (e | e)
            · exact ht.ne e.symm
            · exact ht1 e
          · intro hb
            rcases hblk _ _ hb with e | e
            · rcases Sym2.eq_iff.mp e with ⟨-, e2⟩ | ⟨e1, -⟩
              · exact ht2 e2.symm
              · exact ht.ne e1
            · rcases Sym2.eq_iff.mp e with ⟨e1, -⟩ | ⟨-, e2⟩
              · exact hu.1 e1.symm
              · exact hu.2 e2.symm
        · obtain ⟨t, ht, ht1, ht2⟩ := nbr2 H.hJ (uu c j) (uu c i) (vv c j)
          refine ⟨t, ?_, ht, ?_⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (e | e)
            · exact ht1 e
            · exact ht.ne e.symm
          · intro hb
            rcases hblk _ _ hb with e | e
            · rcases Sym2.eq_iff.mp e with ⟨e1, -⟩ | ⟨e1, -⟩
              · exact hu.1 e1
              · exact ht1 e1.symm
            · rcases Sym2.eq_iff.mp e with ⟨-, e2⟩ | ⟨e1, -⟩
              · exact ht2 e2.symm
              · exact ht.ne e1
theorem mid_reach (H : Hyp G J R P c p) (S : Finset (W ⊕ NN c)) (hS : S.card ≤ 2) (i : NN c)
    (hi : (Sum.inr i : W ⊕ NN c) ∈ ((↑S : Set (W ⊕ NN c))ᶜ)) :
    ∃ w, ∃ hw : (Sum.inl w : W ⊕ NN c) ∈ ((↑S : Set (W ⊕ NN c))ᶜ),
      ((J' J c).induce (↑S)ᶜ).Reachable ⟨Sum.inr i, hi⟩ ⟨Sum.inl w, hw⟩ := by
  have hadj := (F1 H i).1
  have mem : ∀ z : W ⊕ NN c, z ∉ S → z ∈ ((↑S : Set (W ⊕ NN c))ᶜ) := by
    intro z h; simpa using h
  by_cases h1 : (Sum.inl (uu c i) : W ⊕ NN c) ∈ S
  · by_cases h2 : (Sum.inl (vv c i) : W ⊕ NN c) ∈ S
    · have hsub : ({Sum.inl (uu c i), Sum.inl (vv c i)} : Finset (W ⊕ NN c)) ⊆ S := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact h1
        · exact h2
      have hc2 : ({Sum.inl (uu c i), Sum.inl (vv c i)} : Finset (W ⊕ NN c)).card = 2 := by
        rw [Finset.card_pair]; simpa using hadj.ne
      have hSeq := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have hmS : ∀ z, z ∈ S ↔ z = Sum.inl (uu c i) ∨ z = Sum.inl (vv c i) := by
        intro z; rw [hSeq]; simp
      have hq : (J' J c).Adj (Sum.inr i) (sp c (!i.1)) := by
        have := new_adj H i.1; rwa [sp_inr] at this
      rcases cases_c (c := c) (!i.1) with ⟨hc, hsp⟩ | ⟨j, hj⟩
      · have hF := F5 H hc i
        rw [hsp] at hq
        have hw : (Sum.inl (node (c (!i.1))) : W ⊕ NN c) ∈ ((↑S : Set (W ⊕ NN c))ᶜ) := by
          apply mem; rw [hmS]; simp only [Sum.inl.injEq]; tauto
        exact ⟨_, hw, iadj hi hw hq⟩
      · rw [← hj, sp_inr] at hq
        have hjS : (Sum.inr j : W ⊕ NN c) ∈ ((↑S : Set (W ⊕ NN c))ᶜ) := by
          apply mem; rw [hmS]; simp
        have hji : j ≠ i := by
          intro e; rw [e] at hj; cases h : i.1 <;> rw [h] at hj <;> simp at hj
        have hadjj := (F1 H j).1
        by_cases g1 : (Sum.inl (uu c j) : W ⊕ NN c) ∈ S
        · by_cases g2 : (Sum.inl (vv c j) : W ⊕ NN c) ∈ S
          · exfalso
            rw [hmS] at g1 g2
            simp only [Sum.inl.injEq] at g1 g2
            apply hji
            apply F4 H
            rcases g1 with g1 | g1 <;> rcases g2 with g2 | g2 <;> rw [g1, g2]
            · exact absurd (g1.trans g2.symm) hadjj.ne
            · exact Sym2.eq_swap
            · exact absurd (g1.trans g2.symm) hadjj.ne
          · exact ⟨_, mem _ g2, (iadj hi hjS hq).trans
              (iadj hjS (mem _ g2) (jadj H (by simp [baseAdj])))⟩
        · exact ⟨_, mem _ g1, (iadj hi hjS hq).trans
            (iadj hjS (mem _ g1) (jadj H (by simp [baseAdj])))⟩
    · exact ⟨_, mem _ h2, iadj hi (mem _ h2) (jadj H (by simp [baseAdj]))⟩
  · exact ⟨_, mem _ h1, iadj hi (mem _ h1) (jadj H (by simp [baseAdj]))⟩
theorem threeConn (H : Hyp G J R P c p) : IsThreeConn (J' J c) := by
  have h4 := H.hJ.1
  refine ⟨by rw [Fintype.card_sum]; omega, fun S hS => ?_⟩
  have hcard := Finset.card_toLeft_add_card_toRight (u := S)
  obtain ⟨a0, -, ha0⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := S.toLeft) (t := Finset.univ) (by rw [Finset.card_univ]; omega)
  have ha0' : (Sum.inl a0 : W ⊕ NN c) ∈ ((↑S : Set (W ⊕ NN c))ᶜ) := by
    simp only [Set.mem_compl_iff, Finset.mem_coe]
    exact fun h => ha0 (Finset.mem_toLeft.mpr h)
  have reach0 : ∀ v : ↥((↑S : Set (W ⊕ NN c))ᶜ),
      ((J' J c).induce (↑S)ᶜ).Reachable v ⟨Sum.inl a0, ha0'⟩ := by
    rintro ⟨z, hz⟩
    rcases z with a | i
    · exact conn_inl H S hS a a0 hz ha0'
    · obtain ⟨w, hw, hr⟩ := mid_reach H S hS i hz
      exact hr.trans (conn_inl H S hS w a0 hw ha0')
  exact (SimpleGraph.connected_iff _).2 ⟨fun u v => (reach0 u).trans (reach0 v).symm, ⟨⟨_, ha0'⟩⟩⟩
end conn
end S58O
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT SPGT.S58
namespace S58O
section enl
variable {W V : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph V} {J : SimpleGraph W}
  {R : W → W → List V} {P : List V} {c : Bool → W ⊕ (W × W × ℕ)} {p : Bool → V}
noncomputable def TT (c : Bool → W ⊕ (W × W × ℕ)) (u v : W) : List (W ⊕ NN c) := by
  classical
  exact if h : sub c u v then [Sum.inl u, Sum.inr h.choose, Sum.inl v] else [Sum.inl u, Sum.inl v]
theorem TT_spec (u v : W) :
    (∃ i : NN c, s(uu c i, vv c i) = s(u, v) ∧ TT c u v = [Sum.inl u, Sum.inr i, Sum.inl v]) ∨
    (¬ sub c u v ∧ TT c u v = [Sum.inl u, Sum.inl v]) := by
  unfold TT
  split_ifs with h
  · exact Or.inl ⟨h.choose, h.choose_spec, rfl⟩
  · exact Or.inr ⟨h, rfl⟩
theorem TT_cons (H : Hyp G J R P c p) {u v : W} (huv : J.Adj u v) (t : ℕ)
    (ht : t + 1 < (TT c u v).length) {x y : W ⊕ NN c} (hx : (TT c u v)[t]? = some x)
    (hy : (TT c u v)[t + 1]? = some y) : baseAdj J c x y := by
  rcases TT_spec (c := c) u v with ⟨i, hi, e⟩ | ⟨hn, e⟩
  · rw [e] at ht hx hy
    simp only [List.length_cons, List.length_nil] at ht
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl
    · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hx hy
      subst hx hy
      exact mem_e hi
    · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hx hy
      subst hx hy
      exact mem_e (hi.trans Sym2.eq_swap)
  · rw [e] at ht hx hy
    simp only [List.length_cons, List.length_nil] at ht
    have ht' : t = 0 := by omega
    subst ht'
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hx hy
    subst hx hy
    exact ⟨huv, hn⟩
theorem enlargement (H : Hyp G J R P c p) : IsEnlargement J (J' J c) := by
  refine ⟨threeConn H, Sum.inl, TT c, Sum.inl_injective, ?_, ?_, ?_⟩
  · intro u v huv
    rcases TT_spec (c := c) u v with ⟨i, hi, e⟩ | ⟨hn, e⟩
    · have erev : TT c v u = [Sum.inl v, Sum.inr i, Sum.inl u] := by
        rcases TT_spec (c := c) v u with ⟨i', hi', e'⟩ | ⟨hn', e'⟩
        · rw [e', F4 H (hi'.trans (Sym2.eq_swap.trans hi.symm))]
        · exact absurd ⟨i, hi.trans Sym2.eq_swap⟩ hn'
      rw [e, erev]
      refine ⟨⟨by simp, ?_, ?_⟩, by simp, by simp, by simp, ?_⟩
      · simp [huv.ne]
      · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨jadj H (mem_e hi), jadj H (mem_e (hi.trans Sym2.eq_swap))⟩
      · intro z hz
        simp at hz
        subst hz
        simp
    · have erev : TT c v u = [Sum.inl v, Sum.inl u] := by
        rcases TT_spec (c := c) v u with ⟨i', hi', e'⟩ | ⟨hn', e'⟩
        · exact absurd ⟨i', hi'.trans Sym2.eq_swap⟩ hn
        · exact e'
      rw [e, erev]
      refine ⟨⟨by simp, ?_, ?_⟩, by simp, by simp, by simp, ?_⟩
      · simp [huv.ne]
      · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact jadj H ⟨huv, hn⟩
      · intro z hz; simp at hz
  · intro u v w x huv hwx hne z hz hz'
    rcases TT_spec (c := c) u v with ⟨i, hi, e⟩ | ⟨hn, e⟩
    · rw [e] at hz
      simp at hz
      subst hz
      rcases TT_spec (c := c) w x with ⟨j, hj, e'⟩ | ⟨hn', e'⟩
      · rw [e'] at hz'
        simp at hz'
        subst hz'
        exact hne (hi.symm.trans hj)
      · rw [e'] at hz'
        simp at hz'
    · rw [e] at hz
      simp at hz
  · refine ⟨sp c true, sp c false, by simpa using new_adj H true, ?_⟩
    intro u v huv t ht hcon
    rcases hcon with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact new_not_base H (TT_cons H huv t ht h1 h2)
    · exact new_not_base' H (TT_cons H huv t ht h1 h2)
theorem complete4 (hJ : IsThreeConn J) (h4 : Fintype.card W = 4) : ∀ x y, x ≠ y → J.Adj x y := by
  intro x y hxy
  obtain ⟨v₁, v₂, v₃, h1, h2, h3, h12, h13, h23⟩ := deg3 hJ x
  let T : Finset W := {x, v₁, v₂, v₃}
  have hT : T.card = 4 := by
    have n1 : x ≠ v₁ := h1.ne
    have n2 : x ≠ v₂ := h2.ne
    have n3 : x ≠ v₃ := h3.ne
    simp [T, n1, n2, n3, h12, h13, h23]
  have hu : T = Finset.univ := Finset.eq_univ_of_card T (by rw [hT, h4])
  have hy : y ∈ T := by rw [hu]; exact Finset.mem_univ y
  simp only [T, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact h1
  · exact h2
  · exact h3
theorem k4J (hJ : IsThreeConn J) (h4 : Fintype.card W = 4) : IsK4Graph J := by
  have hadj : ∀ x y, J.Adj x y ↔ x ≠ y := fun x y => ⟨fun h => h.ne, complete4 hJ h4 x y⟩
  let e : W ≃ Fin 4 := Fintype.equivFinOfCardEq h4
  refine ⟨⟨e, ?_⟩⟩
  intro a b
  rw [SimpleGraph.top_adj, hadj, ne_eq, e.injective.eq_iff]
theorem k33_tri (a b d : Fin 3 ⊕ Fin 3) (h1 : K33.Adj a b) (h2 : K33.Adj b d) (h3 : K33.Adj a d) :
    False := by
  rcases a with a | a <;> rcases b with b | b <;> rcases d with d | d <;> simp_all [K33]
theorem fin3_four (a b d e : Fin 3) (h1 : a ≠ b) (h2 : a ≠ d) (h3 : a ≠ e) (h4 : b ≠ d)
    (h5 : b ≠ e) (h6 : d ≠ e) : False := by
  omega
theorem k33_deg (v a b d e : Fin 3 ⊕ Fin 3) (ha : K33.Adj v a) (hb : K33.Adj v b) (hd : K33.Adj v d)
    (he : K33.Adj v e) (h1 : a ≠ b) (h2 : a ≠ d) (h3 : a ≠ e) (h4 : b ≠ d) (h5 : b ≠ e)
    (h6 : d ≠ e) : False := by
  rcases v with v | v <;> rcases a with a | a <;> rcases b with b | b <;> rcases d with d | d <;>
    rcases e with e | e <;> simp [K33] at ha hb hd he <;>
    simp only [ne_eq, Sum.inl.injEq, Sum.inr.injEq] at h1 h2 h3 h4 h5 h6 <;>
    exact fin3_four _ _ _ _ h1 h2 h3 h4 h5 h6
theorem nb_of_adj (H : Hyp G J R P c p) {w v : W} (hwv : J.Adj w v) :
    ∃ z, baseAdj J c (Sum.inl w) z ∧ tOf c w z = v := by
  by_cases hs : sub c w v
  · obtain ⟨i, hi⟩ := hs
    have hb : baseAdj J c (Sum.inl w) (Sum.inr i) := mem_e hi
    exact ⟨_, hb, Sym2.congr_right.mp ((tOf_inr hb).symm.trans hi)⟩
  · exact ⟨Sum.inl v, ⟨hwv, hs⟩, rfl⟩
theorem deg4 (H : Hyp G J R P c p) (f : J' J c ≃g K33) (b : Bool) {w : W}
    (e : sp c b = Sum.inl w) : False := by
  obtain ⟨v₁, v₂, v₃, h1, h2, h3, h12, h13, h23⟩ := deg3 H.hJ w
  obtain ⟨z1, b1, t1⟩ := nb_of_adj H h1
  obtain ⟨z2, b2, t2⟩ := nb_of_adj H h2
  obtain ⟨z3, b3, t3⟩ := nb_of_adj H h3
  have hn := new_adj H b
  rw [e] at hn
  have ne4 : ∀ z, baseAdj J c (Sum.inl w) z → z ≠ sp c (!b) := by
    intro z hz hz'
    rw [hz', ← e] at hz
    exact nnb H b hz
  have d12 : z1 ≠ z2 := fun h => h12 (by rw [← t1, ← t2, h])
  have d13 : z1 ≠ z3 := fun h => h13 (by rw [← t1, ← t3, h])
  have d23 : z2 ≠ z3 := fun h => h23 (by rw [← t2, ← t3, h])
  exact k33_deg (f (Sum.inl w)) (f z1) (f z2) (f z3) (f (sp c (!b)))
    (f.map_adj_iff.mpr (jadj H b1)) (f.map_adj_iff.mpr (jadj H b2))
    (f.map_adj_iff.mpr (jadj H b3)) (f.map_adj_iff.mpr hn)
    (fun h => d12 (f.injective h)) (fun h => d13 (f.injective h)) (fun h => ne4 _ b1 (f.injective h))
    (fun h => d23 (f.injective h)) (fun h => ne4 _ b2 (f.injective h))
    (fun h => ne4 _ b3 (f.injective h))
theorem sym_ne {a b x y : W} (h1 : a ≠ x) (h2 : a ≠ y) : s(a, b) ≠ s(x, y) := by
  intro e
  rcases Sym2.eq_iff.mp e with ⟨e1, -⟩ | ⟨e1, -⟩
  · exact h1 e1
  · exact h2 e1
theorem sym_ne' {a b x y : W} (h1 : b ≠ x) (h2 : b ≠ y) : s(a, b) ≠ s(x, y) :=
  fun e => sym_ne h1 h2 (Sym2.eq_swap.trans e)
theorem nondeg (H : Hyp G J R P c p) (hnd : IsK4Graph J → ¬ IsDegenerateApp J R) :
    ¬ IsDegenerateApp (J' J c) (RR R c P) := by
  have h4 := H.hJ.1
  rintro (⟨⟨f⟩, -⟩ | ⟨-, ⟨f⟩, hlen⟩)
  · have hc : Fintype.card (W ⊕ NN c) = 4 := by rw [Fintype.card_congr f.toEquiv]; simp
    rw [Fintype.card_sum] at hc
    have hall : ∀ b, c b = Sum.inl (node (c b)) := by
      intro b
      rcases cases_c (c := c) b with ⟨h, -⟩ | ⟨i, -⟩
      · exact h
      · have := Fintype.card_pos_iff.mpr ⟨i⟩; omega
    have := F6 H (hall true) (hall false)
    exact this.2 (complete4 H.hJ (by omega) _ _ this.1)
  · have hc : Fintype.card (W ⊕ NN c) = 6 := by rw [Fintype.card_congr f.toEquiv]; simp
    rw [Fintype.card_sum] at hc
    rcases cases_c (c := c) true with ⟨-, e1⟩ | ⟨i, hi⟩
    · exact deg4 H f true e1
    rcases cases_c (c := c) false with ⟨-, e2⟩ | ⟨j, hj⟩
    · exact deg4 H f false e2
    have hallR : ∀ b, (c b).isRight = true := by
      intro b; cases b
      · have := j.2; rwa [hj] at this
      · have := i.2; rwa [hi] at this
    have hN : 2 ≤ Fintype.card (NN c) := by
      have := Fintype.card_le_of_injective (fun b : Bool => (⟨b, hallR b⟩ : NN c))
        (fun a b h => congrArg Subtype.val h)
      simpa using this
    have hW : Fintype.card W = 4 := by omega
    have hij : i ≠ j := fun e => by rw [e] at hi; rw [hi] at hj; exact Bool.noConfusion hj
    have hNij : ∀ k : NN c, k = i ∨ k = j := by
      intro k
      rcases bool_two (show i.1 ≠ j.1 by rw [hi, hj]; decide) k.1 with e | e
      · exact Or.inl (Subtype.ext e)
      · exact Or.inr (Subtype.ext e)
    have spi : sp c true = Sum.inr i := by rw [← hi, sp_inr]
    have spj : sp c false = Sum.inr j := by rw [← hj, sp_inr]
    have hai := (F1 H i).1
    have haj := (F1 H j).1
    by_cases share : ∃ w, (w = uu c i ∨ w = vv c i) ∧ (w = uu c j ∨ w = vv c j)
    · obtain ⟨w, hwi, hwj⟩ := share
      have a1 : (J' J c).Adj (Sum.inl w) (Sum.inr i) := jadj H hwi
      have a2 : (J' J c).Adj (Sum.inr i) (Sum.inr j) := by
        have := new_adj H true; simp only [Bool.not_true] at this; rwa [spi, spj] at this
      have a3 : (J' J c).Adj (Sum.inl w) (Sum.inr j) := jadj H hwj
      exact k33_tri _ _ _ (f.map_adj_iff.mpr a1) (f.map_adj_iff.mpr a2) (f.map_adj_iff.mpr a3)
    · push Not at share
      have n1 : uu c i ≠ uu c j := (share _ (Or.inl rfl)).1
      have n2 : uu c i ≠ vv c j := (share _ (Or.inl rfl)).2
      have n3 : vv c i ≠ uu c j := (share _ (Or.inr rfl)).1
      have n4 : vv c i ≠ vv c j := (share _ (Or.inr rfl)).2
      have n5 : uu c i ≠ vv c i := hai.ne
      have n6 : uu c j ≠ vv c j := haj.ne
      have unit : ∀ x y, x ≠ y → s(uu c i, vv c i) ≠ s(x, y) → s(uu c j, vv c j) ≠ s(x, y) →
          (R x y).length = 1 := by
        intro x y hxy si sj
        have hs : ¬ sub c x y := by
          rintro ⟨k, hk⟩
          rcases hNij k with rfl | rfl
          · exact si hk
          · exact sj hk
        have hb : baseAdj J c (Sum.inl x) (Sum.inl y) := ⟨complete4 H.hJ hW x y hxy, hs⟩
        have := hlen _ _ (jadj H hb)
        rwa [RR_base H hb] at this
      apply hnd (k4J H.hJ hW)
      left
      refine ⟨k4J H.hJ hW, uu c i, uu c j, vv c i, vv c j, n1, n5, n2, n3.symm, n6, n4, ?_, ?_, ?_, ?_⟩
      · exact unit _ _ n1 (sym_ne' n5.symm n3) (sym_ne' n2.symm n6.symm)
      · exact unit _ _ n3.symm (sym_ne n1 n5) (sym_ne' n6.symm n4.symm)
      · exact unit _ _ n4 (sym_ne n5 n2) (sym_ne n3.symm n6)
      · exact unit _ _ n2.symm (sym_ne' n4 n5.symm) (sym_ne n6 n1.symm)
theorem construct (H : Hyp G J R P c p) (hnd : IsK4Graph J → ¬ IsDegenerateApp J R)
    (col : W → ZMod 2) (hcol1 : ∀ u v, J.Adj u v → col u + col v = ((R u v).length : ZMod 2))
    (hcol2 : hcol col (c true) + hcol col (c false) = (P.length : ZMod 2)) :
    EnlargementAppearsNondeg J G :=
  transport J G (J' J c) (RR R c P) (enlargement H) (appearance H col hcol1 hcol2) (nondeg H hnd)
end enl
end S58O
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT SPGT.S58
theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R)
    (hnd : IsK4Graph J → ¬ IsDegenerateApp J R)
    (P : List V) (hP : IsInducedPath G P) (hPd : ∀ z ∈ P, z ∉ appVerts J R) (p₁ p₂ : V)
    (h₁ : P.head? = some p₁) (h₂ : P.getLast? = some p₂)
    (c₁ c₂ : W ⊕ (W × W × ℕ)) (hc₁ : IsHVertex J R c₁) (hc₂ : IsHVertex J R c₂)
    (hnb : ¬ (∃ a b, J.Adj a b ∧ HOnBranch c₁ a b ∧ HOnBranch c₂ a b))
    (hd₁ : ∀ x ∈ HDelta J R c₁, G.Adj p₁ x) (hd₂ : ∀ x ∈ HDelta J R c₂, G.Adj p₂ x)
    (hoth : ∀ z ∈ P, ∀ x ∈ appVerts J R, G.Adj z x →
      (z = p₁ ∧ x ∈ HDelta J R c₁) ∨ (z = p₂ ∧ x ∈ HDelta J R c₂))
    (hpar : ∃ col : W → ZMod 2, (∀ u v, J.Adj u v → col u + col v = ((R u v).length : ZMod 2)) ∧
      hcol col c₁ + hcol col c₂ = (P.length : ZMod 2)) :
    EnlargementAppearsNondeg J G := by
  obtain ⟨col, hcol1, hcol2⟩ := hpar
  have H : S58O.Hyp G J R P (fun b => cond b c₁ c₂) (fun b => cond b p₁ p₂) :=
    { hJ := hJ
      hR := hR
      hP := hP
      hPd := hPd
      hh := h₁
      hl := h₂
      hc := fun b => by cases b <;> assumption
      hnb := fun a b h h1 h2 => hnb ⟨a, b, h, h1, h2⟩
      hd := fun b => by cases b <;> assumption
      hoth := fun z hz x hx h => by
        rcases hoth z hz x hx h with h' | h'
        · exact ⟨true, h'⟩
        · exact ⟨false, h'⟩ }
  exact S58O.construct H hnd col hcol1 hcol2
