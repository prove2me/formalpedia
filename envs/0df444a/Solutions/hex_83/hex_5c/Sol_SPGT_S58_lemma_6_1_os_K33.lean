-- Prove2me | solution 1 for SPGT.S58.lemma_6_1_os_K33
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:40:29.672628+00:00
-- url     : https://prove2.me/submissions/f73cebb6-e8ae-430d-8dae-6816f89f4876

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace SPGT.S61eL
open StrongPerfectGraph
section basics
variable {V : Type*}
theorem lt_of_get {l : List V} {t : ℕ} {y : V} (h : l[t]? = some y) : t < l.length := by
  by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; exact absurd h (by simp)
theorem mem_of_get {l : List V} {t : ℕ} {y : V} (h : l[t]? = some y) : y ∈ l :=
  List.mem_of_getElem? h
theorem nd_idx {l : List V} (hnd : l.Nodup) {a b : ℕ} {y : V} (ha : l[a]? = some y)
    (hb : l[b]? = some y) : a = b :=
  (List.getElem?_inj (lt_of_get ha) hnd).1 (ha.trans hb.symm)
theorem ip_adj {G : SimpleGraph V} {p : List V} (hp : Main.IsInducedPath G p) {a b : ℕ} {y z : V}
    (ha : p[a]? = some y) (hb : p[b]? = some z) : G.Adj y z ↔ (a + 1 = b ∨ b + 1 = a) := by
  have hal := lt_of_get ha
  have hbl := lt_of_get hb
  rw [List.getElem?_eq_getElem hal] at ha
  rw [List.getElem?_eq_getElem hbl] at hb
  have := hp.2.2 ⟨a, hal⟩ ⟨b, hbl⟩
  simp only [List.get_eq_getElem] at this
  rw [← Option.some_inj.mp ha, ← Option.some_inj.mp hb]
  exact this
theorem ip_of {G : SimpleGraph V} {p : List V} (hne : p ≠ []) (hnd : p.Nodup)
    (h : ∀ a b y z, p[a]? = some y → p[b]? = some z → (G.Adj y z ↔ (a + 1 = b ∨ b + 1 = a))) :
    Main.IsInducedPath G p := by
  refine ⟨hne, hnd, fun x y => ?_⟩
  simp only [List.get_eq_getElem]
  exact h x y _ _ (List.getElem?_eq_getElem x.2) (List.getElem?_eq_getElem y.2)
theorem ip_take {G : SimpleGraph V} {p : List V} (hp : Main.IsInducedPath G p) {n : ℕ} (hn : 1 ≤ n) :
    Main.IsInducedPath G (p.take n) := by
  refine ip_of ?_ (hp.2.1.sublist (List.take_sublist _ _)) ?_
  · intro h
    rw [List.take_eq_nil_iff] at h
    rcases h with h | h
    · omega
    · exact hp.1 h
  · intro a b y z ha hb
    rw [List.getElem?_take] at ha hb
    split_ifs at ha hb
    exact ip_adj hp ha hb
theorem ip_drop {G : SimpleGraph V} {p : List V} (hp : Main.IsInducedPath G p) {n : ℕ}
    (hn : n < p.length) : Main.IsInducedPath G (p.drop n) := by
  refine ip_of ?_ (hp.2.1.sublist (List.drop_sublist _ _)) ?_
  · intro h
    rw [List.drop_eq_nil_iff] at h
    omega
  · intro a b y z ha hb
    rw [List.getElem?_drop] at ha hb
    rw [ip_adj hp ha hb]
    omega
theorem ip_rev {G : SimpleGraph V} {p : List V} (hp : Main.IsInducedPath G p) :
    Main.IsInducedPath G p.reverse := by
  refine ip_of (by simpa using hp.1) (List.nodup_reverse.2 hp.2.1) ?_
  intro a b y z ha hb
  have hal := lt_of_get ha
  have hbl := lt_of_get hb
  simp only [List.length_reverse] at hal hbl
  rw [List.getElem?_reverse hal] at ha
  rw [List.getElem?_reverse hbl] at hb
  rw [ip_adj hp ha hb]
  omega
theorem ip_tail {G : SimpleGraph V} {v : V} {p : List V} (hp : Main.IsInducedPath G (v :: p))
    (hne : p ≠ []) : Main.IsInducedPath G p := by
  have := ip_drop hp (n := 1) (by simp; exact List.length_pos_iff.2 hne)
  simpa using this
theorem ip_head_adj {G : SimpleGraph V} {v : V} {p : List V} (hp : Main.IsInducedPath G (v :: p))
    {x : V} (hx : p.head? = some x) : G.Adj v x := by
  rw [List.head?_eq_getElem?] at hx
  exact (ip_adj hp (a := 0) (b := 1) (by simp) (by simpa using hx)).2 (Or.inl rfl)
theorem ip_head_nadj {G : SimpleGraph V} {v : V} {p : List V} (hp : Main.IsInducedPath G (v :: p))
    {x : V} (hx : x ∈ p) (hx' : p.head? ≠ some x) : ¬ G.Adj v x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [ip_adj hp (a := 0) (b := i + 1) (by simp) (by simp [List.getElem?_eq_getElem hi])]
  intro h
  rcases h with h | h
  · apply hx'
    have : i = 0 := by omega
    subst this
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi]
  · omega
theorem ip_cons {G : SimpleGraph V} {l : List V} {w : V} (h : Main.IsInducedPath G l)
    (hw : w ∉ l) (hadj : ∀ x ∈ l, G.Adj w x ↔ l.head? = some x) :
    Main.IsInducedPath G (w :: l) := by
  refine ip_of (by simp) (List.nodup_cons.2 ⟨hw, h.2.1⟩) ?_
  intro a b y z ha hb
  rcases a with _ | a <;> rcases b with _ | b
  · simp at ha hb; subst ha; subst hb; simp
  · simp at ha hb; subst ha
    rw [hadj z (mem_of_get hb), List.head?_eq_getElem?]
    constructor
    · intro h0
      have := nd_idx h.2.1 hb h0
      omega
    · intro h0
      have : b = 0 := by omega
      subst this; exact hb
  · simp at ha hb; subst hb
    rw [G.adj_comm, hadj y (mem_of_get ha), List.head?_eq_getElem?]
    constructor
    · intro h0
      have := nd_idx h.2.1 ha h0
      omega
    · intro h0
      have : a = 0 := by omega
      subst this; exact ha
  · simp at ha hb
    rw [ip_adj h ha hb]
    omega
theorem two_le_of_ne {l : List V} {x z : V} (hx : l.head? = some x) (hz : l.getLast? = some z)
    (hne : x ≠ z) : 2 ≤ l.length := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp at hx
  · simp at hx hz; exact absurd (hx.symm.trans hz) hne
  · simp
end basics
section lib3
variable {V : Type*} {G : SimpleGraph V}
theorem ip_snoc {l : List V} {w : V} (h : Main.IsInducedPath G l) (hw : w ∉ l)
    (hadj : ∀ x ∈ l, G.Adj x w ↔ l.getLast? = some x) : Main.IsInducedPath G (l ++ [w]) := by
  have := ip_rev (ip_cons (ip_rev h) (by simpa using hw) (fun x hx => by
    rw [List.head?_reverse, G.adj_comm]; exact hadj x (List.mem_reverse.1 hx)))
  simpa using this
theorem list_apex (hG : Main.IsBerge G) {L : List V} (hL : Main.IsInducedPath G L)
    (h3 : 3 ≤ L.length) {x z : V} (hx : L.head? = some x) (hz : L.getLast? = some z) {v : V}
    (hv : v ∉ L) (hadj : ∀ w ∈ L, (G.Adj v w ↔ w = x ∨ w = z)) : Even (L.length - 1) := by
  have hIP := SPGT.RR.IP_of_isInducedPath hL x
  have hmem : ∀ t, t ≤ L.length - 1 → L.getD t x ∈ L := by
    intro t ht
    rw [SPGT.RR.getD_eq_getElem' x (by omega)]
    exact List.getElem_mem _
  have hq0 : L.getD 0 x = x := by
    have := SPGT.RR.getElem?_getD_of_lt (l := L) (i := 0) x (by omega)
    rw [← List.head?_eq_getElem?, hx] at this
    exact (Option.some_inj.mp this).symm
  have hql : L.getD (L.length - 1) x = z := by
    have := SPGT.RR.getElem?_getD_of_lt (l := L) (i := L.length - 1) x (by omega)
    rw [← List.getLast?_eq_getElem?, hz] at this
    exact (Option.some_inj.mp this).symm
  refine SPGT.RR.apex_even hG.1 hIP (by omega) v ?_ ?_ ?_ ?_
  · intro t ht h
    exact hv (h ▸ hmem t ht)
  · rw [hq0, hadj x (by rw [← hq0]; exact hmem 0 (by omega))]
    exact Or.inl rfl
  · rw [hql, hadj z (by rw [← hql]; exact hmem _ le_rfl)]
    exact Or.inr rfl
  · intro t h0 hl hA
    rw [hadj _ (hmem t (by omega))] at hA
    rcases hA with hA | hA
    · have := hIP.inj t 0 (by omega) (by omega) (hA.trans hq0.symm)
      omega
    · have := hIP.inj t _ (by omega) le_rfl (hA.trans hql.symm)
      omega
end lib3
end SPGT.S61eL
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT
theorem S61e_ip_single {V : Type*} (G : SimpleGraph V) (w : V) : IsInducedPath G [w] := by
  refine ⟨by simp, by simp, ?_⟩
  intro i j
  fin_cases i; fin_cases j; simp
theorem S61e_ip_pair {V : Type*} (G : SimpleGraph V) (x y : V) (h : G.Adj x y) :
    IsInducedPath G [x, y] := by
  refine ⟨by simp, by simp [h.ne], ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h, h.symm]
def S61eP {V : Type*} (L : List V) (e₁ d₂ e₂ d₁ f₁ f₂ e₃ : V) : Fin 4 → Fin 4 → List V :=
  ![![[], L, [e₁, f₂], [d₂]], ![L.reverse, [], [d₁], [e₂, f₁]], ![[f₂, e₁], [d₁], [], [e₃]],
    ![[d₂], [f₁, e₂], [e₃], []]]
theorem S61e_cls {V : Type*} (L : List V) (e₁ d₂ e₂ d₁ f₁ f₂ e₃ : V) (u v : Fin 4) (y : V)
    (hy : y ∈ S61eP L e₁ d₂ e₂ d₁ f₁ f₂ e₃ u v) :
    (y ∈ L ∧ s(u, v) = s(0, 1)) ∨ (y = e₁ ∧ s(u, v) = s(0, 2)) ∨ (y = f₂ ∧ s(u, v) = s(0, 2)) ∨
    (y = d₂ ∧ s(u, v) = s(0, 3)) ∨ (y = d₁ ∧ s(u, v) = s(1, 2)) ∨ (y = e₂ ∧ s(u, v) = s(1, 3)) ∨
    (y = f₁ ∧ s(u, v) = s(1, 3)) ∨ (y = e₃ ∧ s(u, v) = s(2, 3)) := by
  fin_cases u <;> fin_cases v <;> simp [S61eP] at hy ⊢ <;> tauto
structure S61eCfg {V : Type*} (G : SimpleGraph V) (L : List V) (a z e₁ d₂ e₂ d₁ f₁ f₂ e₃ : V) : Prop where
  ne1L : e₁ ∉ L
  nd2L : d₂ ∉ L
  ne2L : e₂ ∉ L
  nd1L : d₁ ∉ L
  nf1L : f₁ ∉ L
  nf2L : f₂ ∉ L
  ne3L : e₃ ∉ L
  hL0 : L.head? = some a
  hLz : L.reverse.head? = some z
  qe1 : ∀ y ∈ L, (Gᶜ.Adj y e₁ ↔ y = a)
  qd2 : ∀ y ∈ L, (Gᶜ.Adj y d₂ ↔ y = a)
  qe2 : ∀ y ∈ L, (Gᶜ.Adj y e₂ ↔ y = z)
  qd1 : ∀ y ∈ L, (Gᶜ.Adj y d₁ ↔ y = z)
  qf1 : ∀ y ∈ L, ¬ Gᶜ.Adj y f₁
  qf2 : ∀ y ∈ L, ¬ Gᶜ.Adj y f₂
  qe3 : ∀ y ∈ L, ¬ Gᶜ.Adj y e₃
  D : e₁ ≠ d₂ ∧ e₁ ≠ e₂ ∧ e₁ ≠ d₁ ∧ e₁ ≠ f₁ ∧ e₁ ≠ f₂ ∧ e₁ ≠ e₃ ∧ d₂ ≠ e₂ ∧ d₂ ≠ d₁ ∧
      d₂ ≠ f₁ ∧ d₂ ≠ f₂ ∧ d₂ ≠ e₃ ∧ e₂ ≠ d₁ ∧ e₂ ≠ f₁ ∧ e₂ ≠ f₂ ∧ e₂ ≠ e₃ ∧ d₁ ≠ f₁ ∧
      d₁ ≠ f₂ ∧ d₁ ≠ e₃ ∧ f₁ ≠ f₂ ∧ f₁ ≠ e₃ ∧ f₂ ≠ e₃
  hadj : G.Adj e₁ d₁ ∧ G.Adj e₁ e₂ ∧ G.Adj e₁ f₁ ∧ G.Adj e₁ e₃ ∧ G.Adj f₂ d₂ ∧ G.Adj f₂ e₂ ∧
      G.Adj f₂ f₁ ∧ G.Adj d₂ d₁ ∧ G.Adj d₂ e₂ ∧ G.Adj d₁ f₁ ∧ G.Adj e₂ e₃
  c : Gᶜ.Adj e₁ d₂ ∧ Gᶜ.Adj e₁ f₂ ∧ Gᶜ.Adj d₂ f₁ ∧ Gᶜ.Adj d₂ e₃ ∧ Gᶜ.Adj e₂ d₁ ∧
      Gᶜ.Adj e₂ f₁ ∧ Gᶜ.Adj d₁ f₂ ∧ Gᶜ.Adj d₁ e₃ ∧ Gᶜ.Adj f₁ e₃ ∧ Gᶜ.Adj f₂ e₃
theorem S61e_disj {V : Type*} {G : SimpleGraph V} {L : List V} {a z e₁ d₂ e₂ d₁ f₁ f₂ e₃ : V}
    (cfg : S61eCfg G L a z e₁ d₂ e₂ d₁ f₁ f₂ e₃) (u v w x : Fin 4) (hne : s(u, v) ≠ s(w, x)) (y : V)
    (hy : y ∈ S61eP L e₁ d₂ e₂ d₁ f₁ f₂ e₃ u v) (hy' : y ∈ S61eP L e₁ d₂ e₂ d₁ f₁ f₂ e₃ w x) : False := by
  have h1 := S61e_cls L e₁ d₂ e₂ d₁ f₁ f₂ e₃ u v y hy
  have h2 := S61e_cls L e₁ d₂ e₂ d₁ f₁ f₂ e₃ w x y hy'
  obtain ⟨D1, D2, D3, D4, D5, D6, D7, D8, D9, D10, D11, D12, D13, D14, D15, D16, D17, D18, D19, D20, D21⟩ := cfg.D
  have := cfg.ne1L; have := cfg.nd2L; have := cfg.ne2L; have := cfg.nd1L; have := cfg.nf1L
  have := cfg.nf2L; have := cfg.ne3L
  rcases h1 with ⟨h1, s1⟩ | ⟨h1, s1⟩ | ⟨h1, s1⟩ | ⟨h1, s1⟩ | ⟨h1, s1⟩ | ⟨h1, s1⟩ | ⟨h1, s1⟩ | ⟨h1, s1⟩ <;>
  rcases h2 with ⟨h2, s2⟩ | ⟨h2, s2⟩ | ⟨h2, s2⟩ | ⟨h2, s2⟩ | ⟨h2, s2⟩ | ⟨h2, s2⟩ | ⟨h2, s2⟩ | ⟨h2, s2⟩ <;>
  first
    | exact hne (s1.trans s2.symm)
    | (subst h2; first | exact absurd h1 (by assumption) | exact absurd h1.symm (by assumption))
    | (subst h1; first | exact absurd h2 (by assumption) | exact absurd h2.symm (by assumption))
    | (rw [h1] at h2; first | exact absurd h2 (by assumption) | exact absurd h2.symm (by assumption))
theorem S61e_transport {W W' V : Type*} (J : SimpleGraph W) (J' : SimpleGraph W') (φ : J ≃g J')
    (G : SimpleGraph V) (P : W' → W' → List V) (hP : IsAppearance J' G P)
    (hO : IsOvershadowed J' G P) :
    ∃ R : W → W → List V, IsAppearance J G R ∧ IsOvershadowed J G R := by
  have hadj : ∀ u v, J.Adj u v ↔ J'.Adj (φ u) (φ v) := fun u v => φ.map_adj_iff.symm
  obtain ⟨h1, h2, h3, h4, col, h5⟩ := hP
  refine ⟨fun u v => P (φ u) (φ v), ⟨fun u v huv => h1 _ _ ((hadj u v).1 huv), ?_, ?_, ?_,
    ⟨col ∘ φ, fun u v huv => h5 _ _ ((hadj u v).1 huv)⟩⟩, ?_⟩
  · intro u v w x huv hwx hne
    refine h2 _ _ _ _ ((hadj _ _).1 huv) ((hadj _ _).1 hwx) ?_
    intro h
    apply hne
    have := congrArg (Sym2.map φ.symm) h
    simpa using this
  · intro u v w x huv hwx a b c d
    exact h3 _ _ _ _ ((hadj _ _).1 huv) ((hadj _ _).1 hwx) (φ.injective.ne a) (φ.injective.ne b)
      (φ.injective.ne c) (φ.injective.ne d)
  · intro u v w huv huw hvw
    exact h4 _ _ _ ((hadj _ _).1 huv) ((hadj _ _).1 huw) (φ.injective.ne hvw)
  · obtain ⟨c₁, c₂, hc, hod, h3', y, hy1, hy2⟩ := hO
    have hN : ∀ c, appN J (fun u v => P (φ u) (φ v)) (φ.symm c) = appN J' P c := by
      intro c
      ext x
      constructor
      · rintro ⟨u, hu, hh⟩
        refine ⟨φ u, ?_, ?_⟩
        · have := (hadj _ _).1 hu; simpa using this
        · simpa using hh
      · rintro ⟨u, hu, hh⟩
        refine ⟨φ.symm u, ?_, ?_⟩
        · rw [hadj]; simpa using hu
        · simpa using hh
    refine ⟨φ.symm c₁, φ.symm c₂, ?_, ?_, ?_, y, ?_, ?_⟩
    · rw [hadj]; simpa using hc
    · simpa using hod
    · simpa using h3'
    · rw [hN]; exact hy1
    · rw [hN]; exact hy2
def S61eKP {V : Type*} (L : List V) (r : Fin 3 → Fin 3 → V) : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 → List V
  | Sum.inl s, Sum.inr t => if s = 1 ∧ t = 0 then L.reverse else [r s t]
  | Sum.inr t, Sum.inl s => (if s = 1 ∧ t = 0 then L.reverse else [r s t]).reverse
  | _, _ => []
theorem S61e_K33app {V : Type*} (G : SimpleGraph V) (L : List V) (r : Fin 3 → Fin 3 → V)
    (q₁ q₂ : V) (hL : IsInducedPath Gᶜ L) (hlen : (L.length : ZMod 2) = 1)
    (h0 : L.head? = some q₁) (h1 : L.reverse.head? = some q₂)
    (F1 : ∀ s t, ¬ (s = 1 ∧ t = 0) → r s t ∉ L)
    (F2 : ∀ s t s' t', ¬ (s = 1 ∧ t = 0) → ¬ (s' = 1 ∧ t' = 0) →
      (Gᶜ.Adj (r s t) (r s' t') ↔ (s = s' ∨ t = t') ∧ ¬ (s = s' ∧ t = t')))
    (F3 : ∀ s t, ¬ (s = 1 ∧ t = 0) → ∀ y ∈ L,
      (Gᶜ.Adj y (r s t) ↔ (s = 1 ∧ y = q₂) ∨ (t = 0 ∧ y = q₁)))
    (Finj : ∀ s t s' t', ¬ (s = 1 ∧ t = 0) → ¬ (s' = 1 ∧ t' = 0) → r s t = r s' t' →
      s = s' ∧ t = t') :
    IsAppearance K33 Gᶜ (S61eKP L r) := by
  have F3' : ∀ s t, ¬ (s = 1 ∧ t = 0) → ∀ y ∈ L,
      (Gᶜ.Adj (r s t) y ↔ (s = 1 ∧ y = q₂) ∨ (t = 0 ∧ y = q₁)) := fun s t h y hy => by
    rw [SimpleGraph.adj_comm]; exact F3 s t h y hy
  have mem : ∀ s t y, y ∈ S61eKP L r (Sum.inl s) (Sum.inr t) →
      ((s = 1 ∧ t = 0) ∧ y ∈ L) ∨ (¬ (s = 1 ∧ t = 0) ∧ y = r s t) := by
    intro s t y hy
    simp only [S61eKP] at hy
    split_ifs at hy with h
    · exact Or.inl ⟨h, List.mem_reverse.1 hy⟩
    · exact Or.inr ⟨h, List.mem_singleton.1 hy⟩
  have mem' : ∀ s t y, y ∈ S61eKP L r (Sum.inr t) (Sum.inl s) →
      ((s = 1 ∧ t = 0) ∧ y ∈ L) ∨ (¬ (s = 1 ∧ t = 0) ∧ y = r s t) := by
    intro s t y hy
    apply mem
    simp only [S61eKP] at hy ⊢
    exact List.mem_reverse.1 hy
  have dis : ∀ s t s' t', s ≠ s' → t ≠ t' → ∀ y z,
      (((s = 1 ∧ t = 0) ∧ y ∈ L) ∨ (¬ (s = 1 ∧ t = 0) ∧ y = r s t)) →
      (((s' = 1 ∧ t' = 0) ∧ z ∈ L) ∨ (¬ (s' = 1 ∧ t' = 0) ∧ z = r s' t')) → ¬ Gᶜ.Adj y z := by
    intro s t s' t' hs ht y z hy hz
    rcases hy with ⟨⟨rfl, rfl⟩, hy⟩ | ⟨hst, rfl⟩ <;> rcases hz with ⟨⟨rfl, rfl⟩, hz⟩ | ⟨hst', rfl⟩
    · exact absurd rfl hs
    · rw [F3 s' t' hst' y hy]; rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact hs h.symm
      · exact ht h.symm
    · rw [F3' s t hst z hz]; rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact hs h
      · exact ht h
    · rw [F2 s t s' t' hst hst']; rintro ⟨h | h, -⟩
      · exact hs h
      · exact ht h
  refine ⟨?_, ?_, ?_, ?_, ⟨fun x => Sum.elim (fun _ => 0) (fun _ => 1) x, ?_⟩⟩
  · rintro (s | s) (t | t) huv <;> simp at huv
    · refine ⟨?_, ?_⟩
      · simp only [S61eKP]; split_ifs
        · exact SPGT.S61eL.ip_rev hL
        · exact S61e_ip_single _ _
      · simp only [S61eKP]
    · refine ⟨?_, ?_⟩
      · simp only [S61eKP]; split_ifs
        · simpa using hL
        · simpa using S61e_ip_single Gᶜ (r t s)
      · simp only [S61eKP, List.reverse_reverse]
  · rintro (s | s) (t | t) (w | w) (x | x) huv hwx hne y hy hy' <;> simp at huv hwx
    · rcases mem s t y hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases mem w x y hy' with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hne (by rw [h1.1, h1.2, h3.1, h3.2])
      · exact F1 w x h3 (h4 ▸ h2)
      · exact F1 s t h1 (h2 ▸ h4)
      · obtain ⟨rfl, rfl⟩ := Finj s t w x h1 h3 (h2.symm.trans h4); exact hne rfl
    · rcases mem s t y hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases mem' x w y hy' with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hne (by rw [h1.1, h1.2, h3.1, h3.2, Sym2.eq_swap])
      · exact F1 x w h3 (h4 ▸ h2)
      · exact F1 s t h1 (h2 ▸ h4)
      · obtain ⟨rfl, rfl⟩ := Finj s t x w h1 h3 (h2.symm.trans h4); exact hne Sym2.eq_swap
    · rcases mem' t s y hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases mem w x y hy' with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hne (by rw [h1.1, h1.2, h3.1, h3.2, Sym2.eq_swap])
      · exact F1 w x h3 (h4 ▸ h2)
      · exact F1 t s h1 (h2 ▸ h4)
      · obtain ⟨rfl, rfl⟩ := Finj t s w x h1 h3 (h2.symm.trans h4); exact hne Sym2.eq_swap
    · rcases mem' t s y hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases mem' x w y hy' with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hne (by rw [h1.1, h1.2, h3.1, h3.2])
      · exact F1 x w h3 (h4 ▸ h2)
      · exact F1 t s h1 (h2 ▸ h4)
      · obtain ⟨rfl, rfl⟩ := Finj t s x w h1 h3 (h2.symm.trans h4); exact hne rfl
  · rintro (s | s) (t | t) (w | w) (x | x) huv hwx a b c d y hy z hz <;> simp at huv hwx a b c d
    · exact dis s t w x a d y z (mem s t y hy) (mem w x z hz)
    · exact dis s t x w b c y z (mem s t y hy) (mem' x w z hz)
    · exact dis t s w x c b y z (mem' t s y hy) (mem w x z hz)
    · exact dis t s x w d a y z (mem' t s y hy) (mem' x w z hz)
  · rintro (s | s) (t | t) (w | w) huv huw hvw y hy z hz <;> simp at huv huw hvw
    · 
      have ht : t ≠ w := hvw
      have hh : ∀ t', (S61eKP L r (Sum.inl s) (Sum.inr t')).head? =
          if s = 1 ∧ t' = 0 then some q₂ else some (r s t') := by
        intro t'; simp only [S61eKP]; split_ifs <;> simp [h1]
      rw [hh t, hh w]
      rcases mem s t y hy with ⟨h1, h2⟩ | ⟨h1, rfl⟩ <;> rcases mem s w z hz with ⟨h3, h4⟩ | ⟨h3, rfl⟩
      · exact absurd (h1.2.trans h3.2.symm) ht
      · rw [if_pos h1, if_neg h3, F3 s w h3 y h2]
        simp [h1.1, eq_comm]
        intro hw; exact absurd (h1.2.trans hw.symm) ht
      · rw [if_neg h1, if_pos h3, F3' s t h1 z h4]
        simp [h3.1, eq_comm]
        intro ht0; exact absurd (ht0.trans h3.2.symm) ht
      · rw [if_neg h1, if_neg h3, F2 s t s w h1 h3]
        simp [ht]
    · have ht : t ≠ w := hvw
      have hh : ∀ t', (S61eKP L r (Sum.inr s) (Sum.inl t')).head? =
          if t' = 1 ∧ s = 0 then some q₁ else some (r t' s) := by
        intro t'; simp only [S61eKP]; split_ifs <;> simp [h0]
      rw [hh t, hh w]
      rcases mem' t s y hy with ⟨h1, h2⟩ | ⟨h1, rfl⟩ <;> rcases mem' w s z hz with ⟨h3, h4⟩ | ⟨h3, rfl⟩
      · exact absurd (h1.1.trans h3.1.symm) ht
      · rw [if_pos h1, if_neg h3, F3 w s h3 y h2]
        simp [h1.2, eq_comm]
        intro h; exact absurd (h1.1.trans h.symm) ht
      · rw [if_neg h1, if_pos h3, F3' t s h1 z h4]
        simp [h3.2, eq_comm]
        intro h; exact absurd (h.trans h3.1.symm) ht
      · rw [if_neg h1, if_neg h3, F2 t s w s h1 h3]
        simp [ht]
  · rintro (s | s) (t | t) huv <;> simp at huv
    · simp only [S61eKP, Sum.elim_inl, Sum.elim_inr]; split_ifs
      · simpa using hlen.symm
      · simp
    · simp only [S61eKP, Sum.elim_inl, Sum.elim_inr]; split_ifs
      · simpa using hlen.symm
      · simp
def S61e_cI : Fin 3 → Fin 3 → Fin 3 := ![![0, 2, 1], ![2, 1, 0], ![1, 0, 2]]
def S61e_cJ : Fin 3 → Fin 3 → Fin 3 := ![![0, 1, 2], ![2, 0, 1], ![1, 2, 0]]
theorem S61e_cD1 : ∀ s t s' t' : Fin 3,
    (((S61e_cI s t = S61e_cI s' t' ∨ S61e_cJ s t = S61e_cJ s' t') ∧
      ¬ (S61e_cI s t = S61e_cI s' t' ∧ S61e_cJ s t = S61e_cJ s' t')) ↔ (s ≠ s' ∧ t ≠ t')) := by
  decide
theorem S61e_cD2 : ∀ s t s' t' : Fin 3,
    ((S61e_cI s t = S61e_cI s' t' ∧ S61e_cJ s t = S61e_cJ s' t') ↔ (s = s' ∧ t = t')) := by
  decide
theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J : SimpleGraph W) (hJ : IsK33Graph J)
    (Q : List V) (hQ : IsInducedPath Gᶜ Q) (hQ3 : 3 ≤ Q.length) (hodd : Odd Q.length)
    (ε : Fin 3 → Fin 3 → V) (hinj : ∀ i j k l, ε i j = ε k l → i = k ∧ j = l)
    (hadj : ∀ i j k l, G.Adj (ε i j) (ε k l) ↔ (i = k ∨ j = l) ∧ ¬ (i = k ∧ j = l))
    (hX₁ : ∀ x ∈ [ε 0 0, ε 1 1], x ∉ Q ∧ (∀ y ∈ Q.tail, G.Adj x y) ∧ ∀ y ∈ Q.head?, ¬ G.Adj x y)
    (hX₂ : ∀ x ∈ [ε 0 1, ε 1 0], x ∉ Q ∧ (∀ y ∈ Q.dropLast, G.Adj x y) ∧ ∀ y ∈ Q.getLast?, ¬ G.Adj x y)
    (hX : ∀ x ∈ [ε 0 2, ε 1 2, ε 2 0, ε 2 1], x ∉ Q ∧ ∀ y ∈ Q, G.Adj x y) :
    ∃ R' : W → W → List V, IsAppearance J Gᶜ R' ∧ IsOvershadowed J Gᶜ R' := by
  classical
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hQ.1
  set z := (a :: t).getLast (by simp) with hz
  have hdl : (a :: t).dropLast ++ [z] = a :: t := List.dropLast_append_getLast _
  have hzl : (a :: t).getLast? = some z := List.getLast?_eq_some_getLast (by simp)
  have hca : ∀ x y : V, Gᶜ.Adj x y ↔ x ≠ y ∧ ¬ G.Adj x y := fun x y => SimpleGraph.compl_adj G x y
  have X1q : ∀ x ∈ [ε 0 0, ε 1 1], x ∉ a :: t ∧ ∀ y ∈ a :: t, (Gᶜ.Adj y x ↔ y = a) := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hX₁ x hx
    refine ⟨h1, fun y hy => ?_⟩
    rw [SimpleGraph.adj_comm, hca]
    constructor
    · rintro ⟨-, hn⟩
      rcases List.mem_cons.1 hy with h | h
      · exact h
      · exact absurd (h2 y h) hn
    · rintro rfl
      exact ⟨fun h => h1 (h ▸ hy), h3 _ rfl⟩
  have X2q : ∀ x ∈ [ε 0 1, ε 1 0], x ∉ a :: t ∧ ∀ y ∈ a :: t, (Gᶜ.Adj y x ↔ y = z) := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hX₂ x hx
    refine ⟨h1, fun y hy => ?_⟩
    rw [SimpleGraph.adj_comm, hca]
    constructor
    · rintro ⟨-, hn⟩
      rw [← hdl] at hy
      rcases List.mem_append.1 hy with h | h
      · exact absurd (h2 y h) hn
      · simpa using h
    · rintro rfl
      exact ⟨fun h => h1 (h ▸ (List.getLast_mem _)), h3 _ hzl⟩
  have X0q : ∀ x ∈ [ε 0 2, ε 1 2, ε 2 0, ε 2 1], x ∉ a :: t ∧ ∀ y ∈ a :: t, ¬ Gᶜ.Adj y x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hX x hx
    exact ⟨h1, fun y hy h => ((hca x y).1 h.symm).2 (h2 y hy)⟩
  have hL0 : (a :: t).head? = some a := rfl
  have hLz : (a :: t).reverse.head? = some z := by rw [List.head?_reverse]; exact hzl
  have hlen : ((a :: t).length : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.2 hodd
  have hL3 : 3 ≤ (a :: t).length := hQ3
  have zc : ∀ i j, (i = 0 ∨ i = 1) → (j = 0 ∨ j = 1) → Gᶜ.Adj (ε 2 2) (ε i j) := by
    intro i j hi hj
    rw [hca, hadj]
    refine ⟨fun h => ?_, ?_⟩
    · have := (hinj _ _ _ _ h).1; rcases hi with rfl | rfl <;> simp at this
    · rintro ⟨h | h, -⟩ <;> [rcases hi with rfl | rfl; rcases hj with rfl | rfl] <;> simp at h
  clear_value z
  clear hz hdl hzl hX₁ hX₂ hX
  generalize hLdef : a :: t = L at *
  let r : Fin 3 → Fin 3 → V := fun s t => ε (S61e_cI s t) (S61e_cJ s t)
  have F2 : ∀ s t s' t', ¬ (s = 1 ∧ t = 0) → ¬ (s' = 1 ∧ t' = 0) →
      (Gᶜ.Adj (r s t) (r s' t') ↔ (s = s' ∨ t = t') ∧ ¬ (s = s' ∧ t = t')) := by
    intro s t s' t' _ _
    simp only [r]
    rw [hca, hadj, S61e_cD1]
    have := S61e_cD2 s t s' t'
    have hi := hinj (S61e_cI s t) (S61e_cJ s t) (S61e_cI s' t') (S61e_cJ s' t')
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, fun h => h1 ?_⟩
      · by_contra hc; push_neg at hc; exact h2 hc
      · rw [(this.2 h).1, (this.2 h).2]
    · rintro ⟨h1, h2⟩
      refine ⟨fun h => h2 (this.1 (hi h)), ?_⟩
      rintro ⟨hs, ht⟩
      rcases h1 with h | h
      · exact hs h
      · exact ht h
  have Finj : ∀ s t s' t', ¬ (s = 1 ∧ t = 0) → ¬ (s' = 1 ∧ t' = 0) → r s t = r s' t' →
      s = s' ∧ t = t' := fun s t s' t' _ _ h => (S61e_cD2 s t s' t').1 (hinj _ _ _ _ h)
  obtain ⟨n00, q00⟩ := X1q (ε 0 0) (by simp)
  obtain ⟨n11, q11⟩ := X1q (ε 1 1) (by simp)
  obtain ⟨n01, q01⟩ := X2q (ε 0 1) (by simp)
  obtain ⟨n10, q10⟩ := X2q (ε 1 0) (by simp)
  obtain ⟨n02, q02⟩ := X0q (ε 0 2) (by simp)
  obtain ⟨n12, q12⟩ := X0q (ε 1 2) (by simp)
  obtain ⟨n20, q20⟩ := X0q (ε 2 0) (by simp)
  obtain ⟨n21, q21⟩ := X0q (ε 2 1) (by simp)
  have F1 : ∀ s t, ¬ (s = 1 ∧ t = 0) → r s t ∉ L := by
    intro s t h
    fin_cases s <;> fin_cases t <;> simp [r, S61e_cI, S61e_cJ] at h ⊢ <;> assumption
  have F3 : ∀ s t, ¬ (s = 1 ∧ t = 0) → ∀ y ∈ L,
      (Gᶜ.Adj y (r s t) ↔ (s = 1 ∧ y = z) ∨ (t = 0 ∧ y = a)) := by
    intro s t h y hy
    fin_cases s <;> fin_cases t <;> simp [r, S61e_cI, S61e_cJ] at h ⊢
    · exact q00 y hy
    · simpa using q21 y hy
    · simpa using q12 y hy
    · exact q10 y hy
    · exact q01 y hy
    · exact q11 y hy
    · simpa using q02 y hy
    · simpa using q20 y hy
  have hP := S61e_K33app G L r a z hQ hlen hL0 hLz F1 F2 F3 Finj
  have hO : IsOvershadowed K33 Gᶜ (S61eKP L r) := by
    refine ⟨Sum.inl 1, Sum.inr 0, by simp, ?_, ?_, ε 2 2, ?_, ?_⟩
    · simp only [S61eKP, and_self, if_true, List.length_reverse]
      exact ZMod.natCast_eq_one_iff_odd.1 hlen
    · simpa [S61eKP] using hL3
    · refine (Set.ncard_le_ncard (t := {z}) ?_ (Set.finite_singleton z)).trans (by simp)
      rintro x ⟨⟨u, hu, hh⟩, hn⟩
      rcases u with u | u
      · simp at hu
      · fin_cases u <;> simp [S61eKP, r, S61e_cI, S61e_cJ] at hh ⊢
        · rw [List.head?_reverse] at hLz; rw [hLz] at hh; exact (Option.some_inj.1 hh).symm
        · exact absurd (hh ▸ zc 1 0 (by simp) (by simp)) hn
        · exact absurd (hh ▸ zc 0 1 (by simp) (by simp)) hn
    · refine (Set.ncard_le_ncard (t := {a}) ?_ (Set.finite_singleton a)).trans (by simp)
      rintro x ⟨⟨u, hu, hh⟩, hn⟩
      rcases u with u | u
      · fin_cases u <;> simp [S61eKP, r, S61e_cI, S61e_cJ] at hh ⊢
        · exact absurd (hh ▸ zc 0 0 (by simp) (by simp)) hn
        · rw [hL0] at hh; exact (Option.some_inj.1 hh).symm
        · exact absurd (hh ▸ zc 1 1 (by simp) (by simp)) hn
      · simp at hu
  obtain ⟨φ⟩ := hJ
  exact S61e_transport J K33 φ Gᶜ _ hP hO
