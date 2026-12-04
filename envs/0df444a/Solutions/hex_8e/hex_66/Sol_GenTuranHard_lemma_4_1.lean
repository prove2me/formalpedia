-- Prove2me | solution 1 for GenTuranHard.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:27:17.618714+00:00
-- url     : https://prove2.me/submissions/5478d226-319f-40be-b8cc-747d521d5e73

import Mathlib
import Definitions.hex_88.hex_a6.Def_GenTuranHard_leafAdd
import Definitions.hex_5f.hex_e3.Def_GenTuranHard_quotGraph


open GenTuranHard

namespace GenTuranHardAux41

variable (G : FinGraph) (x : ℕ)

lemma leafAdd_adj (a b : Fin (leafAdd x G).1) :
    (leafAdd x G).2.Adj a b ↔
      (∃ (ha : a.val < G.1) (hb : b.val < G.1), G.2.Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩) ∨
      (a.val < G.1 ∧ G.1 ≤ b.val ∧ (b.val - G.1) / x = a.val) ∨
      (b.val < G.1 ∧ G.1 ≤ a.val ∧ (a.val - G.1) / x = b.val) := by
  refine (SimpleGraph.fromRel_adj _ _ _).trans ?_
  constructor
  · rintro ⟨-, (⟨ha, hb, h⟩ | h) | (⟨ha, hb, h⟩ | h)⟩
    · exact Or.inl ⟨ha, hb, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl ⟨hb, ha, h.symm⟩
    · exact Or.inr (Or.inr h)
  · rintro (⟨ha, hb, h⟩ | h | h)
    · exact ⟨fun e => by subst e; exact G.2.irrefl h, Or.inl (Or.inl ⟨ha, hb, h⟩)⟩
    · exact ⟨fun e => by subst e; omega, Or.inl (Or.inr h)⟩
    · exact ⟨fun e => by subst e; omega, Or.inr (Or.inr h)⟩


/-- Projection of a vertex of `L_x(G)` to `G`: itself, or the anchor of a leaf. -/
def proj (b : Fin (leafAdd x G).1) : Fin G.1 :=
  if h : b.val < G.1 then ⟨b.val, h⟩ else ⟨(b.val - G.1) / x, by
    have hb : b.val < G.1 + G.1 * x := b.2
    rcases Nat.eq_zero_or_pos x with h0 | hx
    · subst h0; simp at hb; omega
    · exact (Nat.div_lt_iff_lt_mul hx).2 (by omega)⟩

def idx (hx : 0 < x) (b : Fin (leafAdd x G).1) : Fin x := ⟨(b.val - G.1) % x, Nat.mod_lt _ hx⟩

def mk (g : Fin G.1) (c : Fin x) : Fin (leafAdd x G).1 :=
  ⟨G.1 + g.val * x + c.val, by
    show G.1 + g.val * x + c.val < G.1 + G.1 * x
    have : g.val * x + x ≤ G.1 * x := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ g.2
    omega⟩

def emb (g : Fin G.1) : Fin (leafAdd x G).1 :=
  ⟨g.val, by show g.val < G.1 + G.1 * x; omega⟩

lemma mk_ge (g : Fin G.1) (c : Fin x) : G.1 ≤ (mk G x g c).val := by
  simp [mk]; omega

lemma proj_mk (g : Fin G.1) (c : Fin x) : proj G x (mk G x g c) = g := by
  have hx : 0 < x := Nat.pos_of_ne_zero (fun h => by subst h; exact c.elim0)
  unfold proj
  rw [dif_neg (by have := mk_ge G x g c; omega)]
  ext
  simp only [mk]
  rw [show G.1 + g.val * x + c.val - G.1 = c.val + g.val * x by omega,
    Nat.add_mul_div_right _ _ hx, Nat.div_eq_of_lt c.2]
  simp

lemma idx_mk (hx : 0 < x) (g : Fin G.1) (c : Fin x) : idx G x hx (mk G x g c) = c := by
  ext
  simp only [idx, mk]
  rw [show G.1 + g.val * x + c.val - G.1 = c.val + g.val * x by omega,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.2]

lemma proj_emb (g : Fin G.1) : proj G x (emb G x g) = g := by
  unfold proj; rw [dif_pos (by simp [emb])]; rfl

lemma mk_proj_idx (hx : 0 < x) (b : Fin (leafAdd x G).1) (hb : G.1 ≤ b.val) :
    mk G x (proj G x b) (idx G x hx b) = b := by
  unfold proj; rw [dif_neg (by omega)]
  ext
  simp only [mk, idx]
  have := Nat.div_add_mod' (b.val - G.1) x
  omega

lemma emb_proj (b : Fin (leafAdd x G).1) (hb : b.val < G.1) : emb G x (proj G x b) = b := by
  unfold proj; rw [dif_pos hb]; rfl

lemma adj_iff (a b : Fin (leafAdd x G).1) :
    (leafAdd x G).2.Adj a b ↔
      (a.val < G.1 ∧ b.val < G.1 ∧ G.2.Adj (proj G x a) (proj G x b)) ∨
      (a.val < G.1 ∧ G.1 ≤ b.val ∧ proj G x b = proj G x a) ∨
      (b.val < G.1 ∧ G.1 ≤ a.val ∧ proj G x a = proj G x b) := by
  rw [leafAdd_adj]
  constructor
  · rintro (⟨ha, hb, h⟩ | ⟨ha, hb, h⟩ | ⟨hb, ha, h⟩)
    · left; unfold proj; rw [dif_pos ha, dif_pos hb]; exact ⟨ha, hb, h⟩
    · right; left; refine ⟨ha, hb, ?_⟩
      unfold proj; rw [dif_pos ha, dif_neg (by omega)]; ext; exact h
    · right; right; refine ⟨hb, ha, ?_⟩
      unfold proj; rw [dif_pos hb, dif_neg (by omega)]; ext; exact h
  · rintro (⟨ha, hb, h⟩ | ⟨ha, hb, h⟩ | ⟨hb, ha, h⟩)
    · left; unfold proj at h; rw [dif_pos ha, dif_pos hb] at h; exact ⟨ha, hb, h⟩
    · right; left; refine ⟨ha, hb, ?_⟩
      unfold proj at h; rw [dif_pos ha, dif_neg (by omega)] at h; exact congrArg Fin.val h
    · right; right; refine ⟨hb, ha, ?_⟩
      unfold proj at h; rw [dif_pos hb, dif_neg (by omega)] at h; exact congrArg Fin.val h


variable (Q : FinGraph)

def leafSet (φ : Q.2 →g (leafAdd x G).2) : Finset (Fin Q.1) :=
  Finset.univ.filter (fun v => G.1 ≤ (φ v).val)

def Good (I : Finset (Fin Q.1)) (g : Fin Q.1 → Fin G.1) : Prop :=
  ∀ u w, Q.2.Adj u w → (u ∉ I → w ∉ I → G.2.Adj (g u) (g w)) ∧ (u ∈ I → w ∉ I → g w = g u)

lemma mem_leafSet (φ : Q.2 →g (leafAdd x G).2) (v : Fin Q.1) :
    v ∈ leafSet G x Q φ ↔ G.1 ≤ (φ v).val := by
  simp [leafSet]

lemma good_of (φ : Q.2 →g (leafAdd x G).2) : Good G Q (leafSet G x Q φ) (fun v => proj G x (φ v)) := by
  intro u w huw
  have h := (adj_iff G x _ _).1 (φ.map_rel huw)
  simp only [mem_leafSet] at *
  constructor
  · intro hu hw
    rcases h with h | h | h
    · exact h.2.2
    · omega
    · omega
  · intro hu hw
    rcases h with h | h | h
    · omega
    · omega
    · exact h.2.2.symm

def build (I : Finset (Fin Q.1)) (hI : Q.2.IsIndepSet (I : Set (Fin Q.1)))
    (g : {g // Good G Q I g}) (c : I → Fin x) : Q.2 →g (leafAdd x G).2 where
  toFun v := if h : v ∈ I then mk G x (g.1 v) (c ⟨v, h⟩) else emb G x (g.1 v)
  map_rel' := by
    intro u w huw
    have pj : ∀ v, proj G x (if h : v ∈ I then mk G x (g.1 v) (c ⟨v, h⟩) else emb G x (g.1 v))
        = g.1 v := by
      intro v; split_ifs
      · exact proj_mk G x _ _
      · exact proj_emb G x _
    have lt : ∀ v, v ∉ I → (if h : v ∈ I then mk G x (g.1 v) (c ⟨v, h⟩) else emb G x (g.1 v)).val
        < G.1 := by
      intro v hv; rw [dif_neg hv]; exact (g.1 v).2
    have ge : ∀ v, v ∈ I → G.1 ≤
        (if h : v ∈ I then mk G x (g.1 v) (c ⟨v, h⟩) else emb G x (g.1 v)).val := by
      intro v hv; rw [dif_pos hv]; exact mk_ge G x _ _
    rw [adj_iff, pj, pj]
    by_cases hu : u ∈ I <;> by_cases hw : w ∈ I
    · exact absurd huw (hI hu hw (Q.2.ne_of_adj huw))
    · exact Or.inr (Or.inr ⟨lt w hw, ge u hu, ((g.2 u w huw).2 hu hw).symm⟩)
    · exact Or.inr (Or.inl ⟨lt u hu, ge w hw, ((g.2 w u huw.symm).2 hw hu).symm⟩)
    · exact Or.inl ⟨lt u hu, lt w hw, (g.2 u w huw).1 hu hw⟩

lemma build_apply (I : Finset (Fin Q.1)) (hI : Q.2.IsIndepSet (I : Set (Fin Q.1)))
    (g : {g // Good G Q I g}) (c : I → Fin x) (v : Fin Q.1) :
    build G x Q I hI g c v = if h : v ∈ I then mk G x (g.1 v) (c ⟨v, h⟩) else emb G x (g.1 v) :=
  rfl

lemma leafSet_build (I : Finset (Fin Q.1)) (hI : Q.2.IsIndepSet (I : Set (Fin Q.1)))
    (g : {g // Good G Q I g}) (c : I → Fin x) : leafSet G x Q (build G x Q I hI g c) = I := by
  ext v
  rw [mem_leafSet, build_apply]
  by_cases hv : v ∈ I
  · simp only [hv, dif_pos]; exact iff_of_true (mk_ge G x _ _) trivial
  · rw [dif_neg hv]
    exact iff_of_false (by simp [emb]) hv

def equiv1 (hx : 0 < x) (I : Finset (Fin Q.1)) (hI : Q.2.IsIndepSet (I : Set (Fin Q.1))) :
    {φ : Q.2 →g (leafAdd x G).2 // leafSet G x Q φ = I} ≃ {g // Good G Q I g} × (I → Fin x) where
  toFun φ := (⟨fun v => proj G x (φ.1 v), by have h := good_of G x Q φ.1; rwa [φ.2] at h⟩, fun v => idx G x hx (φ.1 v))
  invFun p := ⟨build G x Q I hI p.1 p.2, leafSet_build G x Q I hI p.1 p.2⟩
  left_inv φ := by
    obtain ⟨φ, hφ⟩ := φ
    apply Subtype.ext
    ext1 v
    simp only [build_apply]
    by_cases hv : v ∈ I
    · rw [dif_pos hv]
      exact mk_proj_idx G x hx _ (by rw [← mem_leafSet, hφ]; exact hv)
    · rw [dif_neg hv]
      exact emb_proj G x _ (by
        have : ¬ G.1 ≤ (φ v).val := by rw [← mem_leafSet, hφ]; exact hv
        omega)
  right_inv p := by
    obtain ⟨⟨g, hg⟩, c⟩ := p
    simp only [build_apply]
    refine Prod.ext (Subtype.ext ?_) ?_
    · funext v
      dsimp only
      split_ifs
      · exact proj_mk G x _ _
      · exact proj_emb G x _
    · funext v
      dsimp only
      rw [dif_pos v.2]
      exact idx_mk G x hx _ _


abbrev Cls (I : Finset (Fin Q.1)) := Quotient (Relation.EqvGen.setoid (quotRel Q I))

lemma good_const (I : Finset (Fin Q.1)) (g : {g // Good G Q I g}) (a b : {v : Fin Q.1 // v ∉ I})
    (h : Relation.EqvGen (quotRel Q I) a b) : g.1 a.1 = g.1 b.1 := by
  induction h with
  | rel a b hr =>
    obtain ⟨v, hv, ha, hb⟩ := hr
    exact ((g.2 v a.1 ha).2 hv a.2).trans ((g.2 v b.1 hb).2 hv b.2).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

def toQ (I : Finset (Fin Q.1)) (g : {g // Good G Q I g}) : quotAdj Q I →g G.2 where
  toFun
    | Sum.inl A => Quotient.lift (fun a => g.1 a.1) (fun a b h => good_const G Q I g a b h) A
    | Sum.inr v => g.1 v.1
  map_rel' := by
    intro X Y hXY
    match X, Y, hXY with
    | Sum.inl _, Sum.inl _, ⟨_, a, b, ha, hb, hab⟩ =>
      subst ha hb
      exact (g.2 a.1 b.1 hab).1 a.2 b.2
    | Sum.inl _, Sum.inr _, h => exact h.elim
    | Sum.inr _, _, h => exact h.elim

lemma cls_color (hQ : Q.2.IsBipartite) (I : Finset (Fin Q.1)) (u w : {v : Fin Q.1 // v ∉ I})
    (huw : Q.2.Adj u.1 w.1) :
    (Quotient.mk _ u : Cls Q I) ≠ Quotient.mk _ w := by
  obtain ⟨c⟩ := hQ
  have hcl : ∀ a b : {v : Fin Q.1 // v ∉ I},
      Relation.EqvGen (quotRel Q I) a b → c a.1 = c b.1 := by
    intro a b h
    induction h with
    | rel x y hr =>
      obtain ⟨v, -, hx, hy⟩ := hr
      have h1 := c.valid hx
      have h2 := c.valid hy
      omega
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  intro h
  exact c.valid huw (hcl u w (Quotient.exact h))

open Classical in
noncomputable def ofQgfun (I : Finset (Fin Q.1)) (hI : Q.2.IsIndepSet (I : Set (Fin Q.1))) (h : quotAdj Q I →g G.2) (v : Fin Q.1) : Fin G.1 :=
  if hv : v ∈ I then
    (if hn : ∃ w, Q.2.Adj v w then h (Sum.inl (Quotient.mk _ ⟨hn.choose, fun hw => hI hv hw (Q.2.ne_of_adj hn.choose_spec) hn.choose_spec⟩))
      else h (Sum.inr ⟨v, hv, fun w hw => hn ⟨w, hw⟩⟩))
  else h (Sum.inl (Quotient.mk _ ⟨v, hv⟩))


lemma ofQgfun_good (hQ : Q.2.IsBipartite) (I : Finset (Fin Q.1))
    (hI : Q.2.IsIndepSet (I : Set (Fin Q.1))) (h : quotAdj Q I →g G.2) :
    Good G Q I (ofQgfun G Q I hI h) := by
  intro u w huw
  constructor
  · intro hu hw
    simp only [ofQgfun, dif_neg hu, dif_neg hw]
    exact h.map_rel ⟨cls_color Q hQ I ⟨u, hu⟩ ⟨w, hw⟩ huw, ⟨u, hu⟩, ⟨w, hw⟩, rfl, rfl, huw⟩
  · intro hu hw
    have hn : ∃ w, Q.2.Adj u w := ⟨w, huw⟩
    simp only [ofQgfun, dif_neg hw, dif_pos hu, dif_pos hn]
    congr 2
    exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨u, hu, huw, hn.choose_spec⟩)

noncomputable def equiv2 (hQ : Q.2.IsBipartite) (I : Finset (Fin Q.1))
    (hI : Q.2.IsIndepSet (I : Set (Fin Q.1))) :
    {g // Good G Q I g} ≃ (quotAdj Q I →g G.2) where
  toFun g := toQ G Q I g
  invFun h := ⟨ofQgfun G Q I hI h, ofQgfun_good G Q hQ I hI h⟩
  left_inv g := by
    obtain ⟨g, hg⟩ := g
    apply Subtype.ext
    funext v
    by_cases hv : v ∈ I
    · by_cases hn : ∃ w, Q.2.Adj v w
      · simp only [ofQgfun, dif_pos hv, dif_pos hn]
        exact ((hg v _ hn.choose_spec).2 hv
          (fun hw => hI hv hw (Q.2.ne_of_adj hn.choose_spec) hn.choose_spec))
      · simp only [ofQgfun, dif_pos hv, dif_neg hn]
        rfl
    · simp only [ofQgfun, dif_neg hv]
      rfl
  right_inv h := by
    apply RelHom.ext
    intro X
    rcases X with A | v
    · induction A using Quotient.inductionOn with
      | h a =>
        show ofQgfun G Q I hI h a.1 = _
        simp only [ofQgfun, dif_neg a.2]
    · have hn : ¬ ∃ w, Q.2.Adj v.1 w := fun ⟨w, hw⟩ => v.2.2 w hw
      show ofQgfun G Q I hI h v.1 = _
      simp only [ofQgfun, dif_pos v.2.1, dif_neg hn]


lemma homCount_quot (I : Finset (Fin Q.1)) :
    homCount (quotGraph Q I).2 G.2 = Nat.card (quotAdj Q I →g G.2) := by
  let e := SimpleGraph.Iso.comap (Fintype.equivFin (QuotV Q I)).symm (quotAdj Q I)
  exact Nat.card_congr
    { toFun := fun f => f.comp e.symm.toHom
      invFun := fun f => f.comp e.toHom
      left_inv := fun f => by
        apply RelHom.ext; intro v; exact congrArg f (e.symm_apply_apply v)
      right_inv := fun f => by
        apply RelHom.ext; intro v; exact congrArg f (e.apply_symm_apply v) }

open scoped Classical in
lemma card_fiber (hQ : Q.2.IsBipartite) (hx : 0 < x) (I : Finset (Fin Q.1)) :
    Nat.card {φ : Q.2 →g (leafAdd x G).2 // leafSet G x Q φ = I} =
      if Q.2.IsIndepSet (I : Set (Fin Q.1)) then x ^ I.card * homCount (quotGraph Q I).2 G.2
      else 0 := by
  split_ifs with hI
  · rw [Nat.card_congr (equiv1 G x Q hx I hI), Nat.card_prod, Nat.card_fun,
      Nat.card_congr (equiv2 G Q hQ I hI), homCount_quot]
    simp [mul_comm]
  · rw [Nat.card_eq_zero]
    left
    refine ⟨fun ⟨φ, hφ⟩ => hI ?_⟩
    intro u hu w hw hne huw
    rw [Finset.mem_coe, ← hφ, mem_leafSet] at hu hw
    rcases (adj_iff G x _ _).1 (φ.map_rel huw) with h | h | h <;> omega

end GenTuranHardAux41

open GenTuranHardAux41 in
open scoped Classical in
theorem solution (G Q : FinGraph) (hQ : Q.2.IsBipartite) (x : ℕ) (hx : 0 < x) :
    homCount Q.2 (leafAdd x G).2 =
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin Q.1))).filter
          (fun I : Finset (Fin Q.1) => Q.2.IsIndepSet (↑I : Set (Fin Q.1))),
        x ^ Finset.card I * homCount (quotGraph Q I).2 G.2 := by
  classical
  rw [Finset.sum_filter]
  unfold homCount
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (leafSet G x Q)), Nat.card_sigma]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  rw [card_fiber G x Q hQ hx I]
  unfold homCount
  congr
