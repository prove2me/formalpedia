-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.swap_structure_flow
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:35:43.334168+00:00
-- url     : https://prove2.me/submissions/bcef2262-7ac5-48b6-b1a4-f6ecfdc54118

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows

open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace SSF

variable {n m : ℕ}

def Rel (G : Graph n m) (T : Finset (Fin m)) (x y : Fin n) : Prop :=
  ∃ a ∈ T, G.tail a = x ∧ G.head a = y

structure TP (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) : Prop where
  sub : T ⊆ G.arcs
  noroot : ∀ a ∈ T, G.head a ≠ r
  uniq : ∀ v, v ≠ r → ∃! a, a ∈ T ∧ G.head a = v
  reach : ∀ v, Relation.ReflTransGen (Rel G T) r v

lemma tp_of {G : Graph n m} {r : Fin n} {T : Finset (Fin m)} (h : IsTree G r T) : TP G r T := by
  obtain ⟨A, hv, hr, ha⟩ := h
  subst hr ha
  refine ⟨A.arcs_subset, A.root_inDeg, fun v hv' => A.inDeg_one v (by simp [hv]) hv', fun v => ?_⟩
  exact A.reach v (by simp [hv])

variable {G : Graph n m} {r : Fin n} {T : Finset (Fin m)}

lemma TP.eq_of_head (h : TP G r T) {a b : Fin m} (ha : a ∈ T) (hb : b ∈ T)
    (hab : G.head a = G.head b) : a = b := by
  obtain ⟨c, _, hc⟩ := h.uniq (G.head a) (h.noroot a ha)
  exact (hc a ⟨ha, rfl⟩).trans (hc b ⟨hb, hab.symm⟩).symm

lemma TP.not_cyc (h : TP G r T) (x : Fin n) : ¬ Relation.TransGen (Rel G T) x x := by
  have key : ∀ x, Relation.TransGen (Rel G T) x x →
      x ≠ r ∧ ∃ a ∈ T, G.head a = x ∧ Relation.TransGen (Rel G T) (G.tail a) (G.tail a) := by
    intro x hx
    obtain ⟨y, hxy, a, ha, hay, hax⟩ := Relation.TransGen.tail'_iff.1 hx
    refine ⟨fun hxr => h.noroot a ha (hax.trans hxr), a, ha, hax, ?_⟩
    rw [hay]
    exact Relation.TransGen.head' ⟨a, ha, hay, hax⟩ hxy
  have : ∀ u, Relation.ReflTransGen (Rel G T) r u → ¬ Relation.TransGen (Rel G T) u u := by
    intro u hu
    induction hu with
    | refl => intro hc; exact (key r hc).1 rfl
    | @tail s t _ hst ih =>
      obtain ⟨a, ha, has, hat⟩ := hst
      intro hc
      obtain ⟨_, b, hb, hbt, hcb⟩ := key t hc
      have : a = b := h.eq_of_head ha hb (hat.trans hbt.symm)
      subst this
      rw [has] at hcb
      exact ih hcb
  exact this x (h.reach x)

lemma TP.antisymm (h : TP G r T) {x y : Fin n} (hxy : Relation.ReflTransGen (Rel G T) x y)
    (hyx : Relation.ReflTransGen (Rel G T) y x) : x = y := by
  by_contra hne
  rcases Relation.ReflTransGen.cases_head hxy with h1 | ⟨c, hxc, hcy⟩
  · exact hne h1
  · exact h.not_cyc x (Relation.TransGen.head' hxc (hcy.trans hyx))

def Sub (G : Graph n m) (T : Finset (Fin m)) (c u : Fin n) : Prop :=
  Relation.ReflTransGen (Rel G T) c u

lemma TP.not_sub_root (h : TP G r T) {c : Fin n} (hc : c ≠ r) : ¬ Sub G T c r := by
  intro hs
  rcases Relation.ReflTransGen.cases_tail hs with h1 | ⟨z, _, a, ha, _, har⟩
  · exact hc h1.symm
  · exact h.noroot a ha har

lemma TP.sub_step_iff (h : TP G r T) {f e : Fin m} (hf : f ∈ T) (he : e ∈ T) (hne : e ≠ f) :
    Sub G T (G.head f) (G.tail e) ↔ Sub G T (G.head f) (G.head e) := by
  constructor
  · intro hs; exact hs.tail ⟨e, he, rfl, rfl⟩
  · intro hs
    rcases Relation.ReflTransGen.cases_tail hs with h1 | ⟨z, hz, a, ha, haz, hae⟩
    · exact absurd (h.eq_of_head he hf h1) hne
    · have : a = e := h.eq_of_head ha he hae
      subst this
      rw [haz]; exact hz

lemma TP.ureach_sub (h : TP G r T) {f : Fin m} (hf : f ∈ T) {u v : Fin n}
    (huv : UndirectedReach G (T.erase f) u v) :
    (Sub G T (G.head f) u ↔ Sub G T (G.head f) v) := by
  induction huv with
  | refl => exact Iff.rfl
  | @tail s t _ hst ih =>
    obtain ⟨e, he, hst⟩ := hst
    have hne : e ≠ f := Finset.ne_of_mem_erase he
    have heT : e ∈ T := Finset.mem_of_mem_erase he
    have := h.sub_step_iff hf heT hne
    rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ih, ← h1, ← h2]; exact this
    · rw [ih, ← h1, ← h2]; exact this.symm

lemma TP.mem_path (h : TP G r T) {f e : Fin m} (hf : f ∈ T)
    (hsep : ¬ (Sub G T (G.head f) (G.tail e) ↔ Sub G T (G.head f) (G.head e))) :
    f ∈ pathEdges G T e := by
  classical
  unfold pathEdges
  rw [Finset.mem_filter]
  exact ⟨hf, fun hr => hsep (h.ureach_sub hf hr)⟩

lemma balance_pair {V : Type} [Fintype V] [DecidableEq V] (H : Network V (V × V))
    (hh : H.graph.head = Prod.snd) (ht : H.graph.tail = Prod.fst) (g : V × V → ℝ)
    (hg : ∀ a, a ∉ H.graph.arcs → g a = 0) (v : V) :
    balance H g v = (∑ u, g (u, v)) - ∑ w, g (v, w) := by
  classical
  unfold balance
  rw [hh, ht]
  have e1 : ∑ e ∈ H.graph.arcs.filter (fun e => e.2 = v), g e
      = ∑ e ∈ (Finset.univ : Finset (V × V)).filter (fun e => e.2 = v), g e := by
    apply Finset.sum_subset
    · intro a ha; simp only [Finset.mem_filter] at ha ⊢; exact ⟨Finset.mem_univ _, ha.2⟩
    · intro a ha hna
      simp only [Finset.mem_filter] at ha hna
      exact hg a (fun h => hna ⟨h, ha.2⟩)
  have e2 : ∑ e ∈ H.graph.arcs.filter (fun e => e.1 = v), g e
      = ∑ e ∈ (Finset.univ : Finset (V × V)).filter (fun e => e.1 = v), g e := by
    apply Finset.sum_subset
    · intro a ha; simp only [Finset.mem_filter] at ha ⊢; exact ⟨Finset.mem_univ _, ha.2⟩
    · intro a ha hna
      simp only [Finset.mem_filter] at ha hna
      exact hg a (fun h => hna ⟨h, ha.2⟩)
  rw [e1, e2]
  simp only [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
  congr 1
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

def gR (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (R : Finset (Fin m))
    (σ : {f // f ∈ T} → Fin m) : WarmNode r T × WarmNode r T → ℝ
  | (.inl v, .inr (.inl e)) => if e ∈ R ∧ G.head e = v.1 then 1 else 0
  | (.inr (.inl e), .inr (.inr f)) => if σ f = e then 1 else 0
  | (.inl _, .inl _) => 0
  | (.inl _, .inr (.inr _)) => 0
  | (.inr _, .inl _) => 0
  | (.inr (.inl _), .inr (.inl _)) => 0
  | (.inr (.inr _), .inr _) => 0


lemma sum_one {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] (a : α)
    (h : ∀ x, P x ↔ x = a) : (∑ x, if P x then (1 : ℝ) else 0) = 1 := by
  classical
  rw [Finset.sum_eq_single a]
  · simp [(h a).2 rfl]
  · intro b _ hb; simp [(h b).not.2 hb]
  · simp

lemma sum_zero' {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P]
    (h : ∀ x, ¬ P x) : (∑ x, if P x then (1 : ℝ) else 0) = 0 := by
  apply Finset.sum_eq_zero; intro x _; simp [h x]

lemma warm_arcs (q : Fin m → ℝ) (a : WarmNode r T × WarmNode r T) :
    a ∈ (warmNetwork G r T q).graph.arcs ↔ warmAdj G r T a.1 a.2 := by
  simp [warmNetwork]

lemma gR_flow {R : Finset (Fin m)} (hsub : R ⊆ G.arcs) (hnr : ∀ a ∈ R, G.head a ≠ r)
    (hun : ∀ v, v ≠ r → ∃! a, a ∈ R ∧ G.head a = v)
    (σ : {f // f ∈ T} → Fin m) (hσ : Function.Injective σ)
    (hmem : ∀ f, σ f ∈ R ∧ f.1 ∈ pathEdges G T (σ f)) (hsurj : ∀ e ∈ R, ∃ f, σ f = e)
    (q : Fin m → ℝ) :
    DemandFlow (warmNetwork G r T q) (gR G r T R σ) := by
  classical
  have off : ∀ a, a ∉ (warmNetwork G r T q).graph.arcs → gR G r T R σ a = 0 := by
    intro a ha
    rw [warm_arcs] at ha
    rcases a with ⟨v | e | f, v' | e' | f'⟩ <;> simp only [gR]
    · split_ifs with h1
      · exact absurd ⟨hsub h1.1, h1.2⟩ ha
      · rfl
    · split_ifs with h1
      · subst h1; exact absurd ⟨hsub (hmem f').1, (hmem f').2⟩ ha
      · rfl
  refine ⟨?_, off, ?_⟩
  · rintro ⟨v | e | f, v' | e' | f'⟩ <;> simp only [gR] <;> (try split_ifs) <;> norm_num
  · intro v
    rw [balance_pair _ rfl rfl _ off]
    rcases v with v | e | f
    · simp only [Fintype.sum_sum_type, gR, Finset.sum_const_zero, add_zero, zero_add]
      rw [sum_one (fun e => e ∈ R ∧ G.head e = v.1) (Classical.choose (hun v.1 v.2))
        (fun x => ⟨fun hx => (Classical.choose_spec (hun v.1 v.2)).2 x hx,
          fun hx => hx ▸ (Classical.choose_spec (hun v.1 v.2)).1⟩)]
      simp [warmNetwork]
    · simp only [Fintype.sum_sum_type, gR, Finset.sum_const_zero, add_zero, zero_add]
      by_cases he : e ∈ R
      · rw [sum_one (fun v : {v : Fin n // v ≠ r} => e ∈ R ∧ G.head e = v.1)
          ⟨G.head e, hnr e he⟩ (fun x => ⟨fun hx => Subtype.ext hx.2.symm,
            fun hx => hx ▸ ⟨he, rfl⟩⟩)]
        obtain ⟨f0, hf0⟩ := hsurj e he
        rw [sum_one (fun f => σ f = e) f0 (fun x => ⟨fun hx => hσ (hx.trans hf0.symm),
          fun hx => hx ▸ hf0⟩)]
        simp [warmNetwork]
      · rw [sum_zero' (fun v : {v : Fin n // v ≠ r} => e ∈ R ∧ G.head e = v.1)
          (fun x hx => he hx.1)]
        rw [sum_zero' (fun f => σ f = e) (fun x hx => he (hx ▸ (hmem x).1))]
        simp [warmNetwork]
    · simp only [Fintype.sum_sum_type, gR, Finset.sum_const_zero, add_zero, zero_add]
      rw [sum_one (fun e => σ f = e) (σ f) (fun x => ⟨fun hx => hx.symm, fun hx => hx.symm⟩)]
      simp [warmNetwork]

lemma gR_proj {R : Finset (Fin m)} (hnr : ∀ a ∈ R, G.head a ≠ r) (σ : {f // f ∈ T} → Fin m) :
    warmProjection G r T (gR G r T R σ) = incidence R := by
  classical
  funext e
  unfold warmProjection incidence
  split_ifs with h1 h2 h2
  · simp [gR, h2]
  · simp [gR, h2]
  · exact absurd (by simpa using h1) (hnr e h2)
  · rfl



end SSF

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T R : Finset (Fin m))
    (q : Fin m → ℝ) (hsub : R ⊆ G.arcs) (hnr : ∀ a ∈ R, G.head a ≠ r)
    (hun : ∀ v, v ≠ r → ∃! a, a ∈ R ∧ G.head a = v)
    (σ : {f // f ∈ T} → Fin m) (hσ : Function.Injective σ)
    (hmem : ∀ f, σ f ∈ R ∧ f.1 ∈ pathEdges G T (σ f)) (hsurj : ∀ e ∈ R, ∃ f, σ f = e) :
    ∃ g, DemandFlow (warmNetwork G r T q) g ∧ warmProjection G r T g = incidence R :=
  ⟨SSF.gR G r T R σ, SSF.gR_flow hsub hnr hun σ hσ hmem hsurj q, SSF.gR_proj hnr σ⟩
