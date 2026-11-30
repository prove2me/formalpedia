-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.feasible_flow_without_domination
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:20:58.566711+00:00
-- url     : https://prove2.me/submissions/fdcfbc82-af3e-4962-a0f7-3f22481dddda

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows

open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace F2

variable {n m : ℕ}
variable {G : Graph n m} {r : Fin n} {T : Finset (Fin m)}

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

structure InOne (G : Graph n m) (r : Fin n) (R : Finset (Fin m)) : Prop where
  sub : R ⊆ G.arcs
  noroot : ∀ a ∈ R, G.head a ≠ r
  uniq : ∀ v, v ≠ r → ∃! a, a ∈ R ∧ G.head a = v

lemma gR_flow {R : Finset (Fin m)} (hR : InOne G r R)
    (σ : {f // f ∈ T} → Fin m) (hσ : Function.Injective σ)
    (hsurj : ∀ e ∈ R, ∃ f, σ f = e)
    (hmem : ∀ f, σ f ∈ R ∧ f.1 ∈ pathEdges G T (σ f)) (q : Fin m → ℝ) :
    DemandFlow (warmNetwork G r T q) (gR G r T R σ) := by
  classical
  have off : ∀ a, a ∉ (warmNetwork G r T q).graph.arcs → gR G r T R σ a = 0 := by
    intro a ha
    rw [warm_arcs] at ha
    rcases a with ⟨v | e | f, v' | e' | f'⟩ <;> simp only [gR]
    · split_ifs with h1
      · exact absurd ⟨hR.sub h1.1, h1.2⟩ ha
      · rfl
    · split_ifs with h1
      · subst h1; exact absurd ⟨hR.sub (hmem f').1, (hmem f').2⟩ ha
      · rfl
  refine ⟨?_, off, ?_⟩
  · rintro ⟨v | e | f, v' | e' | f'⟩ <;> simp only [gR] <;> (try split_ifs) <;> norm_num
  · intro v
    rw [balance_pair _ rfl rfl _ off]
    rcases v with v | e | f
    · simp only [Fintype.sum_sum_type, gR, Finset.sum_const_zero, add_zero, zero_add]
      rw [sum_one (fun e => e ∈ R ∧ G.head e = v.1) (Classical.choose (hR.uniq v.1 v.2))
        (fun x => ⟨fun hx => (Classical.choose_spec (hR.uniq v.1 v.2)).2 x hx,
          fun hx => hx ▸ (Classical.choose_spec (hR.uniq v.1 v.2)).1⟩)]
      simp [warmNetwork]
    · simp only [Fintype.sum_sum_type, gR, Finset.sum_const_zero, add_zero, zero_add]
      by_cases he : e ∈ R
      · rw [sum_one (fun v : {v : Fin n // v ≠ r} => e ∈ R ∧ G.head e = v.1)
          ⟨G.head e, hR.noroot e he⟩ (fun x => ⟨fun hx => Subtype.ext hx.2.symm,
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

lemma gR_proj {R : Finset (Fin m)} (hR : InOne G r R) (σ : {f // f ∈ T} → Fin m) :
    warmProjection G r T (gR G r T R σ) = incidence R := by
  classical
  funext e
  unfold warmProjection incidence
  split_ifs with h1 h2 h2
  · simp [gR, h2]
  · simp [gR, h2]
  · exact absurd (by simpa using h1) (hR.noroot e h2)
  · rfl

lemma balance_lin {V A ι : Type} [DecidableEq V] [Fintype ι] (H : Network V A) (w : ι → ℝ)
    (g : ι → A → ℝ) (v : V) :
    balance H (fun a => ∑ i, w i * g i a) v = ∑ i, w i * balance H (g i) v := by
  unfold balance
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := H.graph.arcs.filter (fun e => H.graph.tail e = v))]

def G0 : Graph 4 8 := ⟨![0, 0, 1, 1, 2, 2, 3, 3], ![1, 2, 3, 2, 1, 3, 2, 1], Finset.univ⟩

def T0 : Finset (Fin 8) := {0, 1, 2}

lemma isTree_of (R : Finset (Fin 8)) (h1 : ∀ a ∈ R, G0.head a ≠ 0)
    (h2 : ∀ v : Fin 4, v ≠ 0 → ∃! a, a ∈ R ∧ G0.head a = v)
    (h3 : ∀ v : Fin 4, Relation.ReflTransGen (fun x y => ∃ a ∈ R, G0.tail a = x ∧ G0.head a = y) 0 v) :
    IsTree G0 0 R :=
  ⟨{ verts := Finset.univ, arcs := R, root := 0,
     arcs_subset := fun a _ => Finset.mem_univ a,
     tail_mem := fun a _ => Finset.mem_univ _,
     head_mem := fun a _ => Finset.mem_univ _,
     root_mem := Finset.mem_univ _,
     root_inDeg := h1,
     inDeg_one := fun v _ hv => h2 v hv,
     reach := fun v _ => h3 v }, rfl, rfl, rfl⟩

lemma step {R : Finset (Fin 8)} {x y : Fin 4} (a : Fin 8) (ha : a ∈ R) (hx : G0.tail a = x)
    (hy : G0.head a = y) {z : Fin 4}
    (h : Relation.ReflTransGen (fun x y => ∃ a ∈ R, G0.tail a = x ∧ G0.head a = y) z x) :
    Relation.ReflTransGen (fun x y => ∃ a ∈ R, G0.tail a = x ∧ G0.head a = y) z y :=
  h.tail ⟨a, ha, hx, hy⟩

lemma treeT : IsTree G0 0 T0 := by
  apply isTree_of
  · decide
  · intro v hv
    fin_cases v
    · exact absurd rfl hv
    · exact ⟨0, by decide, fun a ha => by revert a; decide⟩
    · exact ⟨1, by decide, fun a ha => by revert a; decide⟩
    · exact ⟨2, by decide, fun a ha => by revert a; decide⟩
  · intro v
    fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact step 0 (by decide) rfl rfl Relation.ReflTransGen.refl
    · exact step 1 (by decide) rfl rfl Relation.ReflTransGen.refl
    · exact step 2 (by decide) rfl rfl (step 0 (by decide) rfl rfl Relation.ReflTransGen.refl)

lemma treeA : IsTree G0 0 {0, 2, 6} := by
  apply isTree_of
  · decide
  · intro v hv
    fin_cases v
    · exact absurd rfl hv
    · exact ⟨0, by decide, fun a ha => by revert a; decide⟩
    · exact ⟨6, by decide, fun a ha => by revert a; decide⟩
    · exact ⟨2, by decide, fun a ha => by revert a; decide⟩
  · intro v
    have h1 := step (R := {0, 2, 6}) 0 (by decide) rfl rfl Relation.ReflTransGen.refl
    have h3 := step (R := {0, 2, 6}) 2 (by decide) rfl rfl h1
    fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact h1
    · exact step 6 (by decide) rfl rfl h3
    · exact h3

lemma treeB : IsTree G0 0 {1, 4, 5} := by
  apply isTree_of
  · decide
  · intro v hv
    fin_cases v
    · exact absurd rfl hv
    · exact ⟨4, by decide, fun a ha => by revert a; decide⟩
    · exact ⟨1, by decide, fun a ha => by revert a; decide⟩
    · exact ⟨5, by decide, fun a ha => by revert a; decide⟩
  · intro v
    have h2 := step (R := {1, 4, 5}) 1 (by decide) rfl rfl Relation.ReflTransGen.refl
    fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact step 4 (by decide) rfl rfl h2
    · exact h2
    · exact step 5 (by decide) rfl rfl h2

lemma not_reach (U : Finset (Fin 8)) (P : Finset (Fin 4))
    (hcl : ∀ e ∈ U, (G0.tail e ∈ P ↔ G0.head e ∈ P)) {u v : Fin 4} (hu : u ∈ P) (hv : v ∉ P) :
    ¬ UndirectedReach G0 U u v := by
  intro h
  unfold UndirectedReach at h
  have : ∀ w, Relation.ReflTransGen (fun x y => ∃ e ∈ U,
      (G0.tail e = x ∧ G0.head e = y) ∨ (G0.tail e = y ∧ G0.head e = x)) u w → w ∈ P := by
    intro w hw
    induction hw with
    | refl => exact hu
    | tail _ hs ih =>
      obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hs
      · rw [← h2]; rw [← h1] at ih; exact (hcl e he).1 ih
      · rw [← h1]; rw [← h2] at ih; exact (hcl e he).2 ih
  exact hv (this v h)

lemma mem_path {f e : Fin 8} (hf : f ∈ T0) (P : Finset (Fin 4))
    (hcl : ∀ a ∈ T0.erase f, (G0.tail a ∈ P ↔ G0.head a ∈ P))
    (hu : G0.tail e ∈ P) (hv : G0.head e ∉ P) : f ∈ pathEdges G0 T0 e := by
  classical
  unfold pathEdges
  simp only [Finset.mem_filter]
  convert And.intro hf (not_reach (T0.erase f) P hcl hu hv)

lemma in1 : InOne G0 0 {3, 5, 7} :=
  ⟨fun a _ => Finset.mem_univ a, by decide, by
    intro v hv
    fin_cases v
    · exact absurd rfl hv
    · exact ⟨7, by decide, fun a ha => by revert a; decide⟩
    · exact ⟨3, by decide, fun a ha => by revert a; decide⟩
    · exact ⟨5, by decide, fun a ha => by revert a; decide⟩⟩

lemma in2 : InOne G0 0 {2, 4, 6} :=
  ⟨fun a _ => Finset.mem_univ a, by decide, by
    intro v hv
    fin_cases v
    · exact absurd rfl hv
    · exact ⟨4, by decide, fun a ha => by revert a; decide⟩
    · exact ⟨6, by decide, fun a ha => by revert a; decide⟩
    · exact ⟨2, by decide, fun a ha => by revert a; decide⟩⟩

def σ1 : {f // f ∈ T0} → Fin 8 := fun f => if f.1 = 0 then 3 else if f.1 = 1 then 5 else 7

def σ2 : {f // f ∈ T0} → Fin 8 := fun f => if f.1 = 0 then 4 else if f.1 = 1 then 6 else 2

lemma T0_cases (f : {f // f ∈ T0}) : f.1 = 0 ∨ f.1 = 1 ∨ f.1 = 2 := by
  have := f.2; simp [T0] at this; omega

lemma p0 (e : Fin 8) (he : (G0.tail e = 1 ∧ G0.head e = 2) ∨ (G0.tail e = 2 ∧ G0.head e = 1)) :
    (0 : Fin 8) ∈ pathEdges G0 T0 e := by
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mem_path (by decide) {1, 3} (by decide) (by rw [h1]; decide) (by rw [h2]; decide)
  · exact mem_path (by decide) {0, 2} (by decide) (by rw [h1]; decide) (by rw [h2]; decide)

lemma p1 (e : Fin 8) (he : (G0.tail e = 2 ∧ G0.head e = 3) ∨ (G0.tail e = 3 ∧ G0.head e = 2)) :
    (1 : Fin 8) ∈ pathEdges G0 T0 e := by
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mem_path (by decide) {2} (by decide) (by rw [h1]; decide) (by rw [h2]; decide)
  · exact mem_path (by decide) {0, 1, 3} (by decide) (by rw [h1]; decide) (by rw [h2]; decide)

lemma p2 (e : Fin 8) (he : (G0.tail e = 3 ∧ G0.head e = 1) ∨ (G0.tail e = 1 ∧ G0.head e = 3)) :
    (2 : Fin 8) ∈ pathEdges G0 T0 e := by
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mem_path (by decide) {3} (by decide) (by rw [h1]; decide) (by rw [h2]; decide)
  · exact mem_path (by decide) {0, 1, 2} (by decide) (by rw [h1]; decide) (by rw [h2]; decide)

lemma σ1_inj : Function.Injective σ1 := by
  intro a b h
  apply Subtype.ext
  rcases T0_cases a with ha | ha | ha <;> rcases T0_cases b with hb | hb | hb <;>
    simp [σ1, ha, hb] at h ⊢

lemma σ2_inj : Function.Injective σ2 := by
  intro a b h
  apply Subtype.ext
  rcases T0_cases a with ha | ha | ha <;> rcases T0_cases b with hb | hb | hb <;>
    simp [σ2, ha, hb] at h ⊢

lemma σ1_surj : ∀ e ∈ ({3, 5, 7} : Finset (Fin 8)), ∃ f, σ1 f = e := by
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨⟨0, by decide⟩, by simp [σ1]⟩
  · exact ⟨⟨1, by decide⟩, by simp [σ1]⟩
  · exact ⟨⟨2, by decide⟩, by simp [σ1]⟩

lemma σ2_surj : ∀ e ∈ ({2, 4, 6} : Finset (Fin 8)), ∃ f, σ2 f = e := by
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨⟨2, by decide⟩, by simp [σ2]⟩
  · exact ⟨⟨0, by decide⟩, by simp [σ2]⟩
  · exact ⟨⟨1, by decide⟩, by simp [σ2]⟩

lemma σ1_mem (f : {f // f ∈ T0}) : σ1 f ∈ ({3, 5, 7} : Finset (Fin 8)) ∧ f.1 ∈ pathEdges G0 T0 (σ1 f) := by
  rcases T0_cases f with h | h | h
  · simp only [σ1, h, if_true]; exact ⟨by decide, p0 3 (Or.inl ⟨rfl, rfl⟩)⟩
  · simp only [σ1, h]; exact ⟨by decide, p1 5 (Or.inl ⟨rfl, rfl⟩)⟩
  · simp only [σ1, h]; exact ⟨by decide, p2 7 (Or.inl ⟨rfl, rfl⟩)⟩

lemma σ2_mem (f : {f // f ∈ T0}) : σ2 f ∈ ({2, 4, 6} : Finset (Fin 8)) ∧ f.1 ∈ pathEdges G0 T0 (σ2 f) := by
  rcases T0_cases f with h | h | h
  · simp only [σ2, h, if_true]; exact ⟨by decide, p0 4 (Or.inr ⟨rfl, rfl⟩)⟩
  · simp only [σ2, h]; exact ⟨by decide, p1 6 (Or.inr ⟨rfl, rfl⟩)⟩
  · simp only [σ2, h]; exact ⟨by decide, p2 2 (Or.inr ⟨rfl, rfl⟩)⟩

noncomputable def gg : Fin 2 → WarmNode (0 : Fin 4) T0 × WarmNode (0 : Fin 4) T0 → ℝ :=
  ![gR G0 0 T0 {3, 5, 7} σ1, gR G0 0 T0 {2, 4, 6} σ2]

noncomputable def g0 : WarmNode (0 : Fin 4) T0 × WarmNode (0 : Fin 4) T0 → ℝ :=
  fun a => ∑ i, (fun _ => (1 / 2 : ℝ)) i * gg i a

lemma gg_flow (q : Fin 8 → ℝ) (i : Fin 2) : DemandFlow (warmNetwork G0 0 T0 q) (gg i) := by
  fin_cases i
  · exact gR_flow in1 σ1 σ1_inj σ1_surj σ1_mem q
  · exact gR_flow in2 σ2 σ2_inj σ2_surj σ2_mem q

lemma g0_flow (q : Fin 8 → ℝ) : DemandFlow (warmNetwork G0 0 T0 q) g0 := by
  refine ⟨fun a => Finset.sum_nonneg (fun i _ => mul_nonneg (by norm_num) ((gg_flow q i).1 a)),
    fun a ha => Finset.sum_eq_zero (fun i _ => by rw [(gg_flow q i).2.1 a ha, mul_zero]),
    fun v => ?_⟩
  unfold g0
  rw [balance_lin]
  simp only [(gg_flow q _).2.2 v, ← Finset.sum_mul]
  norm_num

lemma g0_proj (e : Fin 8) : warmProjection G0 0 T0 g0 e =
    (1 / 2) * incidence {3, 5, 7} e + (1 / 2) * incidence {2, 4, 6} e := by
  rw [← congrFun (gR_proj in1 σ1) e, ← congrFun (gR_proj in2 σ2) e]
  unfold warmProjection
  split_ifs <;> simp [g0, gg, Fin.sum_univ_two]

lemma g0_proj_le (e : Fin 8) : warmProjection G0 0 T0 g0 e ≤ 1 / 2 := by
  rw [g0_proj]
  fin_cases e <;> simp [incidence] <;> norm_num

theorem main :
    ∃ (G : Graph 4 8) (T : Finset (Fin 8)) (q : Fin 8 → ℝ)
      (g : WarmNode (0 : Fin 4) T × WarmNode (0 : Fin 4) T → ℝ),
      AllArcs G ∧ IsTree G 0 T ∧ Dominates G 0 q ∧ FeasibleFlow (warmNetwork G 0 T q) g ∧
      ∃ S, IsRootedCut 0 S ∧ cutWeight G (warmProjection G 0 T g) S = 0 := by
  classical
  refine ⟨G0, T0, fun _ => 1 / 2, g0, rfl, treeT, ?_, ⟨g0_flow _, ?_⟩, {1, 2, 3}, ⟨by decide, by decide⟩, ?_⟩
  · refine ⟨fun _ => by norm_num, (1 / 2 : ℝ) • incidence {0, 2, 6} + (1 / 2 : ℝ) • incidence {1, 4, 5},
      ?_, ?_⟩
    · unfold arborescencePolytope
      exact (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (show incidence {0, 2, 6} ∈ {x | ∃ T, IsTree G0 0 T ∧ x = incidence T}
          from ⟨_, treeA, rfl⟩))
        (subset_convexHull ℝ _ (show incidence {1, 4, 5} ∈ {x | ∃ T, IsTree G0 0 T ∧ x = incidence T}
          from ⟨_, treeB, rfl⟩)) (by norm_num) (by norm_num) (by norm_num)
    · intro e
      fin_cases e <;> simp [incidence] <;> norm_num
  · rintro ⟨v | e | f, v' | e' | f'⟩ ha <;> try (simp [warmNetwork]; done)
    change ENNReal.ofReal (g0 _) ≤ ENNReal.ofReal (1 / 2)
    rw [warm_arcs] at ha
    obtain ⟨_, hhe⟩ := ha
    have hne : G0.head e' ≠ 0 := by rw [hhe]; exact v.2
    have hv : v = ⟨G0.head e', hne⟩ := Subtype.ext hhe.symm
    have := g0_proj_le e'
    unfold warmProjection at this
    rw [dif_pos hne, ← hv] at this
    exact ENNReal.ofReal_le_ofReal this
  · have hS : G0.enteringArcs {1, 2, 3} = {0, 1} := by decide
    unfold cutWeight
    rw [hS, Finset.sum_pair (by decide), g0_proj, g0_proj]
    simp [incidence]

lemma cross_root (R : Finset (Fin 8)) (hR : IsTree G0 0 R) :
    1 ≤ incidence R 0 + incidence R 1 := by
  obtain ⟨A, hv, hr, ha⟩ := hR
  have hreach := A.reach 1 (by rw [hv]; exact Finset.mem_univ _)
  rw [hr, ha] at hreach
  have key : ∀ x, Relation.ReflTransGen (fun x y => ∃ a ∈ R, G0.tail a = x ∧ G0.head a = y) 0 x →
      x ≠ 0 → (0 : Fin 8) ∈ R ∨ (1 : Fin 8) ∈ R := by
    intro x hx
    induction hx with
    | refl => intro h; exact absurd rfl h
    | @tail y z _ hyz ih =>
      intro _
      obtain ⟨a, haR, h1, h2⟩ := hyz
      by_cases hy : y = 0
      · subst hy
        have hall : ∀ b : Fin 8, G0.tail b = 0 → b = 0 ∨ b = 1 := by decide
        have : a = 0 ∨ a = 1 := hall a h1
        rcases this with rfl | rfl
        · exact Or.inl haR
        · exact Or.inr haR
      · exact ih hy
  rcases key 1 hreach (by decide) with h | h
  · have h1 : incidence R 0 = 1 := by simp [incidence, h]
    have h2 : 0 ≤ incidence R 1 := by unfold incidence; split_ifs <;> norm_num
    linarith
  · have h1 : incidence R 1 = 1 := by simp [incidence, h]
    have h2 : 0 ≤ incidence R 0 := by unfold incidence; split_ifs <;> norm_num
    linarith

noncomputable def q3 : Fin 8 → ℝ := fun e => if e = 0 ∨ e = 1 then 0 else 1 / 2

lemma not_dom : ¬ Dominates G0 0 q3 := by
  rintro ⟨_, x, hx, hxq⟩
  have hsub : arborescencePolytope G0 0 ⊆ {y : Fin 8 → ℝ | 1 ≤ y 0 + y 1} := by
    unfold arborescencePolytope
    apply convexHull_min
    · rintro y ⟨R, hR, rfl⟩
      exact cross_root R hR
    · intro a ha b hb s t hs ht hst
      simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hb ⊢
      nlinarith
  have h := hsub hx
  simp only [Set.mem_setOf_eq] at h
  have h0 := hxq 0
  have h1 := hxq 1
  simp [q3] at h0 h1
  linarith

theorem main3 :
    ∃ (G : Graph 4 8) (T : Finset (Fin 8)) (q : Fin 8 → ℝ)
      (g : WarmNode (0 : Fin 4) T × WarmNode (0 : Fin 4) T → ℝ),
      AllArcs G ∧ IsTree G 0 T ∧ (∀ e, 0 ≤ q e) ∧ ¬ Dominates G 0 q ∧
      FeasibleFlow (warmNetwork G 0 T q) g := by
  classical
  refine ⟨G0, T0, q3, g0, rfl, treeT, fun e => by unfold q3; split_ifs <;> norm_num, not_dom,
    ⟨g0_flow _, ?_⟩⟩
  rintro ⟨v | e | f, v' | e' | f'⟩ ha <;> try (simp [warmNetwork]; done)
  change ENNReal.ofReal (g0 _) ≤ ENNReal.ofReal (q3 e')
  rw [warm_arcs] at ha
  obtain ⟨_, hhe⟩ := ha
  have hne : G0.head e' ≠ 0 := by rw [hhe]; exact v.2
  have hv : v = ⟨G0.head e', hne⟩ := Subtype.ext hhe.symm
  have := g0_proj e'
  unfold warmProjection at this
  rw [dif_pos hne, ← hv] at this
  rw [this]
  apply ENNReal.ofReal_le_ofReal
  fin_cases e' <;> simp [incidence, q3] <;> norm_num

end F2

theorem solution :
    ∃ (G : Graph 4 8) (T : Finset (Fin 8)) (q : Fin 8 → ℝ)
      (g : WarmNode (0 : Fin 4) T × WarmNode (0 : Fin 4) T → ℝ),
      AllArcs G ∧ IsTree G 0 T ∧ (∀ e, 0 ≤ q e) ∧ ¬ Dominates G 0 q ∧
      FeasibleFlow (warmNetwork G 0 T q) g := F2.main3
