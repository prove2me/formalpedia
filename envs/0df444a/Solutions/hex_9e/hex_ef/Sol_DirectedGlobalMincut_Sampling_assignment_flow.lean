-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.assignment_flow
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:49:46.173106+00:00
-- url     : https://prove2.me/submissions/eac8ceb4-0e09-4c66-a8b2-49094321fe5a

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows

open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace AF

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

theorem gR_int (R : Finset (Fin m)) (σ : {f // f ∈ T} → Fin m) (a : WarmNode r T × WarmNode r T) :
    gR G r T R σ a = 0 ∨ gR G r T R σ a = 1 := by
  rcases a with ⟨v | e | f, v' | e' | f'⟩ <;> simp only [gR] <;> (try split_ifs) <;> simp

end AF

open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T R : Finset (Fin m))
    (hsub : R ⊆ G.arcs) (hroot : ∀ a ∈ R, G.head a ≠ r)
    (huniq : ∀ v, v ≠ r → ∃! a, a ∈ R ∧ G.head a = v)
    (σ : {f // f ∈ T} → Fin m) (hσ : Function.Injective σ) (hsurj : ∀ e ∈ R, ∃ f, σ f = e)
    (hmem : ∀ f, σ f ∈ R ∧ f.1 ∈ pathEdges G T (σ f)) (q : Fin m → ℝ) :
    ∃ g : WarmNode r T × WarmNode r T → ℝ, DemandFlow (warmNetwork G r T q) g ∧
      warmProjection G r T g = incidence R ∧ ∀ a, g a = 0 ∨ g a = 1 :=
  ⟨AF.gR G r T R σ, AF.gR_flow ⟨hsub, hroot, huniq⟩ σ hσ hsurj hmem q,
    AF.gR_proj ⟨hsub, hroot, huniq⟩ σ, AF.gR_int R σ⟩
