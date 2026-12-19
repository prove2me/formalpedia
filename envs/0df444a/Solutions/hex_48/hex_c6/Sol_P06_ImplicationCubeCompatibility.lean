-- Prove2me | solution 1 for P06_ImplicationCubeCompatibility
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T22:19:12.934913+00:00
-- url     : https://prove2.me/submissions/1ab8dcf4-aa1b-4b85-a431-e3b2302b8d0b

import Definitions.hex_e2.hex_a2.Def_P06_ImplicationCubeModel
import Theorems.hex_82.hex_0e.Thm_P06_ConflictSelectorHierarchy

namespace ImplicationCube
open MvPolynomial ConflictSelector Relation

variable {V E : Type} {G : Graph V E} {T S : Finset E}

lemma pathCriterion : Attainable G T ↔ Clear G T := by
  constructor
  · rintro ⟨x, hi, lo, hx⟩ u v hu hv path
    have xu : x u := by
      rcases hu with rfl | ⟨e, he, rfl⟩
      · exact hi
      · exact ((hx e).mp he).1
    have nv : ¬ x v := by
      rcases hv with rfl | ⟨e, he, rfl⟩
      · exact lo
      · exact ((hx e).mp he).2
    apply nv
    clear hv nv
    induction path with
    | refl => exact xu
    | tail _ edge ih =>
      obtain ⟨e, he, rfl, rfl⟩ := edge
      exact Classical.byContradiction fun hn => he ((hx e).mpr ⟨ih, hn⟩)
  · intro h
    let x := fun v => ∃ u, Pin G.high G.src T u ∧ ReflTransGen (Kept G T) u v
    have pos : ∀ v, Pin G.high G.src T v → x v := fun v hv => ⟨v, hv, .refl⟩
    have neg : ∀ v, Pin G.low G.dst T v → ¬ x v := by
      rintro v hv ⟨u, hu, path⟩
      exact h u v hu hv path
    refine ⟨x, pos _ (.inl rfl), neg _ (.inl rfl), fun e => ⟨?_, ?_⟩⟩
    · intro he
      exact ⟨pos _ (.inr ⟨e, he, rfl⟩), neg _ (.inr ⟨e, he, rfl⟩)⟩
    · rintro ⟨⟨u, hu, path⟩, hn⟩
      exact Classical.byContradiction fun he => hn ⟨u, hu, path.tail ⟨e, he, rfl, rfl⟩⟩

lemma pinWitness {b v : V} {f : E → V} (hne : T.Nonempty) (h : Pin b f T v) :
    ∃ e ∈ T, v = b ∨ v = f e := by
  rcases h with h | ⟨e, he, h⟩
  · obtain ⟨e, he⟩ := hne
    exact ⟨e, he, .inl h⟩
  · exact ⟨e, he, .inr h⟩

variable [DecidableEq E]

lemma compatibility : Full G S ↔ Tests G S := by
  constructor
  · intro h
    refine ⟨fun e he => h {e} (by simp [he]) (by simp), ?_⟩
    intro e he f hf _
    exact h {e, f} (Finset.insert_subset he (Finset.singleton_subset_iff.mpr hf)) (by simp)
  · intro tests T sub hne
    apply pathCriterion.mpr
    intro u v hu hv path
    obtain ⟨e, he, eu⟩ := pinWitness hne hu
    obtain ⟨f, hf, fv⟩ := pinWitness hne hv
    have pair : Attainable G {e, f} := by
      by_cases h : e = f
      · subst f; simpa using tests.1 e (sub he)
      · exact tests.2 e (sub he) f (sub hf) h
    have keep : Kept G T ≤ Kept G {e, f} := by
      rintro a b ⟨g, hg, ha, hb⟩
      have small : ({e, f} : Finset E) ⊆ T :=
        Finset.insert_subset he (Finset.singleton_subset_iff.mpr hf)
      exact ⟨g, fun h => hg (small h), ha, hb⟩
    exact pathCriterion.mp pair u v
      (eu.imp_right fun eq => ⟨e, by simp, eq⟩)
      (fv.imp_right fun eq => ⟨f, by simp, eq⟩)
      (ReflTransGen.mono keep _ _ path)

variable [DecidableEq V]

lemma specialize {x : V → Prop} (hx : Exact G T x) (p : Poly (E ⊕ V))
    (hp : RawFree G p) : eval (point (T.disjSum (∅ : Finset V))) p = 1 := by
  classical
  let b : V → B := fun v => if x v then 1 else 0
  have hv : ∀ v, eval b (vertex G v) = b v := by
    intro v
    by_cases hh : v = G.high
    · simp [vertex, hh, b, hx.1]
    by_cases hl : v = G.low
    · subst v; simp [vertex, hh, b, hx.2.1]
    simp [vertex, hh, hl]
  have he : point (T.disjSum (∅ : Finset V)) = eval b ∘ sources G := by
    funext j
    cases j with
    | inl e =>
      simp only [point, Finset.inl_mem_disjSum, hx.2.2 e, Function.comp_apply,
        sources, map_mul, map_sub, map_one, hv]
      by_cases ht : x (G.src e) <;> by_cases hd : x (G.dst e) <;> simp [b, ht, hd]
    | inr v =>
      simp only [point, Finset.inr_mem_disjSum, Function.comp_apply, sources, map_sub, map_pow, hv]
      by_cases h : x v <;> simp [b, h]
  rw [he, eval_assoc, hp.2, map_one]

lemma cube (h : Full G S) (p : Poly (E ⊕ V)) (hp : RawFree G p) :
    OnCube p (S.disjSum (∅ : Finset V)) := by
  intro U hu
  by_cases hz : U = ∅
  · subst U
    have he : point (∅ : Finset (E ⊕ V)) = eval (fun _ : V => (0 : B)) ∘
        (fun _ : E ⊕ V => (0 : Poly V)) := by funext j; simp [point]
    rw [he, eval_assoc, hp.1, map_zero]
    simp [bit]
  obtain ⟨hl, hr⟩ := Finset.subset_disjSum.mp hu
  have eq : U.toLeft.disjSum (∅ : Finset V) = U := by
    rw [← Finset.subset_empty.mp hr, Finset.toLeft_disjSum_toRight]
  have hn : U.toLeft.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    rw [he] at eq
    exact hz (by simpa using eq.symm)
  obtain ⟨x, hx⟩ := h _ hl hn
  rw [bit, if_neg hz, ← eq]
  exact specialize hx p hp

end ImplicationCube

open ImplicationCube

theorem solution : ImplicationCube.Statement := by
  intro V E _ _ _ _ G S
  refine ⟨pathCriterion, compatibility, ?_⟩
  intro tests p hp
  have hc := cube (compatibility.mpr tests) p hp
  have lower := ((P06_ConflictSelectorHierarchy (E ⊕ V) S.card).2.2 p _ hc).2.2.1
  exact ⟨hc, by simpa using lower⟩
