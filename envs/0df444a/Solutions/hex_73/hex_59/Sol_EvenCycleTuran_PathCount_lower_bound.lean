-- Prove2me | solution 1 for EvenCycleTuran.PathCount.lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T14:28:10.626991+00:00
-- url     : https://prove2.me/submissions/1f2dd583-71c5-41df-a62f-e789ee72e59f

import Mathlib
import Definitions.hex_09.hex_49.Def_EvenCycleTuran_PathCount_Setting

open Finset SimpleGraph

namespace PathLowerAux

variable {W V : Type*} {T : SimpleGraph W} {A : SimpleGraph V}

lemma toSubgraph_adj (f : Copy T A) (a b : W) :
    f.toSubgraph.Adj (f a) (f b) ↔ T.Adj a b := by
  simp only [Subgraph.map_adj, Subgraph.top_adj, Relation.Map, Copy.coe_toHom]
  constructor
  · rintro ⟨x, y, h, hx, hy⟩
    rw [f.injective hx, f.injective hy] at h
    exact h
  · intro h
    exact ⟨a, b, h, rfl, rfl⟩

lemma toSubgraph_verts (f : Copy T A) : f.toSubgraph.verts = Set.range f := by
  simp [Subgraph.map_verts]

lemma comp_iso_toSubgraph (f : Copy T A) (σ : T ≃g T) :
    (f.comp σ.toCopy).toSubgraph = f.toSubgraph := by
  ext u v
  · simp only [toSubgraph_verts, Copy.coe_comp]
    show u ∈ Set.range (f ∘ σ) ↔ _
    rw [σ.surjective.range_comp]
  · simp only [Subgraph.map_adj, Subgraph.top_adj, Relation.Map, Copy.coe_toHom, Copy.comp_apply]
    constructor
    · rintro ⟨x, y, h, rfl, rfl⟩
      exact ⟨σ x, σ y, σ.map_adj_iff.mpr h, rfl, rfl⟩
    · rintro ⟨x, y, h, rfl, rfl⟩
      exact ⟨σ.symm x, σ.symm y, σ.symm.map_adj_iff.mpr h, by simp, by simp⟩

variable [Fintype W] [Fintype V]

omit [Fintype V] in
lemma fiber_card (f : Copy T A) [Fintype (Copy T A)] [DecidableEq A.Subgraph] :
    #{g : Copy T A | g.toSubgraph = f.toSubgraph} = Nat.card (T ≃g T) := by
  classical
  have hmem : ∀ g : Copy T A, g.toSubgraph = f.toSubgraph → ∀ a, ∃ b, f b = g a := by
    intro g hg a
    have : g a ∈ g.toSubgraph.verts := by rw [toSubgraph_verts]; exact ⟨a, rfl⟩
    rw [hg, toSubgraph_verts] at this
    exact this
  let Φ : (T ≃g T) → {g : Copy T A // g.toSubgraph = f.toSubgraph} :=
    fun σ => ⟨f.comp σ.toCopy, comp_iso_toSubgraph f σ⟩
  have hinj : Function.Injective Φ := by
    intro σ τ h
    ext a
    have := congrArg (fun g : {g : Copy T A // g.toSubgraph = f.toSubgraph} => g.1 a) h
    exact f.injective (by simpa [Φ, Copy.comp_apply] using this)
  have hsurj : Function.Surjective Φ := by
    rintro ⟨g, hg⟩
    choose s hs using hmem g hg
    have sinj : Function.Injective s := by
      intro a b h
      apply g.injective
      simp only [Copy.coe_toHom]
      rw [← hs a, ← hs b, h]
    let e : W ≃ W := Equiv.ofBijective s (Finite.injective_iff_bijective.mp sinj)
    let σ : T ≃g T :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b
          change T.Adj (s a) (s b) ↔ T.Adj a b
          rw [← toSubgraph_adj f, hs, hs, ← hg, toSubgraph_adj] }
    refine ⟨σ, ?_⟩
    apply Subtype.ext
    ext a
    simp [Φ, Copy.comp_apply, σ, e, hs]
  rw [Nat.card_eq_of_bijective Φ ⟨hinj, hsurj⟩, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

lemma labelled_eq : A.labelledCopyCount T = Nat.card (T ≃g T) * A.copyCount T := by
  classical
  rw [copyCount_eq_card_image_copyToSubgraph, labelledCopyCount]
  rw [show Fintype.card (Copy T A) = #(univ : Finset (Copy T A)) from rfl,
    card_eq_sum_card_image Copy.toSubgraph univ, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl ?_
  intro S hS
  obtain ⟨f, -, rfl⟩ := mem_image.mp hS
  exact fiber_card f

end PathLowerAux

namespace PathLowerAux

instance finiteAut {N : ℕ} (H : SimpleGraph (Fin N)) : Finite (H ≃g H) :=
  Finite.of_injective (fun e : H ≃g H => e.toEquiv)
    (fun _ _ h => RelIso.ext fun x => congrArg (fun g => g x) h)

variable {N : ℕ}

lemma fix_of_zero (σ : pathGraph N ≃g pathGraph N) (h0 : ∀ hN : 0 < N, σ ⟨0, hN⟩ = ⟨0, hN⟩) :
    ∀ i (hi : i < N), (σ ⟨i, hi⟩).val = i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases i with _ | i
    · rw [h0 hi]
    · have hadj : (pathGraph N).Adj (σ ⟨i, by omega⟩) (σ ⟨i + 1, hi⟩) :=
        σ.map_adj_iff.mpr (pathGraph_adj.mpr (Or.inl rfl))
      rw [pathGraph_adj, ih i (by omega)] at hadj
      rcases hadj with h | h
      · exact h.symm
      · rcases i with _ | i
        · omega
        · have e : σ ⟨i + 1 + 1, hi⟩ = σ ⟨i, by omega⟩ := Fin.ext (by rw [ih i (by omega) (by omega)]; omega)
          have := congrArg Fin.val (σ.injective e)
          simp at this
          omega

lemma zero_mem (σ : pathGraph N ≃g pathGraph N) (hN : 0 < N) :
    (σ ⟨0, hN⟩).val = 0 ∨ (σ ⟨0, hN⟩).val = N - 1 := by
  by_contra hc
  push Not at hc
  set j := (σ ⟨0, hN⟩).val with hj
  have hjN : j < N := (σ ⟨0, hN⟩).isLt
  have key : ∀ t : Fin N, (pathGraph N).Adj (σ ⟨0, hN⟩) t → (σ.symm t).val = 1 := by
    intro t ht
    have := σ.symm.map_adj_iff.mpr ht
    rw [RelIso.symm_apply_apply, pathGraph_adj] at this
    simp at this
    omega
  have ha := key ⟨j - 1, by omega⟩ (pathGraph_adj.mpr (by simp only; omega))
  have hb := key ⟨j + 1, by omega⟩ (pathGraph_adj.mpr (by simp only; omega))
  have := congrArg Fin.val (σ.symm.injective (Fin.ext (ha.trans hb.symm)))
  simp at this

lemma eq_of_zero (σ τ : pathGraph N ≃g pathGraph N) (h : ∀ hN : 0 < N, σ ⟨0, hN⟩ = τ ⟨0, hN⟩) :
    σ = τ := by
  have := fix_of_zero (σ.trans τ.symm) (fun hN => by
    simp only [RelIso.trans_apply]; rw [h hN, RelIso.symm_apply_apply])
  ext ⟨i, hi⟩
  have hi' := this i hi
  simp only [RelIso.trans_apply] at hi'
  have : τ.symm (σ ⟨i, hi⟩) = ⟨i, hi⟩ := Fin.ext hi'
  have := congrArg τ this
  rw [RelIso.apply_symm_apply] at this
  exact congrArg Fin.val this

lemma path_aut : Nat.card (pathGraph N ≃g pathGraph N) ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : Subsingleton (pathGraph 0 ≃g pathGraph 0) :=
      ⟨fun σ τ => eq_of_zero σ τ (fun h => absurd h (lt_irrefl 0))⟩
    have := Finite.card_le_one_iff_subsingleton.mpr this
    omega
  let F : (pathGraph N ≃g pathGraph N) → Bool := fun σ => decide ((σ ⟨0, hN⟩).val = 0)
  have hF : Function.Injective F := by
    intro σ τ h
    apply eq_of_zero
    intro hN'
    apply Fin.ext
    have hσ := zero_mem σ hN
    have hτ := zero_mem τ hN
    simp only [F] at h
    by_cases a : (σ ⟨0, hN⟩).val = 0 <;> by_cases b : (τ ⟨0, hN⟩).val = 0 <;> simp_all
  simpa using Nat.card_le_card_of_injective F hF

open EvenCycleTuran.PathCount

lemma adj_side {n a : ℕ} {u v : Fin n} (h : (bipGraph n a).Adj u v) :
    ((u : ℕ) < a ↔ ¬ (v : ℕ) < a) := by
  change ((u : ℕ) < a ∧ a ≤ (v : ℕ)) ∨ ((v : ℕ) < a ∧ a ≤ (u : ℕ)) at h
  rcases h with h | h <;> constructor <;> intro <;> omega

lemma odd_free (k n a : ℕ) (hk : 1 ≤ k) : (cycleGraph (2 * k + 1)).Free (bipGraph n a) := by
  rintro ⟨f⟩
  set P : Fin n → Prop := fun v => (v : ℕ) < a
  have step : ∀ j (hj : j + 1 < 2 * k + 1),
      (P (f ⟨j, by omega⟩) ↔ ¬ P (f ⟨j + 1, hj⟩)) := by
    intro j hj
    have hadj : (cycleGraph (2 * k + 1)).Adj ⟨j, by omega⟩ ⟨j + 1, hj⟩ :=
      pathGraph_le_cycleGraph (pathGraph_adj.mpr (Or.inl rfl))
    exact adj_side (f.toHom.map_adj hadj)
  have par : ∀ j (hj : j < 2 * k + 1),
      (P (f ⟨j, hj⟩) ↔ (P (f ⟨0, by omega⟩) ↔ j % 2 = 0)) := by
    intro j
    induction j with
    | zero => intro hj; simp
    | succ j ih =>
      intro hj
      have s := step j hj
      have := ih (by omega)
      rcases Nat.mod_two_eq_zero_or_one j with h | h
      · have h' : (j + 1) % 2 = 1 := by omega
        simp only [h, h'] at this ⊢
        simp at this ⊢
        tauto
      · have h' : (j + 1) % 2 = 0 := by omega
        simp only [h, h'] at this ⊢
        simp at this ⊢
        tauto
  have hlast : (cycleGraph (2 * k + 1)).Adj ⟨2 * k, by omega⟩ ⟨0, by omega⟩ := by
    rw [cycleGraph_adj']
    right
    rw [Fin.val_sub]
    rw [show 2 * k + 1 - 2 * k + 0 = 1 by omega, Nat.mod_eq_of_lt (by omega)]
  have h1 := adj_side (f.toHom.map_adj hlast)
  have h2 := par (2 * k) (by omega)
  simp only [Nat.mul_mod_right] at h2
  change P _ ↔ ¬ P _ at h1
  tauto

/-- The path that puts position `i` on side `A = [0, m)` iff `i` is even xor `b` fails. -/
def pathMap (n m l : ℕ) (hm : 2 * m ≤ n) (b : Bool) (e : Fin l ↪ Fin m) (i : Fin l) : Fin n :=
  if ((i : ℕ) % 2 = 0 ↔ b = true) then ⟨e i, by omega⟩ else ⟨m + e i, by omega⟩

lemma pathMap_lt (n m l : ℕ) (hm : 2 * m ≤ n) (b : Bool) (e : Fin l ↪ Fin m) (i : Fin l) :
    ((pathMap n m l hm b e i : ℕ) < m ↔ ((i : ℕ) % 2 = 0 ↔ b = true)) := by
  unfold pathMap
  split_ifs with h
  · simp [h]
  · simp [h]

lemma pathMap_val (n m l : ℕ) (hm : 2 * m ≤ n) (b : Bool) (e : Fin l ↪ Fin m) (i : Fin l) :
    (pathMap n m l hm b e i : ℕ) % m = e i := by
  have := (e i).isLt
  unfold pathMap
  split_ifs <;> simp [Nat.mod_eq_of_lt this]

lemma pathMap_adj (n m l : ℕ) (hm : 2 * m ≤ n) (b : Bool) (e : Fin l ↪ Fin m) {i j : Fin l}
    (h : (pathGraph l).Adj i j) :
    (bipGraph n m).Adj (pathMap n m l hm b e i) (pathMap n m l hm b e j) := by
  rw [pathGraph_adj] at h
  have hi := pathMap_lt n m l hm b e i
  have hj := pathMap_lt n m l hm b e j
  have hpar : ((i : ℕ) % 2 = 0 ↔ ¬ (j : ℕ) % 2 = 0) := by omega
  show ((pathMap n m l hm b e i : ℕ) < m ∧ m ≤ (pathMap n m l hm b e j : ℕ)) ∨
    ((pathMap n m l hm b e j : ℕ) < m ∧ m ≤ (pathMap n m l hm b e i : ℕ))
  by_cases hb : b = true <;> by_cases h0 : (i : ℕ) % 2 = 0 <;> simp_all

def pathCopy (n m l : ℕ) (hm : 2 * m ≤ n) (b : Bool) (e : Fin l ↪ Fin m) :
    Copy (pathGraph l) (bipGraph n m) where
  toHom := ⟨pathMap n m l hm b e, fun h => pathMap_adj n m l hm b e h⟩
  injective' := by
    intro i j h
    have h' : pathMap n m l hm b e i = pathMap n m l hm b e j := h
    have := congrArg (fun v : Fin n => (v : ℕ) % m) h'
    simp only [pathMap_val] at this
    exact e.injective (Fin.ext this)

lemma pathCopy_apply (n m l : ℕ) (hm : 2 * m ≤ n) (b : Bool) (e : Fin l ↪ Fin m) (i : Fin l) :
    pathCopy n m l hm b e i = pathMap n m l hm b e i := rfl

lemma lab_ge (n m l : ℕ) (hm : 2 * m ≤ n) (hl : 1 ≤ l) :
    2 * m.descFactorial l ≤ (bipGraph n m).labelledCopyCount (pathGraph l) := by
  classical
  have hΦ : Function.Injective (fun p : Bool × (Fin l ↪ Fin m) => pathCopy n m l hm p.1 p.2) := by
    rintro ⟨b, e⟩ ⟨b', e'⟩ h
    have hf : ∀ i, pathMap n m l hm b e i = pathMap n m l hm b' e' i := fun i => by
      have := congrArg (fun g : Copy (pathGraph l) (bipGraph n m) => g i) h
      simpa only [pathCopy_apply] using this
    have h0 := hf ⟨0, by omega⟩
    have hb : b = b' := by
      have a1 := pathMap_lt n m l hm b e ⟨0, by omega⟩
      have a2 := pathMap_lt n m l hm b' e' ⟨0, by omega⟩
      rw [h0] at a1
      simp only [Nat.zero_mod] at a1 a2
      cases b <;> cases b' <;> simp_all
    subst hb
    refine Prod.ext rfl ?_
    ext i
    have := congrArg (fun v : Fin n => (v : ℕ) % m) (hf i)
    simpa only [pathMap_val] using this
  have := Nat.card_le_card_of_injective _ hΦ
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin l ↪ Fin m), Fintype.card_embedding_eq,
    Nat.card_eq_fintype_card (α := Bool)] at this
  simp only [Fintype.card_bool, Fintype.card_fin] at this
  simp only [labelledCopyCount, ← Nat.card_eq_fintype_card]
  exact this

lemma count_ge (n l : ℕ) (hl : 2 ≤ l) :
    (n / 2 + 1 - l) ^ l ≤ (bipGraph n (n / 2)).copyCount (pathGraph l) := by
  have h1 := lab_ge n (n / 2) l (by omega) (by omega)
  have h2 := labelled_eq (T := pathGraph l) (A := bipGraph n (n / 2))
  have h3 := path_aut (N := l)
  have h4 := Nat.pow_sub_le_descFactorial (n / 2) l
  have : (bipGraph n (n / 2)).labelledCopyCount (pathGraph l) ≤
      2 * (bipGraph n (n / 2)).copyCount (pathGraph l) := by
    rw [h2]; exact Nat.mul_le_mul_right _ h3
  omega

end PathLowerAux

open PathLowerAux in
theorem solution (k l : ℕ) (hk : 1 ≤ k) (hl : 2 ≤ l) :
    (∀ n : ℕ, EvenCycleTuran.C4Count.CycleFree {2 * k + 1}
      (EvenCycleTuran.PathCount.bipGraph n (n / 2))) ∧
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop,
        (1 + ε n) * ((n : ℝ) / 2) ^ l ≤
          ((EvenCycleTuran.PathCount.bipGraph n (n / 2)).copyCount
            (SimpleGraph.pathGraph l) : ℝ) := by
  refine ⟨fun n a ha => ?_, ?_⟩
  · rw [Set.mem_singleton_iff] at ha
    subst ha
    exact odd_free k n (n / 2) hk
  refine ⟨fun n => (1 - (2 * l : ℝ) / n) ^ l - 1, ?_, ?_⟩
  · have := ((tendsto_const_div_atTop_nhds_zero_nat (2 * l : ℝ)).const_sub 1).pow l
    simpa using this.sub_const 1
  · filter_upwards [Filter.eventually_ge_atTop (2 * l + 1)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hc := count_ge n l hl
    have hcast : ((n : ℝ) / 2 - l) ≤ ((n / 2 + 1 - l : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      have : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
        have := Nat.lt_succ_iff.mp (Nat.lt_mul_div_succ n (show 0 < 2 by norm_num))
        exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
      linarith
    have hnn : (0 : ℝ) ≤ (n : ℝ) / 2 - l := by
      have : (2 * l + 1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    calc (1 + ((1 - (2 * l : ℝ) / n) ^ l - 1)) * ((n : ℝ) / 2) ^ l
        = ((n : ℝ) / 2 - l) ^ l := by
          rw [add_sub_cancel, ← mul_pow]
          congr 1
          field_simp
      _ ≤ ((n / 2 + 1 - l : ℕ) : ℝ) ^ l := pow_le_pow_left₀ hnn hcast l
      _ ≤ _ := by exact_mod_cast hc
