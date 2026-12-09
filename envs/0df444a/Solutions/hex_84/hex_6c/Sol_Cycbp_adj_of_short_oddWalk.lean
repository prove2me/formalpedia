-- Prove2me | solution 1 for Cycbp.adj_of_short_oddWalk
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:44:06.437149+00:00
-- url     : https://prove2.me/submissions/0a0c0bf0-3417-45c4-b98f-bf53e3613d44

import Definitions.hex_01.hex_09.Def_Cycbp_Extract
import Definitions.hex_25.hex_4d.Def_Cycbp_CyclePend
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath
import Theorems.hex_69.hex_e3.Thm_Cycbp_step_map
import Theorems.hex_e7.hex_9b.Thm_Cycbp_adj_of_oddWalk_cycle
import Theorems.hex_59.hex_8a.Thm_Cycbp_ShortAux_path_from
import Theorems.hex_f4.hex_d5.Thm_Cycbp_ShortAux_walk_reach
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.List.GetD
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

@[simp] theorem proc_zero (k : ℕ) (G : SimpleGraph V) : proc k G 0 = G := rfl

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

theorem proc_mono (k : ℕ) (G : SimpleGraph V) : Monotone (proc k G) :=
  monotone_nat_of_le_succ fun i => by rw [proc_succ]; exact le_step k _

/-- τ_k(G) ≤ t as soon as `G_t = G_{t+1}`. -/
theorem runTime_le {k : ℕ} {G : SimpleGraph V} {t : ℕ}
    (h : proc k G t = proc k G (t + 1)) : runTime k G ≤ t :=
  Nat.sInf_le h

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

theorem HasKPath.exists_isPathFn {k : ℕ} {x y : V} (h : HasKPath G k x y) :
    ∃ f : ℕ → V, IsPathFn G k f x y := by
  obtain ⟨p, hp, hl⟩ := h
  refine ⟨fun i => p.getVert i, ⟨by omega, p.getVert_zero, ?_, ?_, ?_⟩⟩
  · rw [show k - 1 = p.length by omega]
    exact p.getVert_length
  · intro i hi
    exact p.adj_getVert_succ (by omega)
  · intro i j hi hj e
    rw [p.getVert_eq_support_getElem (by omega), p.getVert_eq_support_getElem (by omega)] at e
    exact (hp.support_nodup.getElem_inj_iff).mp e

/-- Monotonicity: a path in `G` is a path in any `H ≥ G`. -/
theorem IsPathFn.mono {H : SimpleGraph V} (hGH : G ≤ H) {k : ℕ} {f : ℕ → V} {x y : V}
    (h : IsPathFn G k f x y) : IsPathFn H k f x y :=
  ⟨h.pos, h.start, h.stop, fun i hi => hGH (h.adj i hi), h.inj⟩

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- A walk from inside `M` to outside `M` crosses an edge leaving `M`. -/
theorem exit_edge (M : Set V) {a b : V} (w : G.Walk a b) : a ∈ M → b ∉ M →
    ∃ c z, c ∈ M ∧ z ∉ M ∧ G.Adj c z := by
  induction w with
  | nil => intro ha hb; exact absurd ha hb
  | @cons a' v b' h w ih =>
    intro ha hb
    by_cases hm : v ∈ M
    · exact ih hm hb
    · exact ⟨a', v, ha, hm, h⟩

variable [DecidableEq V]

end Cycbp

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

theorem mem_pset {n : ℕ} {f : ℕ → V} {z : V} : z ∈ pset n f ↔ ∃ i, i < n ∧ f i = z := by
  simp [pset]

theorem pset_card_le (n : ℕ) (f : ℕ → V) : (pset n f).card ≤ n := by
  unfold pset; exact (Finset.card_image_le).trans (by simp)

theorem pset_card {n : ℕ} {f : ℕ → V} {a b : V} (hf : IsPathFn G n f a b) : (pset n f).card = n := by
  unfold pset
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj e
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  exact hf.inj i j hi hj e

end Cycbp

namespace Cycbp

open SimpleGraph

universe u v

variable {V : Type u} {W : Type v}

theorem proc_map (f : V ↪ W) (G : SimpleGraph V) (k i : ℕ) :
    proc k (G.map f) i = (proc k G i).map f := by
  induction i with
  | zero => rfl
  | succ i ih => rw [proc_succ, proc_succ, ih, step_map]

end Cycbp

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

section Mono

variable {V : Type u}

theorem step_le_step {k : ℕ} {G H : SimpleGraph V} (h : G ≤ H) : step k G ≤ step k H := by
  intro x y hxy
  rcases hxy with hG | ⟨hne, hp⟩
  · exact Or.inl (h hG)
  · obtain ⟨f, hf⟩ := hp.exists_isPathFn
    exact Or.inr ⟨hne, (hf.mono h).hasKPath⟩

/-- **(Mono).** `G ≤ H` implies `G_i ≤ H_i` for every `i`. -/
theorem proc_le_proc {k : ℕ} {G H : SimpleGraph V} (h : G ≤ H) (i : ℕ) : proc k G i ≤ proc k H i := by
  induction i with
  | zero => exact h
  | succ i ih => rw [proc_succ, proc_succ]; exact step_le_step ih

theorem le_proc (k : ℕ) (G : SimpleGraph V) (i : ℕ) : G ≤ proc k G i :=
  proc_mono k G (Nat.zero_le i)

end Mono

namespace Blk

end Blk

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {k : ℕ}

theorem proc_proc {V : Type u} (k : ℕ) (G : SimpleGraph V) (a b : ℕ) :
    proc k (proc k G a) b = proc k G (b + a) := by
  unfold proc; rw [Function.iterate_add_apply]

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

namespace ShortAux

variable {V : Type u}

/-- A walk inside `M` lifts to the induced graph, with the same length. -/
theorem walk_lift {G' : SimpleGraph V} (M : Finset V) {u v : V} (p : G'.Walk u v) :
    (∀ z ∈ p.support, z ∈ M) → ∀ (hu : u ∈ M) (hv : v ∈ M),
      ∃ q : (G'.comap (Function.Embedding.subtype (· ∈ M))).Walk ⟨u, hu⟩ ⟨v, hv⟩,
        q.length = p.length := by
  induction p with
  | nil => intro _ hu hv; exact ⟨Walk.nil, rfl⟩
  | @cons a b c h p ih =>
    intro hs ha hc
    have hb : b ∈ M := hs b (by simp)
    obtain ⟨q, hq⟩ := ih (fun z hz => hs z (by simp [hz])) hb hc
    exact ⟨Walk.cons (show (G'.comap (Function.Embedding.subtype (· ∈ M))).Adj ⟨a, ha⟩ ⟨b, hb⟩
      from h) q, by rw [Walk.length_cons, Walk.length_cons, hq]⟩

theorem pathFn_reach_ind {G' : SimpleGraph V} (M : Finset V) {n : ℕ} {g : ℕ → V} {u v : V}
    (hg : IsPathFn G' n g u v) (hgM : ∀ t, t < n → g t ∈ M) (hu : u ∈ M) :
    ∀ t (ht : t < n), (G'.comap (Function.Embedding.subtype (· ∈ M))).Reachable ⟨u, hu⟩
      ⟨g t, hgM t ht⟩ := by
  intro t
  induction t with
  | zero =>
    intro ht
    rw [show (⟨g 0, hgM 0 ht⟩ : {z // z ∈ M}) = ⟨u, hu⟩ from Subtype.ext hg.start]
  | succ t ih =>
    intro ht
    exact (ih (by omega)).trans (Adj.reachable
      (show (G'.comap (Function.Embedding.subtype (· ∈ M))).Adj ⟨g t, hgM t (by omega)⟩
        ⟨g (t + 1), hgM (t + 1) ht⟩ from hg.adj t ht))

theorem pathFn_lift {G' : SimpleGraph V} (M : Finset V) {n : ℕ} {g : ℕ → V} {u v : V}
    (hg : IsPathFn G' n g u v) (hgM : ∀ t, t < n → g t ∈ M) (hu : u ∈ M) (hv : v ∈ M) :
    ∃ g' : ℕ → {z // z ∈ M},
      IsPathFn (G'.comap (Function.Embedding.subtype (· ∈ M))) n g' ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical
  let g' : ℕ → {z // z ∈ M} := fun t => if h : g t ∈ M then ⟨g t, h⟩ else ⟨u, hu⟩
  have ef : ∀ t, t < n → (g' t).val = g t := fun t ht => by simp only [g', dif_pos (hgM t ht)]
  have hn := hg.pos
  refine ⟨g', ⟨hn, Subtype.ext (by rw [ef 0 hn, hg.start]),
    Subtype.ext (by rw [ef _ (by omega), hg.stop]), ?_, ?_⟩⟩
  · intro t ht
    show G'.Adj (g' t).val (g' (t + 1)).val
    rw [ef t (by omega), ef (t + 1) ht]
    exact hg.adj t ht
  · intro t₁ t₂ h₁ h₂ e
    exact hg.inj _ _ h₁ h₂ (by rw [← ef _ h₁, ← ef _ h₂, e])

theorem back_adj (G' : SimpleGraph V) (M : Finset V) (k i : ℕ) {a b : {z // z ∈ M}}
    (h : (proc k (G'.comap (Function.Embedding.subtype (· ∈ M))) i).Adj a b) :
    (proc k G' i).Adj a.val b.val := by
  have hle := proc_le_proc (k := k) (map_comap_le (Function.Embedding.subtype (· ∈ M)) G') i
  rw [proc_map] at hle
  exact hle ((SimpleGraph.map_adj _ _ _ _).mpr ⟨a, b, h, rfl, rfl⟩)

theorem extend [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) {k : ℕ}
    (hcard : k + 1 ≤ Fintype.card V) (M0 : Finset V) (hM0 : k ≤ M0.card) {x : V} (hx : x ∈ M0) :
    ∃ M : Finset V, M0 ⊆ M ∧ M.card ≤ M0.card + 1 ∧ k + 1 ≤ M.card ∧
      ∀ m ∈ M, m ∈ M0 ∨ ∃ c ∈ M0, G.Adj c m := by
  classical
  by_cases h : k + 1 ≤ M0.card
  · exact ⟨M0, subset_rfl, by omega, h, fun m hm => Or.inl hm⟩
  · have : ∃ v, v ∉ M0 := by
      by_contra hno
      push Not at hno
      have : M0 = Finset.univ := Finset.eq_univ_of_forall hno
      rw [this, Finset.card_univ] at h
      omega
    obtain ⟨v, hv⟩ := this
    obtain ⟨wv⟩ := hconn.preconnected x v
    obtain ⟨c, z, hc, hz, hcz⟩ := exit_edge (M0 : Set V) wv (Finset.mem_coe.mpr hx)
      (fun e => hv (Finset.mem_coe.mp e))
    have hz' : z ∉ M0 := fun e => hz (Finset.mem_coe.mpr e)
    have hcard' : (insert z M0).card = M0.card + 1 := Finset.card_insert_of_notMem hz'
    refine ⟨insert z M0, Finset.subset_insert _ _, by omega, by omega, ?_⟩
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hm
    · exact Or.inr ⟨c, Finset.mem_coe.mp hc, hcz⟩
    · exact Or.inl hm

end ShortAux

end Cycbp

open Cycbp
open SimpleGraph
universe u

open ShortAux in
theorem solution {V : Type u} [Fintype V] {k : ℕ} (hk : 4 ≤ k) (heven : Even k)
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : k + 1 ≤ Fintype.card V)
    (hτ : 0 < runTime k G) {x y : V} (hxy : x ≠ y) (w : G.Walk x y) (hw : Odd w.length)
    {L : ℕ} (hL : w.length ≤ L) :
    (proc k G (2 + (k + L + 2) ^ 2)).Adj x y := by
  classical
  have hk2 : 2 ≤ k := by omega
  have hGG1 : G ≤ proc k G 1 := le_proc k G 1
  have hG1G2 : proc k G 1 ≤ proc k G 2 := proc_mono k G (by norm_num)
  have hGG2 : G ≤ proc k G 2 := hGG1.trans hG1G2
  -- an edge added in round 1
  obtain ⟨a, b, hab1, hnab⟩ : ∃ a b, (proc k G 1).Adj a b ∧ ¬ G.Adj a b := by
    by_contra hno
    push Not at hno
    have : proc k G 0 = proc k G (0 + 1) :=
      le_antisymm (proc_mono k G (Nat.zero_le 1)) (fun a b h => hno a b h)
    have := runTime_le this
    omega
  have hab' := hab1
  rw [show (1 : ℕ) = 0 + 1 from rfl, proc_succ, proc_zero] at hab'
  rcases hab' with h | ⟨-, hp⟩
  · exact absurd h hnab
  obtain ⟨f, hf⟩ := hp.exists_isPathFn
  obtain ⟨g, z, hg⟩ := path_from hk2 hconn hGG1 hf hab1 x
  have hg2 : IsPathFn (proc k G 2) k g x z := hg.mono hG1G2
  have hxz : (proc k G 2).Adj x z := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, proc_succ]
    refine Or.inr ⟨fun e => ?_, hg.hasKPath⟩
    have := hg.inj 0 (k - 1) (by omega) (by omega) (by rw [hg.start, hg.stop, e])
    omega
  -- the vertex set
  set M0 := w.support.toFinset ∪ pset k g with hM0
  have hM0k : k ≤ M0.card :=
    (pset_card hg).symm.le.trans (Finset.card_le_card Finset.subset_union_right)
  have hM0c : M0.card ≤ L + 1 + k := by
    have h1 : M0.card ≤ _ := Finset.card_union_le w.support.toFinset (pset k g)
    have h2 : w.support.toFinset.card ≤ w.length + 1 := by
      have := List.toFinset_card_le w.support
      rwa [Walk.length_support] at this
    have h3 := pset_card_le k g
    omega
  have hxM0 : x ∈ M0 := Finset.mem_union_left _ (List.mem_toFinset.mpr w.start_mem_support)
  obtain ⟨M, hsub, hMc, hMk, hMgen⟩ := extend hconn hcard M0 hM0k hxM0
  have hxM : x ∈ M := hsub hxM0
  have hyM : y ∈ M := hsub (Finset.mem_union_left _ (List.mem_toFinset.mpr w.end_mem_support))
  have hzM : z ∈ M :=
    hsub (Finset.mem_union_right _ (mem_pset.mpr ⟨k - 1, by omega, hg.stop⟩))
  have hwM : ∀ v ∈ (w.mapLe hGG2).support, v ∈ M := fun v hv => by
    rw [Walk.support_mapLe_eq_support] at hv
    exact hsub (Finset.mem_union_left _ (List.mem_toFinset.mpr hv))
  have hgM : ∀ t, t < k → g t ∈ M :=
    fun t ht => hsub (Finset.mem_union_right _ (mem_pset.mpr ⟨t, ht, rfl⟩))
  set H := (proc k G 2).comap (Function.Embedding.subtype (· ∈ M)) with hH
  have h0 : ∀ m (hm : m ∈ M), m ∈ M0 → H.Reachable ⟨x, hxM⟩ ⟨m, hm⟩ := by
    intro m hm hm0
    rcases Finset.mem_union.mp hm0 with h | h
    · exact walk_reach M (w.mapLe hGG2) hwM hxM m hm
        (by rw [Walk.support_mapLe_eq_support]; exact List.mem_toFinset.mp h)
    · obtain ⟨t, ht, rfl⟩ := mem_pset.mp h
      exact pathFn_reach_ind M hg2 hgM hxM t ht
  have hreach : ∀ m (hm : m ∈ M), H.Reachable ⟨x, hxM⟩ ⟨m, hm⟩ := by
    intro m hm
    rcases hMgen m hm with h | ⟨c, hc, hcm⟩
    · exact h0 m hm h
    · exact (h0 c (hsub hc) hc).trans
        (Adj.reachable (show H.Adj ⟨c, hsub hc⟩ ⟨m, hm⟩ from hGG2 hcm))
  have hHconn : H.Connected :=
    (connected_iff_exists_forall_reachable H).mpr ⟨⟨x, hxM⟩, fun ⟨m, hm⟩ => hreach m hm⟩
  have hcardM : k + 1 ≤ Fintype.card {z // z ∈ M} := by rw [Fintype.card_coe]; exact hMk
  obtain ⟨g', hg'⟩ := pathFn_lift M hg2 hgM hxM hzM
  obtain ⟨w', hw'⟩ := walk_lift M (w.mapLe hGG2) hwM hxM hyM
  have hodd : Odd w'.length := by rw [hw', Walk.length_mapLe]; exact hw
  have hxyH : (⟨x, hxM⟩ : {z // z ∈ M}) ≠ ⟨y, hyM⟩ := fun e => hxy (congrArg Subtype.val e)
  have key := adj_of_oddWalk_cycle hk heven hHconn hcardM hg'
    (show H.Adj ⟨x, hxM⟩ ⟨z, hzM⟩ from hxz) hxyH w' hodd
  have key2 := back_adj (proc k G 2) M k _ key
  rw [proc_proc] at key2
  refine proc_mono k G ?_ key2
  rw [Fintype.card_coe]
  have hMb : M.card ≤ k + L + 2 := by omega
  have := Nat.pow_le_pow_left hMb 2
  omega
