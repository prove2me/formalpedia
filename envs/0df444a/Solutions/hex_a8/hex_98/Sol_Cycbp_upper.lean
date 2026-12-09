-- Prove2me | solution 1 for Cycbp.upper
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T08:01:54.447989+00:00
-- url     : https://prove2.me/submissions/3a7b7d90-5dad-456c-8fe5-0e186afc8207

import Definitions.hex_01.hex_09.Def_Cycbp_Extract
import Definitions.hex_fc.hex_47.Def_Cycbp_Far
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath
import Theorems.hex_69.hex_e3.Thm_Cycbp_step_map
import Theorems.hex_0a.hex_7f.Thm_Cycbp_orderk_le
import Theorems.hex_d8.hex_e4.Thm_Cycbp_far_pairs
import Theorems.hex_28.hex_fb.Thm_Cycbp_close_pairs
import Theorems.hex_5d.hex_48.Thm_Cycbp_comp_lift

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

theorem proc_mono (k : ℕ) (G : SimpleGraph V) : Monotone (proc k G) :=
  monotone_nat_of_le_succ fun i => by rw [proc_succ]; exact le_step k _

/-- Once the process repeats a graph it is constant from then on. -/
theorem proc_eq_of_stable {k : ℕ} {G : SimpleGraph V} {i : ℕ}
    (h : proc k G i = proc k G (i + 1)) : ∀ j, i ≤ j → proc k G j = proc k G i := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j _ ih => rw [proc_succ, ih, ← proc_succ, ← h]

/-- On a finite vertex set the process stabilises. -/
theorem exists_proc_stable [Finite V] (k : ℕ) (G : SimpleGraph V) :
    ∃ i, proc k G i = proc k G (i + 1) := by
  by_contra hne
  push Not at hne
  have hsm : StrictMono (proc k G) :=
    strictMono_nat_of_lt_succ fun i =>
      lt_of_le_of_ne (proc_mono k G (Nat.le_succ i)) (hne i)
  have : Finite (SimpleGraph V) := by
    classical
    have := Fintype.ofFinite V
    infer_instance
  exact not_injective_infinite_finite _ hsm.injective

theorem proc_runTime_stable [Finite V] (k : ℕ) (G : SimpleGraph V) :
    proc k G (runTime k G) = proc k G (runTime k G + 1) :=
  Nat.sInf_mem (exists_proc_stable k G)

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

/-- A path walk gives a path function, with values in its support. -/
theorem pathFn_of_walk {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    IsPathFn G (p.length + 1) (fun i => p.getVert i) a b ∧ ∀ i, p.getVert i ∈ p.support := by
  refine ⟨⟨by omega, p.getVert_zero, ?_, ?_, ?_⟩, fun i => p.getVert_mem_support i⟩
  · simp only [Nat.add_sub_cancel]; exact p.getVert_length
  · intro i hi
    exact p.adj_getVert_succ (by omega)
  · intro i j hi hj e
    rw [p.getVert_eq_support_getElem (by omega), p.getVert_eq_support_getElem (by omega)] at e
    exact (hp.support_nodup.getElem_inj_iff).mp e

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

set_option linter.unusedSimpArgs false

universe u

variable {V : Type u} {k : ℕ}

/-- A walk of `H` whose edges join `G`-reachable vertices joins `G`-reachable vertices. -/
theorem reach_of_walk {G H : SimpleGraph V} (hH : ∀ a b, H.Adj a b → G.Reachable a b) {a b : V}
    (w : H.Walk a b) : G.Reachable a b := by
  induction w with
  | nil => exact Reachable.refl _
  | cons h w ih => exact (hH _ _ h).trans ih

/-- **(Comp), part 1.** The process never joins two components. -/
theorem reach_proc (G : SimpleGraph V) : ∀ i a b, (proc k G i).Adj a b → G.Reachable a b := by
  intro i
  induction i with
  | zero => intro a b h; exact (show G.Adj a b from h).reachable
  | succ i ih =>
    intro a b h
    rw [proc_succ] at h
    rcases h with h | ⟨-, w, -, -⟩
    · exact ih a b h
    · exact reach_of_walk ih w

theorem pathFn_reach {G H : SimpleGraph V} (hH : ∀ a b, H.Adj a b → G.Reachable a b) {n : ℕ}
    {f : ℕ → V} {x y : V} (hf : IsPathFn H n f x y) : ∀ t, t < n → G.Reachable x (f t) := by
  intro t
  induction t with
  | zero => intro _; rw [hf.start]
  | succ t ih => intro ht; exact (ih (by omega)).trans (hH _ _ (hf.adj t (by omega)))

end Cycbp

open Cycbp
open SimpleGraph
set_option linter.unusedSimpArgs false
universe u
variable {V : Type u} {k : ℕ}

open Classical in
/-- **Proposition "upper bound".** For odd `k ≥ 5`, every graph on `n ≥ k` vertices has
`τ_k(G) ≤ max((k+1)/2, r(n,k))`. -/
theorem solution {n : ℕ} (hk5 : 5 ≤ k) (hko : k % 2 = 1) (G : SimpleGraph (Fin n)) :
    runTime k G ≤ max ((k + 1) / 2) (r n k) := by
  set R := max ((k + 1) / 2) (r n k) with hR
  apply runTime_le
  apply le_antisymm (proc_mono k G (Nat.le_succ R))
  intro x y h
  have hR1 := h
  rw [proc_succ] at h
  rcases h with h | ⟨hxy, hp⟩
  · exact h
  obtain ⟨f, hf⟩ := hp.exists_isPathFn
  set S := Finset.univ.filter (G.Reachable x) with hSdef
  have hreachf := pathFn_reach (reach_proc (k := k) G R) hf
  have hfS : ∀ t, t < k → f t ∈ S := fun t ht => by
    rw [hSdef, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hreachf t ht⟩
  have hSk : k ≤ S.card := by
    rw [← pset_card hf]
    exact Finset.card_le_card (fun z hz => by obtain ⟨t, ht, rfl⟩ := mem_pset.mp hz; exact hfS t ht)
  have hyR : G.Reachable x y := by
    have := hreachf (k - 1) (by have := hf.pos; omega); rwa [hf.stop] at this
  have hxS : x ∈ S := by rw [← hf.start]; exact hfS 0 hf.pos
  have hyS : y ∈ S := by rw [← hf.stop]; exact hfS _ (by have := hf.pos; omega)
  have hSclosed : ∀ a b, a ∈ S → G.Reachable a b → b ∈ S := fun a b ha hab => by
    rw [hSdef, Finset.mem_filter] at ha ⊢; exact ⟨Finset.mem_univ _, ha.2.trans hab⟩
  let e := Function.Embedding.subtype (fun z => z ∈ S)
  have back : ∀ i (a b : {z // z ∈ S}), (proc k (G.comap e) i).Adj a b → (proc k G i).Adj a b := by
    intro i a b hab
    have hle := proc_le_proc (k := k) (map_comap_le e G) i
    rw [proc_map] at hle
    exact hle ((SimpleGraph.map_adj e _ _ _).mpr ⟨a, b, hab, rfl, rfl⟩)
  rcases (by omega : k = S.card ∨ k + 1 ≤ S.card) with hS | hS
  · -- the component has exactly k vertices: Proposition "orderk" and (Comp)
    have hcard : Fintype.card {z // z ∈ S} = k := by rw [Fintype.card_coe]; exact hS.symm
    have hτ := orderk_le hk5 hko (G.comap e) hcard
    have hst := proc_runTime_stable k (G.comap e)
    have e1 := proc_eq_of_stable hst R (by omega)
    have e2 := proc_eq_of_stable hst (R + 1) (by omega)
    have h1 := comp_lift G (fun z => z ∈ S) hSclosed (R + 1) ⟨x, hxS⟩ ⟨y, hyS⟩ hR1
    rw [e2, ← e1] at h1
    exact back R _ _ h1
  · -- the component has at least k+1 vertices
    -- G has a k-path in the component of x
    obtain ⟨q, a, b, hQ, hxa⟩ : ∃ q a b, IsPathFn G k q a b ∧ G.Reachable x a := by
      by_contra hno
      push Not at hno
      -- then nothing is ever added inside S
      have stay : ∀ i (u v : Fin n), u ∈ S → (proc k G i).Adj u v → G.Adj u v := by
        intro i
        induction i with
        | zero => intro u v _ h; exact h
        | succ i ih =>
          intro u v hu h
          rw [proc_succ] at h
          rcases h with h | ⟨-, hp'⟩
          · exact ih u v hu h
          obtain ⟨g, hg⟩ := hp'.exists_isPathFn
          have hgS : ∀ t, t < k → g t ∈ S := fun t ht =>
            hSclosed _ _ hu (pathFn_reach (reach_proc (k := k) G i) hg t ht)
          have hgG : IsPathFn G k g u v :=
            ⟨hg.pos, hg.start, hg.stop, fun t ht => ih _ _ (hgS t (by omega)) (hg.adj t ht), hg.inj⟩
          exact absurd (Finset.mem_filter.mp hu).2 (hno g u v hgG)
      exact hno f x y ⟨hf.pos, hf.start, hf.stop,
        fun t ht => stay R _ _ (hfS t (by omega)) (hf.adj t ht), hf.inj⟩ (Reachable.refl _)
    by_cases hadj : G.Adj x y
    · exact le_proc k G R hadj
    obtain ⟨w, hwp, hwl⟩ := hyR.exists_path_of_dist
    obtain ⟨hP, -⟩ := pathFn_of_walk w hwp
    have hdn : w.length + 1 ≤ n := by
      have := pset_card hP
      have := Finset.card_le_univ (pset (w.length + 1) (fun i => w.getVert i))
      simp only [Fintype.card_fin] at this
      omega
    by_cases hd : w.length + 2 ≤ k
    · have := close_pairs hk5 hko hxy hadj hP hd hQ hxa hS
      exact proc_mono k G (le_max_left _ _) this
    · have := far_pairs hk5 hko hP (by omega)
      refine proc_mono k G (max_le_max le_rfl ?_) this
      exact Nat.clog_mono_right _ (by omega)
