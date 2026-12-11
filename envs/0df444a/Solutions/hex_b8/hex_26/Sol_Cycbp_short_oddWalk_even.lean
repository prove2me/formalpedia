-- Prove2me | solution 1 for Cycbp.short_oddWalk_even
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T12:20:31.526063+00:00
-- url     : https://prove2.me/submissions/b57e93ba-7d3e-4fa2-854c-45b7dfee4bc2

import Definitions.hex_01.hex_09.Def_Cycbp_Extract
import Definitions.hex_fc.hex_47.Def_Cycbp_Far
import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE
import Definitions.hex_cc.hex_fd.Def_FMS1_Even_Upper_NonBip_RepSum
import Definitions.hex_64.hex_f2.Def_FMS1_Even_Upper_NonBip_MidPath
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath
import Theorems.hex_4f.hex_c0.Thm_Cycbp_hasKPath_map_iff
import Theorems.hex_69.hex_e3.Thm_Cycbp_step_map
import Theorems.hex_f5.hex_c7.Thm_Cycbp_proc_le_proc
import Theorems.hex_e7.hex_19.Thm_Cycbp_bounded_host_even
import Mathlib.Tactic.LinearCombination
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.GetD
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.IntervalCases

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

open SimpleGraph

universe u

variable {V : Type u}

theorem nodup_append_of {l₁ l₂ : List V} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (hd : ∀ z ∈ l₁, z ∉ l₂) : (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => simpa using h₂
  | cons a l ih =>
    rw [List.nodup_cons] at h₁
    rw [List.cons_append, List.nodup_cons, List.mem_append]
    exact ⟨fun h => h.elim h₁.1 (hd a (by simp)), ih h₁.2 (fun z hz => hd z (by simp [hz]))⟩

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem odd_length_iff_ne {G : SimpleGraph V} (c : G.Coloring Bool) {x y : V} (p : G.Walk x y) :
    Odd p.length ↔ c x ≠ c y := by
  rw [c.odd_length_iff_not_congr p]
  cases c x <;> cases c y <;> simp

/-- `D_ρ = (k-1)^(ρ-2) · ((k-1)² + 4(k-1) - 3)/2`. -/
def Dbd (k ρ : ℕ) : ℕ := (k - 1) ^ (ρ - 2) * (((k - 1) ^ 2 + 4 * (k - 1) - 3) / 2)

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-- The graph induced by `G` on the finite vertex set `S`. -/
abbrev ind (G : SimpleGraph V) (S : Finset V) : SimpleGraph {v // v ∈ S} :=
  G.comap (Function.Embedding.subtype (fun v => v ∈ S))

section Induced

variable {G : SimpleGraph V} {S : Finset V}

theorem ind_walk (G : SimpleGraph V) (S : Finset V) :
    ∀ {a b : V} (w : G.Walk a b), (∀ v ∈ w.support, v ∈ S) → ∀ (ha : a ∈ S) (hb : b ∈ S),
      ∃ w' : (ind G S).Walk ⟨a, ha⟩ ⟨b, hb⟩, w'.length = w.length := by
  intro a b w
  induction w with
  | nil => intro _ ha hb; exact ⟨Walk.nil, rfl⟩
  | @cons a c b hadj p ih =>
    intro hS ha hb
    have hc : c ∈ S := hS c (by simp)
    obtain ⟨w', hw'⟩ := ih (fun v hv => hS v (by simp [hv])) hc hb
    exact ⟨Walk.cons (show (ind G S).Adj ⟨a, ha⟩ ⟨c, hc⟩ from hadj) w', by simp [hw']⟩

theorem ind_reach_support {a b : V} (w : G.Walk a b) (hS : ∀ v ∈ w.support, v ∈ S) (ha : a ∈ S)
    {v : V} (hv : v ∈ w.support) (hvS : v ∈ S) : (ind G S).Reachable ⟨a, ha⟩ ⟨v, hvS⟩ := by
  classical
  obtain ⟨w', -⟩ := ind_walk G S (w.takeUntil v hv)
    (fun z hz => hS z (w.support_takeUntil_subset_support hv hz)) ha hvS
  exact ⟨w'⟩

theorem ind_reach_fn {k : ℕ} {R : ℕ → V} {s0 : V} (h0 : R 0 = s0) (hs0 : s0 ∈ S)
    (hadj : ∀ i, i + 1 < k → G.Adj (R i) (R (i + 1))) (hS : ∀ i, i < k → R i ∈ S) :
    ∀ i (hi : i < k), (ind G S).Reachable ⟨s0, hs0⟩ ⟨R i, hS i hi⟩
  | 0, hi => by
    subst h0
    exact Reachable.refl _
  | i + 1, hi => (ind_reach_fn h0 hs0 hadj hS i (by omega)).trans
      (Adj.reachable (show (ind G S).Adj ⟨R i, hS i (by omega)⟩ ⟨R (i + 1), hS (i + 1) hi⟩ from
        hadj i hi))

theorem ind_reach_mono {S' : Finset V} (hsub : ∀ v, v ∈ S → v ∈ S') :
    ∀ {a b : {v // v ∈ S}}, (ind G S).Reachable a b →
      (ind G S').Reachable ⟨a.1, hsub _ a.2⟩ ⟨b.1, hsub _ b.2⟩ := by
  rintro a b ⟨p⟩
  induction p with
  | nil => exact Reachable.refl _
  | @cons a c b hadj _ ih =>
    exact (Adj.reachable (show (ind G S').Adj ⟨a.1, hsub _ a.2⟩ ⟨c.1, hsub _ c.2⟩ from hadj)).trans ih

theorem ind_connected_of {x0 : V} (hx0 : x0 ∈ S)
    (h : ∀ v (hv : v ∈ S), (ind G S).Reachable ⟨x0, hx0⟩ ⟨v, hv⟩) : (ind G S).Connected := by
  have : Nonempty {v // v ∈ S} := ⟨⟨x0, hx0⟩⟩
  exact ⟨fun a b => (h a.1 a.2).symm.trans (h b.1 b.2)⟩

theorem ind_back (G : SimpleGraph V) (S : Finset V) (k i : ℕ) (a b : {v // v ∈ S})
    (h : (proc k (ind G S) i).Adj a b) : (proc k G i).Adj a.1 b.1 := by
  have hle := proc_le_proc (k := k)
    (map_comap_le (Function.Embedding.subtype (fun v => v ∈ S)) G) i
  rw [proc_map] at hle
  exact hle ((SimpleGraph.map_adj _ _ _ _).mpr ⟨a, b, h, rfl, rfl⟩)

theorem ind_pathFn {k : ℕ} {R : ℕ → V} {a b : V} (hR : IsPathFn G k R a b)
    (hS : ∀ i, i < k → R i ∈ S) :
    ∃ (R' : ℕ → {v // v ∈ S}) (a' b' : {v // v ∈ S}), IsPathFn (ind G S) k R' a' b' := by
  have hpos := hR.pos
  have h : HasKPath ((ind G S).map (Function.Embedding.subtype (fun v => v ∈ S))) k (R 0)
      (R (k - 1)) :=
    IsPathFn.hasKPath ⟨hpos, rfl, rfl, fun i hi => (SimpleGraph.map_adj _ _ _ _).mpr
      ⟨⟨R i, hS i (by omega)⟩, ⟨R (i + 1), hS (i + 1) hi⟩, hR.adj i hi, rfl, rfl⟩, hR.inj⟩
  have h' := (hasKPath_map_iff (Function.Embedding.subtype (fun v => v ∈ S)) (ind G S) k
    ⟨R 0, hS 0 hpos⟩ ⟨R (k - 1), hS _ (by omega)⟩).mp h
  obtain ⟨R', hR'⟩ := h'.exists_isPathFn
  exact ⟨R', _, _, hR'⟩

end Induced

theorem isPathFn_getVert {G : SimpleGraph V} {x y : V} (p : G.Walk x y) (hp : p.IsPath) {k : ℕ}
    (hk : 1 ≤ k) (hkl : k ≤ p.length + 1) : IsPathFn G k p.getVert x (p.getVert (k - 1)) :=
  ⟨hk, p.getVert_zero, rfl, fun i hi => p.adj_getVert_succ (by omega), fun i j hi hj e => by
    rw [p.getVert_eq_support_getElem (by omega), p.getVert_eq_support_getElem (by omega)] at e
    exact (hp.support_nodup.getElem_inj_iff).mp e⟩

theorem exists_adj_of_walk {G : SimpleGraph V} (S : Finset V) :
    ∀ {a b : V} (_ : G.Walk a b), a ∈ S → b ∉ S → ∃ u ∈ S, ∃ v, v ∉ S ∧ G.Adj u v := by
  intro a b p
  induction p with
  | nil => intro ha hb; exact absurd ha hb
  | @cons a c b hadj p ih =>
    intro ha hb
    by_cases hc : c ∈ S
    · exact ih hc hb
    · exact ⟨a, ha, c, hc, hadj⟩

/-- **Lemma X** (CT-EVEN, FINDINGS R2.2), for the trace of a walk. -/
theorem exists_host [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) {k : ℕ} (hk : 4 ≤ k)
    (hkev : k % 2 = 0) (hcard : k + 1 ≤ Fintype.card V) {a b : V} (q : G.Walk a b)
    (hq : q.IsPath) (hql : q.length + 1 = k) {x y : V} (w : G.Walk x y) :
    ∃ S : Finset V, (∀ v ∈ w.support, v ∈ S) ∧ (ind G S).Connected ∧
      (∃ (R : ℕ → V) (a' b' : V), IsPathFn G k R a' b' ∧ ∀ i, i < k → R i ∈ S) ∧
      k + 1 ≤ S.card ∧ S.card ≤ max (k + 1) (w.length + k + k / 2 - 2) := by
  classical
  have stepA : ∃ S : Finset V, (∀ v ∈ w.support, v ∈ S) ∧ (ind G S).Connected ∧
      (∃ (R : ℕ → V) (a' b' : V), IsPathFn G k R a' b' ∧ ∀ i, i < k → R i ∈ S) ∧
      S.card ≤ w.length + k + k / 2 - 2 := by
    -- a shortest walk from the trace of `w` to the `k`-path `q`
    have hex : ∃ n, ∃ (s p : V) (Z : G.Walk s p), s ∈ w.support ∧ p ∈ q.support ∧ Z.length = n := by
      obtain ⟨Z, -⟩ := hconn.exists_isPath x a
      exact ⟨Z.length, x, a, Z, w.start_mem_support, q.start_mem_support, rfl⟩
    obtain ⟨s, p, Z0, hs, hp, hZ0⟩ := Nat.find_spec hex
    have hmin : ∀ (s' p' : V) (Z' : G.Walk s' p'), s' ∈ w.support → p' ∈ q.support →
        Nat.find hex ≤ Z'.length :=
      fun s' p' Z' hs' hp' => Nat.find_min' hex ⟨s', p', Z', hs', hp', rfl⟩
    obtain ⟨Z, hZpath, hZlen⟩ : ∃ Z : G.Walk s p, Z.IsPath ∧ Z.length ≤ Nat.find hex :=
      ⟨Z0.bypass, Z0.bypass_isPath, le_of_le_of_eq Z0.length_bypass_le_length hZ0⟩
    obtain ⟨z, hz⟩ : ∃ z, z = Nat.find hex := ⟨_, rfl⟩
    rw [← hz] at hmin hZlen
    have honly : ∀ v, v ∈ Z.support → v ∈ q.support → v = p := by
      intro v hv hvq
      by_contra hne
      have h1 := Walk.length_takeUntil_lt_length hv hne
      have h2 := hmin s v (Z.takeUntil v hv) hs hvq
      omega
    obtain ⟨Xs, hXs⟩ : ∃ Xs : Finset V, Xs = w.support.toFinset := ⟨_, rfl⟩
    have hXmem : ∀ {v}, v ∈ Xs ↔ v ∈ w.support := fun {v} => by rw [hXs, List.mem_toFinset]
    have hXcard : Xs.card ≤ w.length + 1 := by
      rw [hXs]
      exact (List.toFinset_card_le _).trans_eq (Walk.length_support w)
    by_cases hzk : Z.length + 2 ≤ k / 2
    · -- trace of `w`, the connecting path, and the whole `k`-path
      obtain ⟨Zs, hZs⟩ : ∃ Zs : Finset V, Zs = Z.support.toFinset := ⟨_, rfl⟩
      obtain ⟨Ps, hPs⟩ : ∃ Ps : Finset V, Ps = q.support.toFinset := ⟨_, rfl⟩
      have hZmem : ∀ {v}, v ∈ Zs ↔ v ∈ Z.support := fun {v} => by rw [hZs, List.mem_toFinset]
      have hPmem : ∀ {v}, v ∈ Ps ↔ v ∈ q.support := fun {v} => by rw [hPs, List.mem_toFinset]
      have hZcard : Zs.card ≤ Z.length + 1 := by
        rw [hZs]
        exact (List.toFinset_card_le _).trans_eq (Walk.length_support Z)
      have hPcard : Ps.card ≤ q.length + 1 := by
        rw [hPs]
        exact (List.toFinset_card_le _).trans_eq (Walk.length_support q)
      have h1 : (Xs ∪ Zs).card + 1 ≤ Xs.card + Zs.card := by
        have e := Finset.card_union_add_card_inter Xs Zs
        have : 1 ≤ (Xs ∩ Zs).card := Finset.card_pos.mpr
          ⟨s, Finset.mem_inter.mpr ⟨hXmem.mpr hs, hZmem.mpr Z.start_mem_support⟩⟩
        omega
      obtain ⟨S, hSdef⟩ : ∃ S : Finset V, S = Xs ∪ Zs ∪ Ps := ⟨_, rfl⟩
      have h2 : S.card + 1 ≤ (Xs ∪ Zs).card + Ps.card := by
        have e := Finset.card_union_add_card_inter (Xs ∪ Zs) Ps
        have : 1 ≤ ((Xs ∪ Zs) ∩ Ps).card := Finset.card_pos.mpr
          ⟨p, Finset.mem_inter.mpr
            ⟨Finset.mem_union_right _ (hZmem.mpr Z.end_mem_support), hPmem.mpr hp⟩⟩
        rw [hSdef]
        omega
      have hwS : ∀ v ∈ w.support, v ∈ S := fun v hv => by
        rw [hSdef]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (hXmem.mpr hv))
      have hZS : ∀ v ∈ Z.support, v ∈ S := fun v hv => by
        rw [hSdef]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (hZmem.mpr hv))
      have hqS : ∀ v ∈ q.support, v ∈ S := fun v hv => by
        rw [hSdef]
        exact Finset.mem_union_right _ (hPmem.mpr hv)
      have hcases : ∀ v, v ∈ S → v ∈ w.support ∨ v ∈ Z.support ∨ v ∈ q.support := fun v hv => by
        rw [hSdef] at hv
        rcases Finset.mem_union.mp hv with h | h
        · rcases Finset.mem_union.mp h with h | h
          · exact Or.inl (hXmem.mp h)
          · exact Or.inr (Or.inl (hZmem.mp h))
        · exact Or.inr (Or.inr (hPmem.mp h))
      refine ⟨S, hwS, ?_, ⟨q.getVert, a, _, isPathFn_getVert q hq (by omega) (by omega),
        fun i _ => hqS _ (q.getVert_mem_support i)⟩, by omega⟩
      have hxS := hwS x w.start_mem_support
      have hsS := hwS s hs
      have hpS := hZS p Z.end_mem_support
      have haS := hqS a q.start_mem_support
      have hxs : (ind G S).Reachable ⟨x, hxS⟩ ⟨s, hsS⟩ := ind_reach_support w hwS hxS hs hsS
      have hsp : (ind G S).Reachable ⟨s, hsS⟩ ⟨p, hpS⟩ :=
        ind_reach_support Z hZS hsS Z.end_mem_support hpS
      refine ind_connected_of hxS (fun v hv => ?_)
      rcases hcases v hv with h | h | h
      · exact ind_reach_support w hwS hxS h hv
      · exact hxs.trans (ind_reach_support Z hZS hsS h hv)
      · exact hxs.trans (hsp.trans ((ind_reach_support q hqS haS hp hpS).symm.trans
          (ind_reach_support q hqS haS h hv)))
    · -- trace of `w` and the first `k` vertices of: connecting path, then the longer part of `q`
      have hlen : (q.takeUntil p hp).length + (q.dropUntil p hp).length + 1 = k := by
        have e := congrArg Walk.length (q.take_spec hp)
        rw [Walk.length_append] at e
        omega
      obtain ⟨e, part, hpart, hpartlen, hpartsub⟩ : ∃ (e : V) (part : G.Walk p e), part.IsPath ∧
          k / 2 ≤ part.length ∧ ∀ v ∈ part.support, v ∈ q.support := by
        by_cases hcmp : (q.takeUntil p hp).length ≤ (q.dropUntil p hp).length
        · exact ⟨b, q.dropUntil p hp, hq.dropUntil hp, by omega,
            fun v hv => q.support_dropUntil_subset_support hp hv⟩
        · exact ⟨a, (q.takeUntil p hp).reverse, (hq.takeUntil hp).reverse,
            by rw [Walk.length_reverse]; omega,
            fun v hv => q.support_takeUntil_subset_support hp
              (by rw [Walk.support_reverse] at hv; exact List.mem_reverse.mp hv)⟩
      have hDpath : (Z.append part).IsPath := by
        rw [Walk.isPath_def, Walk.support_append]
        have hps := hpart.support_nodup
        rw [← part.cons_tail_support, List.nodup_cons] at hps
        refine nodup_append_of hZpath.support_nodup hps.2 (fun v hv hvt => ?_)
        have hvq : v ∈ q.support := hpartsub v (List.mem_of_mem_tail hvt)
        have hvp := honly v hv hvq
        rw [hvp] at hvt
        exact hps.1 hvt
      have hDlen : k ≤ (Z.append part).length + 1 := by
        rw [Walk.length_append]
        omega
      obtain ⟨D, hD⟩ : ∃ D : G.Walk s e, D = Z.append part := ⟨_, rfl⟩
      rw [← hD] at hDpath hDlen
      have hRD := isPathFn_getVert D hDpath (by omega) hDlen
      obtain ⟨Ds, hDs⟩ : ∃ Ds : Finset V, Ds = (Finset.range k).image D.getVert := ⟨_, rfl⟩
      have hDcard : Ds.card ≤ k := by
        rw [hDs]
        exact Finset.card_image_le.trans_eq (Finset.card_range k)
      have hDmem : ∀ i, i < k → D.getVert i ∈ Ds := fun i hi => by
        rw [hDs]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
      have hsD : s ∈ Ds := by
        have := hDmem 0 (by omega)
        rwa [D.getVert_zero] at this
      obtain ⟨S, hSdef⟩ : ∃ S : Finset V, S = Xs ∪ Ds := ⟨_, rfl⟩
      have h1 : S.card + 1 ≤ Xs.card + Ds.card := by
        have e := Finset.card_union_add_card_inter Xs Ds
        have : 1 ≤ (Xs ∩ Ds).card := Finset.card_pos.mpr
          ⟨s, Finset.mem_inter.mpr ⟨hXmem.mpr hs, hsD⟩⟩
        rw [hSdef]
        omega
      have hwS : ∀ v ∈ w.support, v ∈ S := fun v hv => by
        rw [hSdef]
        exact Finset.mem_union_left _ (hXmem.mpr hv)
      have hDS : ∀ i, i < k → D.getVert i ∈ S := fun i hi => by
        rw [hSdef]
        exact Finset.mem_union_right _ (hDmem i hi)
      refine ⟨S, hwS, ?_, ⟨D.getVert, s, _, hRD, hDS⟩, by omega⟩
      have hxS := hwS x w.start_mem_support
      have hsS := hwS s hs
      have hxs : (ind G S).Reachable ⟨x, hxS⟩ ⟨s, hsS⟩ := ind_reach_support w hwS hxS hs hsS
      refine ind_connected_of hxS (fun v hv => ?_)
      have hv' : v ∈ Xs ∪ Ds := by rw [← hSdef]; exact hv
      rcases Finset.mem_union.mp hv' with h | h
      · exact ind_reach_support w hwS hxS (hXmem.mp h) hv
      · have h' : v ∈ (Finset.range k).image D.getVert := by rw [← hDs]; exact h
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h'
        exact hxs.trans (ind_reach_fn D.getVert_zero hsS (fun j hj => hRD.adj j hj) hDS i
          (Finset.mem_range.mp hi))
  obtain ⟨S0, hX, hc0, ⟨R, a', b', hR, hRS⟩, hcard0⟩ := stepA
  have hk0 : k ≤ S0.card := by
    have himg : ((Finset.range k).image R).card = k := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj e
      exact hR.inj i j (by simpa using hi) (by simpa using hj) e
    rw [← himg]
    refine Finset.card_le_card (fun v hv => ?_)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact hRS i (by simpa using hi)
  by_cases hbig : k + 1 ≤ S0.card
  · exact ⟨S0, hX, hc0, ⟨R, a', b', hR, hRS⟩, hbig, le_trans hcard0 (le_max_right _ _)⟩
  · -- the set has exactly `k` vertices: add a neighbour
    have hxS : x ∈ S0 := hX x w.start_mem_support
    obtain ⟨v0, hv0⟩ : ∃ v0, v0 ∉ S0 := by
      by_contra hall
      have hall' : ∀ v, v ∈ S0 := fun v => by
        by_contra hv
        exact hall ⟨v, hv⟩
      have hu : S0 = Finset.univ := Finset.eq_univ_iff_forall.mpr hall'
      rw [hu, Finset.card_univ] at hbig
      omega
    obtain ⟨p0, -⟩ := hconn.exists_isPath x v0
    obtain ⟨u1, hu1, v1, hv1, hadj⟩ := exists_adj_of_walk S0 p0 hxS hv0
    have hsub : ∀ v, v ∈ S0 → v ∈ insert v1 S0 := fun v hv => Finset.mem_insert_of_mem hv
    refine ⟨insert v1 S0, fun v hv => hsub v (hX v hv), ?_,
      ⟨R, a', b', hR, fun i hi => hsub _ (hRS i hi)⟩, ?_, ?_⟩
    · refine ind_connected_of (hsub x hxS) (fun v hv => ?_)
      by_cases hv' : v ∈ S0
      · exact ind_reach_mono hsub (hc0.preconnected ⟨x, hxS⟩ ⟨v, hv'⟩)
      · have e : v = v1 := (Finset.mem_insert.mp hv).resolve_right hv'
        subst e
        exact (ind_reach_mono hsub (hc0.preconnected ⟨x, hxS⟩ ⟨u1, hu1⟩)).trans
          (Adj.reachable (show (ind G _).Adj ⟨u1, hsub u1 hu1⟩ ⟨_, hv⟩ from hadj))
    · rw [Finset.card_insert_of_notMem hv1]
      omega
    · rw [Finset.card_insert_of_notMem hv1]
      exact le_trans (by omega) (le_max_left _ _)

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-- `4(k-1)² + k + k/2 - 3 ≤ D_ρ + 1` for `k ≥ 8`, `ρ ≥ 4`. -/
theorem Dbd_four_le {k ρ : ℕ} (hk : 8 ≤ k) (hρ : 4 ≤ ρ) :
    4 * (k - 1) ^ 2 + k + k / 2 - 3 ≤ Dbd k ρ + 1 := by
  unfold Dbd
  obtain ⟨X, hX⟩ : ∃ X, X = (k - 1) ^ 2 := ⟨_, rfl⟩
  have hX7 : 7 * (k - 1) ≤ X := by
    rw [hX, pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have hpow : X ≤ (k - 1) ^ (ρ - 2) := by
    rw [hX]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  rw [← hX]
  have hD : 6 ≤ (X + 4 * (k - 1) - 3) / 2 := by omega
  have h1 : X * 6 ≤ (k - 1) ^ (ρ - 2) * ((X + 4 * (k - 1) - 3) / 2) := Nat.mul_le_mul hpow hD
  omega

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-- `κ_k ≤ k/2`. -/
theorem kappa_le_half {k : ℕ} (h8 : 8 ≤ k) : max (k / 4 + 2) ((k / 4 + 1) / 2 + 3) ≤ k / 2 :=
  max_le (by omega) (by omega)

/-- **Theorem S'**, general round. Let `k ≥ 6` be even, `G` connected of order `≥ k + 1` with a
`k`-path, `ρ ≥ κ_k`, and `x ≠ y` joined by a walk `w` with an odd number of edges such that
`max (k+1) (|w| + k + k/2 - 2) ≤ D_ρ + 1`. Then `xy` is an edge of `G_{ρ+1}`: the walk and a
`k`-path lie in a connected host of order at most `D_ρ + 1` (Lemma X), to which Corollary C
applies. -/
theorem adj_of_short_oddWalk_even [Fintype V] {k : ℕ} (hk : 6 ≤ k) (heven : Even k)
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : k + 1 ≤ Fintype.card V) {R : ℕ → V}
    {a b : V} (hR : IsPathFn G k R a b) {ρ : ℕ} (hρ3 : 3 ≤ ρ)
    (hρ : 8 ≤ k → max (k / 4 + 2) ((k / 4 + 1) / 2 + 3) ≤ ρ)
    {x y : V} (hxy : x ≠ y) (w : G.Walk x y) (hw : Odd w.length)
    (hN : max (k + 1) (w.length + k + k / 2 - 2) ≤ Dbd k ρ + 1) :
    (proc k G (ρ + 1)).Adj x y := by
  classical
  obtain ⟨q, hq, hql⟩ := hR.hasKPath
  obtain ⟨S, hwS, hconnS, ⟨R1, a1, b1, hR1, hR1S⟩, hSk, hSle⟩ :=
    exists_host hconn (by omega) (Nat.even_iff.mp heven) hcard q hq hql w
  obtain ⟨R', a', b', hR'⟩ := ind_pathFn hR1 hR1S
  have hcardW : Fintype.card {v // v ∈ S} = S.card := Fintype.card_coe S
  have hcardD : Fintype.card {v // v ∈ S} ≤ Dbd k ρ + 1 := by rw [hcardW]; omega
  have hmain := bounded_host_even hk heven hconnS hR' hρ3 hρ (by rw [hcardW]; exact hSk) hcardD
  have hxS := hwS x w.start_mem_support
  have hyS := hwS y w.end_mem_support
  suffices h : (proc k (ind G S) (ρ + 1)).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ from
    ind_back G S k (ρ + 1) _ _ h
  by_cases hcol : (ind G S).Colorable 2
  · obtain ⟨c2⟩ := hcol
    let cH : (ind G S).Coloring Bool := (ind G S).recolorOfEquiv finTwoEquiv c2
    obtain ⟨w', hw'⟩ := ind_walk G S w hwS hxS hyS
    have hne : cH ⟨x, hxS⟩ ≠ cH ⟨y, hyS⟩ :=
      (odd_length_iff_ne cH w').mp (by rw [hw']; exact hw)
    exact proc_mono _ _ (Nat.le_succ ρ) (hmain.1 cH _ _ hne)
  · rw [hmain.2 hcol, top_adj]
    exact fun e => hxy (congrArg Subtype.val e)

end Cycbp

open Cycbp
open SimpleGraph
universe u
variable {V : Type u}

/-- **Theorem S' (short odd walks).** Let `k ≥ 6` be even, `G` connected on at least `k + 1`
vertices with a `k`-path, and `x ≠ y` joined by a walk with an odd number of edges, fewer than
`4(k-1)²`. Then `xy` is an edge of `G_{k/2+1}`. -/
theorem solution [Fintype V] {k : ℕ} (hk : 6 ≤ k) (heven : Even k) {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : k + 1 ≤ Fintype.card V) {R : ℕ → V} {a b : V}
    (hR : IsPathFn G k R a b) {x y : V} (hxy : x ≠ y) (w : G.Walk x y) (hw : Odd w.length)
    (hlen : w.length < 4 * (k - 1) ^ 2) : (proc k G (k / 2 + 1)).Adj x y := by
  rcases (by obtain ⟨m, hm⟩ := heven; omega : k = 6 ∨ 8 ≤ k) with rfl | h8
  · have hD : Dbd 6 3 = 105 := by unfold Dbd; norm_num
    have ho := Nat.odd_iff.mp hw
    norm_num at hlen
    exact adj_of_short_oddWalk_even (k := 6) (by norm_num) heven hconn hcard hR (ρ := 3)
      le_rfl (fun h => absurd h (by norm_num)) hxy w hw
      (by rw [hD]; exact max_le (by norm_num) (by omega))
  · have h4 : 4 ≤ max (k / 4 + 2) ((k / 4 + 1) / 2 + 3) :=
      le_trans (by omega : 4 ≤ k / 4 + 2) (le_max_left _ _)
    have hN := Dbd_four_le h8 h4
    have h := adj_of_short_oddWalk_even hk heven hconn hcard hR
      (ρ := max (k / 4 + 2) ((k / 4 + 1) / 2 + 3)) (by omega) (fun _ => le_rfl) hxy w hw
      (max_le (by omega) (by omega))
    exact proc_mono k G (by have := kappa_le_half h8; omega) h
