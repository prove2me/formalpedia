-- Prove2me | solution 1 for StrongPerfectGraph.Main.minimum_imperfect_no_balanced_skew_partition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:47:08.953739+00:00
-- url     : https://prove2.me/submissions/778860b8-3de0-4ded-8a40-5a5a2f1db92c

import Mathlib
import Definitions.hex_34.hex_b0.Def_StrongPerfectGraph_Main_IsPerfect
import Definitions.hex_87.hex_da.Def_StrongPerfectGraph_Main_IsMinimumImperfect
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Theorems.hex_c3.hex_68.Thm_SPGT_minimum_imperfect_no_star_cutset
import Theorems.hex_de.hex_e7.Thm_StrongPerfectGraph_Main_complement_perfect
namespace MinImp2BSP
open StrongPerfectGraph.Main
variable {W W₀ : Type*}
theorem hole_adj {H : SimpleGraph W} {cl : List W} (h : IsHole H cl) (i j : ℕ)
    (hi : i < cl.length) (hj : j < cl.length) :
    H.Adj cl[i] cl[j] ↔ ((i + 1) % cl.length = j ∨ (j + 1) % cl.length = i) := by
  have := h.2.2 ⟨i, hi⟩ ⟨j, hj⟩
  simpa using this
theorem hole_inj {H : SimpleGraph W} {cl : List W} (h : IsHole H cl) (i j : ℕ)
    (hi : i < cl.length) (hj : j < cl.length) (he : cl[i] = cl[j]) : i = j :=
  (List.Nodup.getElem_inj_iff h.2.1).1 he
theorem isHole_map_iff {H : SimpleGraph W} {H₀ : SimpleGraph W₀} (f : W₀ → W)
    (hf : Function.Injective f) (hadj : ∀ a b, H.Adj (f a) (f b) ↔ H₀.Adj a b) (l : List W₀) :
    IsHole H (l.map f) ↔ IsHole H₀ l := by
  unfold IsHole
  simp only [List.length_map, List.nodup_map_iff hf]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun i j => ?_⟩
    have := h3 ⟨i.1, by simp⟩ ⟨j.1, by simp⟩
    simpa [hadj] using this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun i j => ?_⟩
    have := h3 ⟨i.1, by simpa using i.2⟩ ⟨j.1, by simpa using j.2⟩
    simpa [hadj] using this
theorem isInducedPath_map_iff {H : SimpleGraph W} {H₀ : SimpleGraph W₀} (f : W₀ → W)
    (hf : Function.Injective f) (hadj : ∀ a b, H.Adj (f a) (f b) ↔ H₀.Adj a b) (l : List W₀) :
    IsInducedPath H (l.map f) ↔ IsInducedPath H₀ l := by
  unfold IsInducedPath
  simp only [List.length_map, List.nodup_map_iff hf, ne_eq, List.map_eq_nil_iff]
  constructor
  · rintro ⟨h0, h2, h3⟩
    refine ⟨h0, h2, fun i j => ?_⟩
    have := h3 ⟨i.1, by simp⟩ ⟨j.1, by simp⟩
    simpa [hadj] using this
  · rintro ⟨h0, h2, h3⟩
    refine ⟨h0, h2, fun i j => ?_⟩
    have := h3 ⟨i.1, by simpa using i.2⟩ ⟨j.1, by simpa using j.2⟩
    simpa [hadj] using this
theorem compl_adj_of {H : SimpleGraph W} {H₀ : SimpleGraph W₀} (f : W₀ → W)
    (hf : Function.Injective f) (hadj : ∀ a b, H.Adj (f a) (f b) ↔ H₀.Adj a b) :
    ∀ a b, Hᶜ.Adj (f a) (f b) ↔ H₀ᶜ.Adj a b := by
  intro a b
  simp only [SimpleGraph.compl_adj, hadj, ne_eq, hf.eq_iff]
theorem isBerge_of_inj {H : SimpleGraph W} {H₀ : SimpleGraph W₀} (f : W₀ → W)
    (hf : Function.Injective f) (hadj : ∀ a b, H.Adj (f a) (f b) ↔ H₀.Adj a b)
    (hB : IsBerge H) : IsBerge H₀ := by
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩
  · have := hB.1 (l.map f) ((isHole_map_iff f hf hadj l).2 hl)
    simpa using this
  · have := hB.2 (l.map f) ((isHole_map_iff f hf (compl_adj_of f hf hadj) l).2 hl)
    simpa using this
theorem isInducedPath_of_fn {H : SimpleGraph W} (n : ℕ) (hn : 0 < n) (g : ℕ → W)
    (hinj : ∀ i j, i < n → j < n → g i = g j → i = j)
    (hadj : ∀ i j, i < n → j < n → (H.Adj (g i) (g j) ↔ (i + 1 = j ∨ j + 1 = i))) :
    IsInducedPath H ((List.range n).map g) := by
  refine ⟨?_, ?_, ?_⟩
  · simp; omega
  · rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro x hx y hy h
    simp only [List.mem_range] at hx hy
    exact hinj x y hx hy h
  · intro i j
    have hi := i.2; have hj := j.2
    simp only [List.length_map, List.length_range] at hi hj
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    exact hadj i j hi hj
theorem range_map_head {n : ℕ} (hn : 0 < n) (g : ℕ → W) :
    ((List.range n).map g).head? = some (g 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [List.range_succ_eq_map]
theorem range_map_last {n : ℕ} (hn : 0 < n) (g : ℕ → W) :
    ((List.range n).map g).getLast? = some (g (n - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [List.range_succ]
theorem mem_range_map {n : ℕ} (g : ℕ → W) (w : W) :
    w ∈ (List.range n).map g ↔ ∃ t, t < n ∧ g t = w := by
  simp
theorem hole_through {H : SimpleGraph W} {cl : List W} (h : IsHole H cl) (i0 : ℕ)
    (hi0 : i0 < cl.length) :
    ∃ q : ℕ → W,
      (∀ t, q t ∈ cl) ∧
      (∀ t t', t + 1 < cl.length → t' + 1 < cl.length → q t = q t' → t = t') ∧
      (∀ t, t + 1 < cl.length → q t ≠ cl[i0]) ∧
      (∀ t t', t + 1 < cl.length → t' + 1 < cl.length →
        (H.Adj (q t) (q t') ↔ (t + 1 = t' ∨ t' + 1 = t))) ∧
      (∀ t, t + 1 < cl.length → (H.Adj cl[i0] (q t) ↔ (t = 0 ∨ t + 2 = cl.length))) := by
  set L := cl.length with hL
  have hL4 : 4 ≤ L := h.1
  have hmod : ∀ t, (i0 + 1 + t) % L < L := fun t => Nat.mod_lt _ (by omega)
  refine ⟨fun t => cl[(i0 + 1 + t) % L]'(hmod t), ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    exact List.getElem_mem _
  · intro t t' ht ht' he
    have := hole_inj h _ _ (hmod t) (hmod t') he
    have h1 : ∀ s, s + 1 < L → (i0 + 1 + s) % L =
        (if i0 + 1 + s < L then i0 + 1 + s else i0 + 1 + s - L) := by
      intro s hs
      split_ifs with hh
      · exact Nat.mod_eq_of_lt hh
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1 t ht, h1 t' ht'] at this
    split_ifs at this <;> omega
  · intro t ht he
    have := hole_inj h _ _ (hmod t) hi0 he
    have h1 : (i0 + 1 + t) % L = (if i0 + 1 + t < L then i0 + 1 + t else i0 + 1 + t - L) := by
      split_ifs with hh
      · exact Nat.mod_eq_of_lt hh
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1] at this; split_ifs at this <;> omega
  · intro t t' ht ht'
    rw [hole_adj h _ _ (hmod t) (hmod t')]
    have h1 : ∀ s, s + 1 < L → (i0 + 1 + s) % L =
        (if i0 + 1 + s < L then i0 + 1 + s else i0 + 1 + s - L) := by
      intro s hs
      split_ifs with hh
      · exact Nat.mod_eq_of_lt hh
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h2 : ∀ x, x < L → (x + 1) % L = (if x + 1 < L then x + 1 else 0) := by
      intro x hx
      split_ifs with hh
      · exact Nat.mod_eq_of_lt hh
      · rw [show x + 1 = L by omega, Nat.mod_self]
    rw [h2 _ (hmod t), h2 _ (hmod t'), h1 t ht, h1 t' ht']
    split_ifs <;> omega
  · intro t ht
    rw [hole_adj h _ _ hi0 (hmod t)]
    have h1 : (i0 + 1 + t) % L = (if i0 + 1 + t < L then i0 + 1 + t else i0 + 1 + t - L) := by
      split_ifs with hh
      · exact Nat.mod_eq_of_lt hh
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h2 : ∀ x, x < L → (x + 1) % L = (if x + 1 < L then x + 1 else 0) := by
      intro x hx
      split_ifs with hh
      · exact Nat.mod_eq_of_lt hh
      · rw [show x + 1 = L by omega, Nat.mod_self]
    rw [h2 _ hi0, h2 _ (hmod t), h1]
    split_ifs <;> omega
def addVtx {V : Type*} (G : SimpleGraph V) (S : Set V) : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | some u, some v => G.Adj u v
    | none, some v => v ∈ S
    | some u, none => u ∈ S
    | none, none => False
  symm := ⟨by
    intro x y h
    cases x <;> cases y <;> simp_all [G.adj_comm]⟩
  loopless := ⟨by
    intro x h
    cases x <;> simp_all⟩
section
variable {V : Type*} (G : SimpleGraph V) (S : Set V)
@[simp] theorem addVtx_some_some (u v : V) : (addVtx G S).Adj (some u) (some v) ↔ G.Adj u v :=
  Iff.rfl
@[simp] theorem addVtx_none_some (v : V) : (addVtx G S).Adj none (some v) ↔ v ∈ S := Iff.rfl
@[simp] theorem addVtx_some_none (v : V) : (addVtx G S).Adj (some v) none ↔ v ∈ S := Iff.rfl
@[simp] theorem addVtx_none_none : ¬ (addVtx G S).Adj none none := fun h => h
theorem addVtx_compl_none_some (v : V) : (addVtx G S)ᶜ.Adj none (some v) ↔ v ∉ S := by
  simp [SimpleGraph.compl_adj]
theorem filterMap_map_some {V : Type*} (cl : List (Option V)) (h : none ∉ cl) :
    (cl.filterMap id).map some = cl := by
  induction cl with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | none => simp at h
    | some x =>
      simp only [List.mem_cons, not_or] at h
      have := ih h.2
      simpa using this
end
theorem option_hole_path {V : Type*} {H : SimpleGraph (Option V)} {cl : List (Option V)}
    (h : IsHole H cl) (hn : none ∈ cl) :
    ∃ g : ℕ → V,
      (∀ t t', t + 1 < cl.length → t' + 1 < cl.length → g t = g t' → t = t') ∧
      (∀ t t', t + 1 < cl.length → t' + 1 < cl.length →
        (H.Adj (some (g t)) (some (g t')) ↔ (t + 1 = t' ∨ t' + 1 = t))) ∧
      (∀ t, t + 1 < cl.length → (H.Adj none (some (g t)) ↔ (t = 0 ∨ t + 2 = cl.length))) := by
  obtain ⟨i0, hi0, he⟩ := List.mem_iff_getElem.1 hn
  obtain ⟨q, hqm, hqi, hqn, hqa, hq0⟩ := hole_through h i0 hi0
  rw [he] at hqn hq0
  have hL4 : 4 ≤ cl.length := h.1
  obtain ⟨x, hx⟩ : ∃ x, q 0 = some x := Option.ne_none_iff_exists'.1 (hqn 0 (by omega))
  have hg : ∀ t, t + 1 < cl.length → some ((q t).getD x) = q t := by
    intro t ht
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (hqn t ht)
    simp [hy]
  refine ⟨fun t => (q t).getD x, ?_, ?_, ?_⟩
  · intro t t' ht ht' hgt
    apply hqi t t' ht ht'
    rw [← hg t ht, ← hg t' ht']
    simp only at hgt
    rw [hgt]
  · intro t t' ht ht'
    rw [hg t ht, hg t' ht']
    exact hqa t t' ht ht'
  · intro t ht
    rw [hg t ht]
    exact hq0 t ht
theorem addVtx_berge {V : Type*} (G : SimpleGraph V) (A B B1 : Set V) (hG : IsBerge G)
    (hU : A ∪ B = Set.univ) (hbal : IsBalanced G A B) (hB1 : B1 ⊆ B)
    (hcomp : ∀ u ∈ B1, ∀ w ∈ B, w ∉ B1 → G.Adj u w) : IsBerge (addVtx G B1) := by
  have hmemU : ∀ w, w ∉ A → w ∈ B := by
    intro w hw
    have : w ∈ A ∪ B := hU ▸ Set.mem_univ w
    rcases this with h | h
    · exact absurd h hw
    · exact h
  have hsome : Function.Injective (some : V → Option V) := Option.some_injective V
  refine ⟨fun cl hcl => ?_, fun cl hcl => ?_⟩
  · by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    by_cases hn : none ∈ cl
    · obtain ⟨g, hgi, hga, hg0⟩ := option_hole_path hcl hn
      set L := cl.length with hL
      have hL4 : 4 ≤ L := hcl.1
      have hL5 : 5 ≤ L := by obtain ⟨k, hk⟩ := hodd; omega
      have hga' : ∀ t t', t + 1 < L → t' + 1 < L → (G.Adj (g t) (g t') ↔ (t + 1 = t' ∨ t' + 1 = t)) :=
        fun t t' ht ht' => by simpa using hga t t' ht ht'
      have hg0' : ∀ t, t + 1 < L → (g t ∈ B1 ↔ (t = 0 ∨ t + 2 = L)) :=
        fun t ht => by simpa using hg0 t ht
      have hp := isInducedPath_of_fn (H := G) (L - 1) (by omega) g
        (fun i j hi hj => hgi i j (by omega) (by omega))
        (fun i j hi hj => hga' i j (by omega) (by omega))
      refine hbal.1 _ (g 0) (g (L - 2)) hp ?_ (range_map_head (by omega) g) ?_ ?_ ?_ ?_ ?_
      · simp only [List.length_map, List.length_range]
        obtain ⟨k, hk⟩ := hodd; exact ⟨k - 1, by omega⟩
      · rw [range_map_last (by omega)]; congr 2
      · exact hB1 ((hg0' 0 (by omega)).2 (Or.inl rfl))
      · exact hB1 ((hg0' (L - 2) (by omega)).2 (Or.inr (by omega)))
      · rw [hga' 0 (L - 2) (by omega) (by omega)]; omega
      · intro w hw hwu hwv
        obtain ⟨t, ht, rfl⟩ := (mem_range_map g w).1 hw
        have ht0 : t ≠ 0 := by rintro rfl; exact hwu rfl
        have ht1 : t ≠ L - 2 := by rintro rfl; exact hwv rfl
        by_contra hA
        have hwB := hmemU _ hA
        have hnB1 : g t ∉ B1 := by rw [hg0' t (by omega)]; omega
        have h1 := hcomp _ ((hg0' 0 (by omega)).2 (Or.inl rfl)) _ hwB hnB1
        have h2 := hcomp _ ((hg0' (L - 2) (by omega)).2 (Or.inr (by omega))) _ hwB hnB1
        rw [hga' 0 t (by omega) (by omega)] at h1
        rw [hga' (L - 2) t (by omega) (by omega)] at h2
        omega
    · have h1 := filterMap_map_some cl hn
      rw [← h1] at hcl hodd
      have := hG.1 _ ((isHole_map_iff some hsome (fun a b => Iff.rfl) _).1 hcl)
      simp only [List.length_map] at hodd
      exact (Nat.not_even_iff_odd.2 hodd) this
  · by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have hcadj : ∀ a b, (addVtx G B1)ᶜ.Adj (some a) (some b) ↔ Gᶜ.Adj a b :=
      compl_adj_of some hsome (fun a b => Iff.rfl)
    by_cases hn : none ∈ cl
    · obtain ⟨g, hgi, hga, hg0⟩ := option_hole_path hcl hn
      set L := cl.length with hL
      have hL4 : 4 ≤ L := hcl.1
      have hL5 : 5 ≤ L := by obtain ⟨k, hk⟩ := hodd; omega
      have hga' : ∀ t t', t + 1 < L → t' + 1 < L → (Gᶜ.Adj (g t) (g t') ↔ (t + 1 = t' ∨ t' + 1 = t)) :=
        fun t t' ht ht' => by rw [← hcadj]; exact hga t t' ht ht'
      have hg0' : ∀ t, t + 1 < L → (g t ∉ B1 ↔ (t = 0 ∨ t + 2 = L)) :=
        fun t ht => by rw [← addVtx_compl_none_some G B1]; exact hg0 t ht
      have hp := isInducedPath_of_fn (H := Gᶜ) (L - 1) (by omega) g
        (fun i j hi hj => hgi i j (by omega) (by omega))
        (fun i j hi hj => hga' i j (by omega) (by omega))
      have hin : ∀ t, 0 < t → t + 2 < L → g t ∈ B1 := by
        intro t h0 h1
        by_contra hc
        have := (hg0' t (by omega)).1 hc
        omega
      have hendA : ∀ t s, t + 1 < L → s + 1 < L → g t ∉ B1 → g s ∈ B1 → Gᶜ.Adj (g t) (g s) →
          g t ∈ A := by
        intro t s ht hs ht1 hs1 hadj
        by_contra hA
        have := hcomp _ hs1 _ (hmemU _ hA) ht1
        exact (SimpleGraph.compl_adj G _ _).1 hadj |>.2 (G.adj_symm this)
      refine hbal.2 _ (g 0) (g (L - 2)) hp ?_ (range_map_head (by omega) g) ?_ ?_ ?_ ?_ ?_
      · simp only [List.length_map, List.length_range]
        obtain ⟨k, hk⟩ := hodd; exact ⟨k - 1, by omega⟩
      · rw [range_map_last (by omega)]; congr 2
      · exact hendA 0 1 (by omega) (by omega) ((hg0' 0 (by omega)).2 (Or.inl rfl))
          (hin 1 (by omega) (by omega)) ((hga' 0 1 (by omega) (by omega)).2 (Or.inl rfl))
      · exact hendA (L - 2) (L - 3) (by omega) (by omega)
          ((hg0' (L - 2) (by omega)).2 (Or.inr (by omega)))
          (hin (L - 3) (by omega) (by omega))
          ((hga' (L - 2) (L - 3) (by omega) (by omega)).2 (Or.inr (by omega)))
      · have hne : g 0 ≠ g (L - 2) := fun he => by
          have := hgi 0 (L - 2) (by omega) (by omega) he; omega
        have hnc : ¬ Gᶜ.Adj (g 0) (g (L - 2)) := by
          rw [hga' 0 (L - 2) (by omega) (by omega)]; omega
        by_contra hc
        exact hnc ((SimpleGraph.compl_adj G _ _).2 ⟨hne, hc⟩)
      · intro w hw hwu hwv
        obtain ⟨t, ht, rfl⟩ := (mem_range_map g w).1 hw
        have ht0 : t ≠ 0 := by rintro rfl; exact hwu rfl
        have ht1 : t ≠ L - 2 := by rintro rfl; exact hwv rfl
        exact hB1 (hin t (by omega) (by omega))
    · have h1 := filterMap_map_some cl hn
      rw [← h1] at hcl hodd
      have := hG.2 _ ((isHole_map_iff some hsome hcadj _).1 hcl)
      simp only [List.length_map] at hodd
      exact (Nat.not_even_iff_odd.2 hodd) this
end MinImp2BSP
namespace MinImp2BSP
open StrongPerfectGraph.Main
section
variable {W : Type*}
def ProperOn (H : SimpleGraph W) (X : Set W) (c : W → ℕ) : Prop :=
  ∀ u ∈ X, ∀ v ∈ X, H.Adj u v → c u ≠ c v
def CB (H : SimpleGraph W) (X : Set W) (p : ℕ) : Prop :=
  ∀ K : Finset W, (↑K : Set W) ⊆ X → H.IsClique (K : Set W) → K.card ≤ p
def ColP (H : SimpleGraph W) (X : Set W) (p : ℕ) : Prop :=
  ∃ c : W → ℕ, ProperOn H X c ∧ ∀ x ∈ X, c x < p
theorem CB.mono {H : SimpleGraph W} {X Y : Set W} {p q : ℕ} (h : CB H X p) (hXY : Y ⊆ X)
    (hpq : p ≤ q) : CB H Y q :=
  fun K hK hc => (h K (hK.trans hXY) hc).trans hpq
theorem clique_card_le {H : SimpleGraph W} {X : Set W} {c : W → ℕ} (hc : ProperOn H X c)
    (K : Finset W) (hK : (↑K : Set W) ⊆ X) (hcl : H.IsClique (K : Set W)) (a b : ℕ)
    (hv : ∀ x ∈ K, a ≤ c x ∧ c x < b) : K.card ≤ b - a := by
  classical
  have hinj : Set.InjOn c (K : Set W) := by
    intro x hx y hy hxy
    by_contra hne
    exact hc x (hK hx) y (hK hy) (hcl hx hy hne) hxy
  rw [← Finset.card_image_of_injOn hinj]
  calc (K.image c).card ≤ (Finset.Ico a b).card := by
        apply Finset.card_le_card
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        simpa using hv x hx
    _ = b - a := by simp
theorem clique_attains {H : SimpleGraph W} {X : Set W} {c : W → ℕ} (hc : ProperOn H X c)
    (K : Finset W) (hK : (↑K : Set W) ⊆ X) (hcl : H.IsClique (K : Set W)) (p : ℕ)
    (hv : ∀ x ∈ K, c x < p) (hcard : K.card = p) : ∀ γ < p, ∃ x ∈ K, c x = γ := by
  classical
  have hinj : Set.InjOn c (K : Set W) := by
    intro x hx y hy hxy
    by_contra hne
    exact hc x (hK hx) y (hK hy) (hcl hx hy hne) hxy
  have hsub : K.image c ⊆ Finset.range p := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    simpa using hv x hx
  have heq : K.image c = Finset.range p :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj]; simp [hcard])
  intro γ hγ
  have : γ ∈ K.image c := by rw [heq]; simpa using hγ
  simpa using this
theorem perf_col [Fintype W] {H : SimpleGraph W} (hP : IsPerfect H) (X : Set W) (p : ℕ)
    (hcb : CB H X p) : ColP H X p := by
  classical
  have h := hP X
  obtain ⟨s, hs⟩ := SimpleGraph.exists_isNClique_cliqueNum (G := H.induce X)
  have hle : (H.induce X).cliqueNum ≤ p := by
    rw [← hs.2]
    have := hcb (s.map (Function.Embedding.subtype _)) ?_ ?_
    · simpa using this
    · intro x hx
      simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
        Finset.mem_coe] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact y.2
    · intro x hx y hy hne
      simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
        Finset.mem_coe] at hx hy
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      have hne' : x' ≠ y' := fun e => hne (by rw [e])
      have := hs.1 hx' hy' hne'
      simpa using this
  have hcol : (H.induce X).Colorable p := by
    rw [← SimpleGraph.chromaticNumber_le_iff_colorable, h]
    exact_mod_cast hle
  obtain ⟨C⟩ := hcol
  refine ⟨fun w => if hw : w ∈ X then (C ⟨w, hw⟩ : ℕ) else 0, ?_, ?_⟩
  · intro u hu v hv huv
    simp only [hu, hv, dite_true]
    intro he
    have := C.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) (by simpa using huv)
    exact this (Fin.ext he)
  · intro x hx
    simp [hx]
theorem chrom_le_of_col {H : SimpleGraph W} {X : Set W} {c : W → ℕ} {p : ℕ}
    (hc : ProperOn H X c) (hv : ∀ x ∈ X, c x < p) : (H.induce X).chromaticNumber ≤ p := by
  apply SimpleGraph.Colorable.chromaticNumber_le
  refine ⟨SimpleGraph.Coloring.mk (fun x => (⟨c x.1, hv x.1 x.2⟩ : Fin p)) ?_⟩
  intro u v huv he
  exact hc u.1 u.2 v.1 v.2 (by simpa using huv) (by simpa using congrArg Fin.val he)
theorem card_le_cliqueNum_induce [Finite W] {H : SimpleGraph W} {X : Set W} (K : Finset W)
    (hK : (↑K : Set W) ⊆ X) (hcl : H.IsClique (K : Set W)) : K.card ≤ (H.induce X).cliqueNum := by
  classical
  let K' : Finset X := K.subtype (· ∈ X)
  have hc : (H.induce X).IsClique (K' : Set X) := by
    intro x hx y hy hne
    simp only [K', Finset.mem_coe, Finset.mem_subtype] at hx hy
    have := hcl hx hy (fun e => hne (Subtype.ext e))
    simpa using this
  have h1 : K'.card = K.card := by
    simp only [K']
    rw [Finset.card_subtype]
    congr 1
    exact Finset.filter_true_of_mem (fun x hx => hK hx)
  rw [← h1]
  exact hc.card_le_cliqueNum
end
section Q
variable {W : Type*} (H : SimpleGraph W) (z : W) (D : Set W)
def QStmt (k : ℕ) : Prop :=
  ∀ X : Set W, X ⊆ D → z ∉ X → ∀ p, k ≤ p → CB H X p → CB H (X ∩ {x | H.Adj z x}) (p - k) →
    ∃ c : W → ℕ, ProperOn H X c ∧ (∀ x ∈ X, c x < p) ∧ ∀ x ∈ X ∩ {x | H.Adj z x}, c x < p - k
variable {H z D}
theorem q_zero (PP : ∀ X ⊆ D, ∀ p, CB H X p → ColP H X p) : QStmt H z D 0 := by
  intro X hX hz p _ hcb _
  obtain ⟨c, hc, hv⟩ := PP X hX p hcb
  exact ⟨c, hc, hv, fun x hx => by simpa using hv x hx.1⟩
theorem q_one (PP : ∀ X ⊆ D, ∀ p, CB H X p → ColP H X p) (hzD : z ∈ D) : QStmt H z D 1 := by
  classical
  intro X hX hz p hp hcb hcbN
  have hcb' : CB H (insert z X) p := by
    intro K hK hcl
    by_cases hzK : z ∈ K
    · have h1 := hcbN (K.erase z) ?_ (hcl.subset (by simp))
      · have := Finset.card_erase_add_one hzK
        omega
      · intro x hx
        simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at hx
        refine ⟨?_, ?_⟩
        · rcases hK hx.1 with h | h
          · exact absurd h hx.2
          · exact h
        · exact hcl hzK hx.1 (Ne.symm hx.2)
    · refine hcb K ?_ hcl
      intro x hx
      rcases hK hx with h | h
      · subst h; exact absurd hx hzK
      · exact h
  obtain ⟨c, hc, hv⟩ := PP (insert z X) (Set.insert_subset hzD hX) p hcb'
  let σ := Equiv.swap (c z) (p - 1)
  have hcz : c z < p := hv z (Set.mem_insert _ _)
  refine ⟨fun x => σ (c x), ?_, ?_, ?_⟩
  · intro u hu v hv' huv he
    exact hc u (Set.mem_insert_of_mem _ hu) v (Set.mem_insert_of_mem _ hv') huv (σ.injective he)
  · intro x hx
    have hcx := hv x (Set.mem_insert_of_mem _ hx)
    simp only [σ, Equiv.swap_apply_def]
    split_ifs <;> omega
  · intro x hx
    have hcx := hv x (Set.mem_insert_of_mem _ hx.1)
    have hne : c x ≠ c z := fun e =>
      hc z (Set.mem_insert _ _) x (Set.mem_insert_of_mem _ hx.1) hx.2 e.symm
    simp only [σ, Equiv.swap_apply_def]
    split_ifs <;> omega
theorem q_step {k : ℕ} (hk : 1 ≤ k) (hQ : QStmt H z D k) : QStmt H z D (k + 1) := by
  classical
  intro X hX hz p hp hcb hcbN
  by_cases hc1 : CB H X (p - 1)
  · obtain ⟨c, hc, hv, hvN⟩ := hQ X hX hz (p - 1) (by omega) hc1
      (by rw [show p - 1 - k = p - (k + 1) by omega]; exact hcbN)
    exact ⟨c, hc, fun x hx => by have := hv x hx; omega,
      fun x hx => by have := hvN x hx; omega⟩
  · obtain ⟨c, hc, hv, hvN⟩ := hQ X hX hz p (by omega) hcb (hcbN.mono subset_rfl (by omega))
    let S : Set W := {x | x ∈ X ∧ c x = p - k}
    have hX' : X \ S ⊆ D := Set.sdiff_subset.trans hX
    have hcbX' : CB H (X \ S) (p - 1) := by
      intro K hK hcl
      by_contra hlt
      push Not at hlt
      have hKX : (↑K : Set W) ⊆ X := hK.trans Set.sdiff_subset
      have hcard : K.card = p := le_antisymm (hcb K hKX hcl) (by omega)
      obtain ⟨x, hxK, hxc⟩ := clique_attains hc K hKX hcl p (fun x hx => hv x (hKX hx)) hcard
        (p - k) (by omega)
      exact (hK hxK).2 ⟨hKX hxK, hxc⟩
    obtain ⟨c', hc', hv', hvN'⟩ := hQ (X \ S) hX' (fun h => hz h.1) (p - 1) (by omega) hcbX'
      ((hcbN.mono (Set.inter_subset_inter_left _ Set.sdiff_subset) (by omega)))
    refine ⟨fun x => if x ∈ S then p - 1 else c' x, ?_, ?_, ?_⟩
    · intro u hu v hv2 huv
      by_cases hus : u ∈ S <;> by_cases hvs : v ∈ S
      · exact absurd (hus.2.trans hvs.2.symm) (hc u hu v hv2 huv)
      · simp only [hus, hvs, if_true, if_false]
        have := hv' v ⟨hv2, hvs⟩; omega
      · simp only [hus, hvs, if_true, if_false]
        have := hv' u ⟨hu, hus⟩; omega
      · simp only [hus, hvs, if_false]
        exact hc' u ⟨hu, hus⟩ v ⟨hv2, hvs⟩ huv
    · intro x hx
      by_cases hxs : x ∈ S
      · simp only [hxs, if_true]; omega
      · simp only [hxs, if_false]; have := hv' x ⟨hx, hxs⟩; omega
    · intro x hx
      have hxs : x ∉ S := fun h => by have := hvN x hx; have := h.2; omega
      simp only [hxs, if_false]
      have := hvN' x ⟨⟨hx.1, hxs⟩, hx.2⟩
      omega
theorem q_all (PP : ∀ X ⊆ D, ∀ p, CB H X p → ColP H X p) (hzD : z ∈ D) :
    ∀ k, QStmt H z D k := by
  intro k
  induction k with
  | zero => exact q_zero PP
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; exact q_one PP hzD
    · exact q_step h ih
end Q
end MinImp2BSP
namespace MinImp2BSP
open StrongPerfectGraph.Main
theorem small_col {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (hmin : ∀ n : ℕ, n < Fintype.card V → ∀ H : SimpleGraph (Fin n), IsBerge H → IsPerfect H)
    (H : SimpleGraph W) (hB : IsBerge H) (S : Finset W) (hS : S.card < Fintype.card V) :
    ∀ X ⊆ (S : Set W), ∀ p, CB H X p → ColP H X p := by
  classical
  intro X hX p hcb
  let e : (S : Set W) ≃ Fin S.card := (S.equivFin.trans (Equiv.refl _))
  let f : Fin S.card → W := fun i => (e.symm i : W)
  have hf : Function.Injective f := by
    intro i j h
    exact e.symm.injective (Subtype.ext h)
  let H₀ : SimpleGraph (Fin S.card) := H.comap f
  have hB0 : IsBerge H₀ := isBerge_of_inj f hf (fun a b => Iff.rfl) hB
  have hP0 := hmin S.card hS H₀ hB0
  let X₀ : Set (Fin S.card) := {i | f i ∈ X}
  have hcb0 : CB H₀ X₀ p := by
    intro K hK hcl
    have := hcb (K.map ⟨f, hf⟩) ?_ ?_
    · simpa using this
    · intro x hx
      simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact hK hy
    · intro x hx y hy hne
      simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe] at hx hy
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      exact hcl hx' hy' (fun h => hne (by rw [h]))
  obtain ⟨c₀, hc₀, hv₀⟩ := perf_col hP0 X₀ p hcb0
  have hfe : ∀ w (hw : w ∈ (S : Set W)), f (e ⟨w, hw⟩) = w := by
    intro w hw; simp [f]
  refine ⟨fun w => if hw : w ∈ (S : Set W) then c₀ (e ⟨w, hw⟩) else 0, ?_, ?_⟩
  · intro u hu v hv huv
    have hu' := hX hu
    have hv' := hX hv
    simp only [hu', hv', dite_true]
    apply hc₀
    · show f _ ∈ X; rw [hfe]; exact hu
    · show f _ ∈ X; rw [hfe]; exact hv
    · show H.Adj (f _) (f _); rw [hfe, hfe]; exact huv
  · intro x hx
    have hx' := hX hx
    simp only [hx', dite_true]
    apply hv₀
    show f _ ∈ X; rw [hfe]; exact hx
theorem cb_some {V : Type*} (G : SimpleGraph V) (S Y : Set V) (p : ℕ) (h : CB G Y p) :
    CB (addVtx G S) (some '' Y) p := by
  classical
  intro K hK hcl
  have hsub : ∀ x ∈ K, ∃ y, x = some y := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := hK hx
    exact ⟨y, rfl⟩
  let K' : Finset V := K.preimage some (Option.some_injective V).injOn
  have hKK : K'.map ⟨some, Option.some_injective V⟩ = K := by
    ext x
    simp only [K', Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx
      obtain ⟨y, rfl⟩ := hsub x hx
      exact ⟨y, hx, rfl⟩
  have := h K' ?_ ?_
  · rw [← hKK]; simpa using this
  · intro y hy
    simp only [K', Finset.coe_preimage, Set.mem_preimage, Finset.mem_coe] at hy
    obtain ⟨y', hy', he⟩ := hK hy
    cases he
    exact hy'
  · intro x hx y hy hne
    simp only [K', Finset.coe_preimage, Set.mem_preimage, Finset.mem_coe] at hx hy
    exact hcl hx hy (fun e => hne (Option.some_injective V e))
end MinImp2BSP
namespace MinImp2BSP
open StrongPerfectGraph.Main
section comp
variable {V : Type*} (G : SimpleGraph V) (A : Set V)
def compOf (v : V) : Set V :=
  {w | ∃ (hv : v ∈ A) (hw : w ∈ A), (G.induce A).Reachable ⟨v, hv⟩ ⟨w, hw⟩}
variable {G A}
theorem mem_compOf_self {v : V} (hv : v ∈ A) : v ∈ compOf G A v := ⟨hv, hv, .refl _⟩
theorem compOf_sub (v : V) : compOf G A v ⊆ A := fun _ ⟨_, hw, _⟩ => hw
theorem compOf_adj {v w u : V} (hw : w ∈ compOf G A v) (hu : u ∈ A) (hadj : G.Adj w u) :
    u ∈ compOf G A v := by
  obtain ⟨hv, hw', hr⟩ := hw
  refine ⟨hv, hu, hr.trans ?_⟩
  exact SimpleGraph.Adj.reachable (by simpa using hadj)
theorem compOf_eq {v w : V} (hw : w ∈ compOf G A v) : compOf G A w = compOf G A v := by
  obtain ⟨hv, hw', hr⟩ := hw
  ext x
  constructor
  · rintro ⟨_, hx, hr'⟩; exact ⟨hv, hx, hr.trans hr'⟩
  · rintro ⟨_, hx, hr'⟩; exact ⟨hw', hx, hr.symm.trans hr'⟩
end comp
open Classical in
noncomputable def clq {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Set V) : ℕ :=
  ((Finset.univ : Finset (Finset V)).filter
    (fun K : Finset V => (↑K : Set V) ⊆ X ∧ G.IsClique (K : Set V))).sup Finset.card
theorem clq_cb {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Set V) : CB G X (clq G X) := by
  classical
  intro K hK hcl
  unfold clq
  exact Finset.le_sup (f := Finset.card) (s := (Finset.univ : Finset (Finset V)).filter
    (fun K : Finset V => (↑K : Set V) ⊆ X ∧ G.IsClique (K : Set V)))
    (Finset.mem_filter.2 ⟨Finset.mem_univ K, hK, hcl⟩)
theorem clq_attain {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Set V) :
    ∃ K : Finset V, (↑K : Set V) ⊆ X ∧ G.IsClique (K : Set V) ∧ K.card = clq G X := by
  classical
  have hne : ((Finset.univ : Finset (Finset V)).filter
      (fun K : Finset V => (↑K : Set V) ⊆ X ∧ G.IsClique (K : Set V))).Nonempty :=
    ⟨∅, by simp⟩
  obtain ⟨K, hK, he⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  refine ⟨K, (Finset.mem_filter.1 hK).2.1, (Finset.mem_filter.1 hK).2.2, ?_⟩
  unfold clq
  convert he.symm
theorem card_lt_of_not_mem {V : Type*} [Fintype V] [DecidableEq V] (X : Set V) [DecidablePred (· ∈ X)]
    (x : V) (hx : x ∉ X) : (Finset.univ.filter (· ∈ X)).card < Fintype.card V := by
  calc (Finset.univ.filter (· ∈ X)).card ≤ (Finset.univ.erase x).card := by
        apply Finset.card_le_card
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        rintro rfl; exact hx hy
    _ < Fintype.card V := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
        have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨x⟩
        simp; omega
theorem core {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsMinimumImperfect G) (A B : Set V) (hsk : IsSkewPartition G A B)
    (hbal : IsBalanced G A B)
    (hsize : ∀ v ∈ A, ∃ a1 a2, a1 ≠ a2 ∧ a1 ∈ A ∧ a2 ∈ A ∧ a1 ∉ compOf G A v ∧
      a2 ∉ compOf G A v) : False := by
  classical
  obtain ⟨hB, hNP, hmin⟩ := hG
  obtain ⟨hdisj, hU, hAc, hBc⟩ := hsk
  have hmemU : ∀ w, w ∉ A → w ∈ B := by
    intro w hw
    have : w ∈ A ∪ B := hU ▸ Set.mem_univ w
    rcases this with h | h
    · exact absurd h hw
    · exact h
  have hAB : ∀ w, w ∈ A → w ∉ B := fun w hA hB' => Set.disjoint_left.1 hdisj hA hB'
  unfold IsConnectedSet at hBc
  push Not at hBc
  obtain ⟨u, hu, v, hv, huv⟩ := hBc
  set B1 := compOf Gᶜ B u with hB1def
  have hB1sub : B1 ⊆ B := compOf_sub u
  have hu1 : u ∈ B1 := mem_compOf_self hu
  have hv1 : v ∉ B1 := by
    rintro ⟨_, _, hr⟩; exact huv hr
  have hcomp : ∀ x ∈ B1, ∀ w ∈ B, w ∉ B1 → G.Adj x w := by
    intro x hx w hw hw1
    by_contra hna
    have hne : x ≠ w := by rintro rfl; exact hw1 hx
    exact hw1 (compOf_adj hx hw ((SimpleGraph.compl_adj G x w).2 ⟨hne, hna⟩))
  set s := clq G B1 with hs
  set t := clq G Set.univ with ht
  have hst : s ≤ t := by
    obtain ⟨K, hK, hcl, hc⟩ := clq_attain G B1
    have h := clq_cb G Set.univ K (Set.subset_univ _) hcl
    omega
  have hG' : IsBerge (addVtx G B1) := addVtx_berge G A B B1 hB hU hbal hB1sub hcomp
  have key : ∀ v ∈ A, ∃ c : V → ℕ, ProperOn G (B ∪ compOf G A v) c ∧
      (∀ x ∈ B ∪ compOf G A v, c x < t) ∧ (∀ x ∈ B1, c x < s) := by
    intro v hvA
    obtain ⟨a1, a2, h12, ha1, ha2, ha1c, ha2c⟩ := hsize v hvA
    let D : Finset (Option V) := insert none
      ((Finset.univ.filter (fun x => x ≠ a1 ∧ x ≠ a2)).map ⟨some, Option.some_injective V⟩)
    have hDcard : D.card < Fintype.card V := by
      have h1 : (Finset.univ.filter (fun x => x ≠ a1 ∧ x ≠ a2)).card ≤
          ((Finset.univ.erase a1).erase a2).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp [hx.1, hx.2]
      have h2 : ((Finset.univ.erase a1).erase a2).card = Fintype.card V - 2 := by
        rw [Finset.card_erase_of_mem (by simp [Ne.symm h12]), Finset.card_erase_of_mem (by simp)]
        simp; omega
      have h3 : 2 ≤ Fintype.card V := by
        have := Finset.card_le_univ ({a1, a2} : Finset V)
        rw [Finset.card_pair h12] at this; exact this
      calc D.card ≤ _ + 1 := Finset.card_insert_le _ _
        _ = (Finset.univ.filter (fun x => x ≠ a1 ∧ x ≠ a2)).card + 1 := by simp
        _ < Fintype.card V := by omega
    have PP := small_col hmin (addVtx G B1) hG' D hDcard
    have hzD : none ∈ (D : Set (Option V)) := by simp [D]
    have Q := q_all (H := addVtx G B1) (z := none) (D := (D : Set (Option V))) PP hzD (t - s)
    set Y := B ∪ compOf G A v with hY
    have hXD : some '' Y ⊆ (D : Set (Option V)) := by
      rintro _ ⟨y, hy, rfl⟩
      have hy1 : y ≠ a1 := by
        rintro rfl
        rcases hy with h | h
        · exact hAB _ ha1 h
        · exact ha1c h
      have hy2 : y ≠ a2 := by
        rintro rfl
        rcases hy with h | h
        · exact hAB _ ha2 h
        · exact ha2c h
      simp [D, hy1, hy2]
    have hzX : none ∉ some '' Y := by simp
    have hcbX : CB (addVtx G B1) (some '' Y) t :=
      cb_some G B1 Y t ((clq_cb G Set.univ).mono (Set.subset_univ _) le_rfl)
    have hcbN : CB (addVtx G B1) (some '' Y ∩ {x | (addVtx G B1).Adj none x}) (t - (t - s)) := by
      rw [show t - (t - s) = s by omega]
      apply (cb_some G B1 B1 s (clq_cb G B1)).mono _ le_rfl
      rintro _ ⟨⟨y, _, rfl⟩, hy⟩
      exact ⟨y, by simpa using hy, rfl⟩
    obtain ⟨c, hc, hvc, hvN⟩ := Q (some '' Y) hXD hzX t (by omega) hcbX hcbN
    refine ⟨fun x => c (some x), ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      exact hc (some x) ⟨x, hx, rfl⟩ (some y) ⟨y, hy, rfl⟩ (by simpa using hxy)
    · intro x hx; exact hvc (some x) ⟨x, hx, rfl⟩
    · intro x hx
      have := hvN (some x) ⟨⟨x, Or.inl (hB1sub hx), rfl⟩, by simpa using hx⟩
      rw [show t - (t - s) = s by omega] at this
      exact this
  let P : Set V → (V → ℕ) → Prop := fun T c =>
    ProperOn G (B ∪ T) c ∧ (∀ x ∈ B ∪ T, c x < t) ∧ (∀ x ∈ B1, c x < s)
  let col : Set V → V → ℕ := fun T => if h : ∃ c, P T c then h.choose else fun _ => 0
  have hcol : ∀ w ∈ A, P (compOf G A w) (col (compOf G A w)) := by
    intro w hw
    have h : ∃ c, P (compOf G A w) c := key w hw
    simp only [col, h, dite_true]
    exact h.choose_spec
  have hge : ∀ w ∈ A, ∀ y ∈ B, y ∉ B1 → s ≤ col (compOf G A w) y := by
    intro w hw y hy hy1
    obtain ⟨hp, hlt, hB1lt⟩ := hcol w hw
    by_contra hlt'
    push Not at hlt'
    obtain ⟨K, hK, hcl, hc⟩ := clq_attain G B1
    obtain ⟨x, hxK, hxc⟩ := clique_attains hp K (fun z hz => Or.inl (hB1sub (hK hz))) hcl s
      (fun z hz => hB1lt z (hK hz)) hc _ hlt'
    exact hp x (Or.inl (hB1sub (hK hxK))) y (Or.inl hy) (hcomp x (hK hxK) y hy hy1) hxc
  let C : Set V := B1 ∪ {x | x ∈ A ∧ col (compOf G A x) x < s}
  have hcbC : CB G C s := by
    intro K hK hcl
    by_cases hx0 : ∃ x0 ∈ K, x0 ∈ A
    · obtain ⟨x0, hx0K, hx0A⟩ := hx0
      obtain ⟨hp, _, hB1lt⟩ := hcol x0 hx0A
      have hmem : ∀ y ∈ K, y ∈ A → y ∈ compOf G A x0 := by
        intro y hy hyA
        by_cases hyx : y = x0
        · subst hyx; exact mem_compOf_self hyA
        · exact compOf_adj (mem_compOf_self hx0A) hyA (hcl hx0K hy (Ne.symm hyx))
      refine (clique_card_le hp K ?_ hcl 0 s ?_).trans (by omega)
      · intro y hy
        by_cases hyA : y ∈ A
        · exact Or.inr (hmem y hy hyA)
        · rcases hK hy with h | h
          · exact Or.inl (hB1sub h)
          · exact absurd h.1 hyA
      · intro y hy
        refine ⟨Nat.zero_le _, ?_⟩
        by_cases hyA : y ∈ A
        · rcases hK hy with h | h
          · exact absurd (hB1sub h) (hAB _ hyA)
          · have := h.2
            rwa [compOf_eq (hmem y hy hyA)] at this
        · rcases hK hy with h | h
          · exact hB1lt y h
          · exact absurd h.1 hyA
    · push Not at hx0
      apply clq_cb G B1 K _ hcl
      intro y hy
      rcases hK hy with h | h
      · exact h
      · exact absurd h.1 (hx0 y hy)
  obtain ⟨a0, ha0⟩ : ∃ a0, a0 ∈ A := by
    unfold IsConnectedSet at hAc
    push Not at hAc
    obtain ⟨a, ha, _⟩ := hAc
    exact ⟨a, ha⟩
  have hcbD : CB G Cᶜ (t - s) := by
    intro K hK hcl
    have hnot : ∀ y ∈ K, y ∉ C := fun y hy => hK hy
    obtain ⟨x0, hx0A, hx0K⟩ : ∃ x0, x0 ∈ A ∧ ∀ y ∈ K, y ∈ A → y ∈ compOf G A x0 := by
      by_cases hx : ∃ x0 ∈ K, x0 ∈ A
      · obtain ⟨x0, hx0K, hx0A⟩ := hx
        refine ⟨x0, hx0A, fun y hy hyA => ?_⟩
        by_cases hyx : y = x0
        · subst hyx; exact mem_compOf_self hyA
        · exact compOf_adj (mem_compOf_self hx0A) hyA (hcl hx0K hy (Ne.symm hyx))
      · push Not at hx
        exact ⟨a0, ha0, fun y hy hyA => absurd hyA (hx y hy)⟩
    obtain ⟨hp, hlt, _⟩ := hcol x0 hx0A
    have hin : ∀ y ∈ K, y ∈ B ∪ compOf G A x0 := by
      intro y hy
      by_cases hyA : y ∈ A
      · exact Or.inr (hx0K y hy hyA)
      · exact Or.inl (hmemU y hyA)
    refine clique_card_le hp K hin hcl s t ?_
    intro y hy
    refine ⟨?_, hlt y (hin y hy)⟩
    by_cases hyA : y ∈ A
    · have h1 := hnot y hy
      have h2 : ¬ (col (compOf G A y) y < s) := fun h => h1 (Or.inr ⟨hyA, h⟩)
      rw [compOf_eq (hx0K y hy hyA)] at h2
      omega
    · exact hge x0 hx0A y (hmemU y hyA) (fun h => hnot y hy (Or.inl h))
  have hvC : v ∉ C := by
    rintro (h | h)
    · exact hv1 h
    · exact hAB _ h.1 hv
  have huC : u ∈ C := Or.inl hu1
  obtain ⟨cC, hcC, hvC'⟩ := small_col hmin G hB (Finset.univ.filter (· ∈ C)) (card_lt_of_not_mem C v hvC) C
    (fun y hy => by simp [hy]) s hcbC
  obtain ⟨cD, hcD, hvD⟩ := small_col hmin G hB (Finset.univ.filter (· ∈ Cᶜ))
    (card_lt_of_not_mem Cᶜ u (by simpa using huC)) Cᶜ (fun y hy => by simpa using hy) (t - s) hcbD
  let ctot : V → ℕ := fun x => if x ∈ C then cC x else s + cD x
  have hctot : ProperOn G Set.univ ctot := by
    intro x _ y _ hxy
    by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
    · simp only [ctot, hx, hy, if_true]; exact hcC x hx y hy hxy
    · simp only [ctot, hx, hy, if_true, if_false]; have := hvC' x hx; omega
    · simp only [ctot, hx, hy, if_true, if_false]; have := hvC' y hy; omega
    · simp only [ctot, hx, hy, if_false]
      have := hcD x hx y hy hxy; omega
  have hctotv : ∀ x ∈ (Set.univ : Set V), ctot x < t := by
    intro x _
    by_cases hx : x ∈ C
    · simp only [ctot, hx, if_true]; have := hvC' x hx; omega
    · simp only [ctot, hx, if_false]; have := hvD x hx; omega
  apply hNP
  intro X
  apply le_antisymm _ SimpleGraph.cliqueNum_le_chromaticNumber
  by_cases hX : X = Set.univ
  · subst hX
    obtain ⟨K, hK, hcl, hc⟩ := clq_attain G Set.univ
    have h1 := card_le_cliqueNum_induce (H := G) (X := Set.univ) K hK hcl
    calc (G.induce Set.univ).chromaticNumber ≤ t := chrom_le_of_col hctot hctotv
      _ ≤ _ := by
        have : t = K.card := by omega
        rw [this]; exact_mod_cast h1
  · obtain ⟨x, hx⟩ : ∃ x, x ∉ X := by
      by_contra h; push Not at h; exact hX (Set.eq_univ_of_forall h)
    obtain ⟨c, hc, hvc⟩ := small_col hmin G hB (Finset.univ.filter (· ∈ X)) (card_lt_of_not_mem X x hx) X (fun y hy => by simp [hy])
      (G.induce X).cliqueNum (fun K hK hcl => card_le_cliqueNum_induce K hK hcl)
    exact chrom_le_of_col hc hvc
end MinImp2BSP
namespace MinImp2BSP
open StrongPerfectGraph.Main SPGT
theorem walk_adj {V : Type*} {H : SimpleGraph V} : ∀ {x y : V} (_ : H.Walk x y), x ≠ y →
    ∃ z, H.Adj x z := by
  intro x y p hxy
  cases p with
  | nil => exact absurd rfl hxy
  | cons h _ => exact ⟨_, h⟩
theorem isolated_of_not_size {V : Type*} (H : SimpleGraph V) (A : Set V)
    (hAc : ¬ IsConnectedSet H A)
    (hs : ¬ ∀ v ∈ A, ∃ a1 a2, a1 ≠ a2 ∧ a1 ∈ A ∧ a2 ∈ A ∧ a1 ∉ compOf H A v ∧
      a2 ∉ compOf H A v) :
    ∃ a ∈ A, ∃ a2 ∈ A, a2 ≠ a ∧ ∀ w ∈ A, ¬ H.Adj a w := by
  push Not at hs
  obtain ⟨v, hvA, hv⟩ := hs
  unfold IsConnectedSet at hAc
  push Not at hAc
  obtain ⟨x, hx, y, hy, hxy⟩ := hAc
  obtain ⟨a, haA, hac⟩ : ∃ a ∈ A, a ∉ compOf H A v := by
    by_contra hcon
    push Not at hcon
    obtain ⟨_, _, h1⟩ := hcon x hx
    obtain ⟨_, _, h2⟩ := hcon y hy
    exact hxy (h1.symm.trans h2)
  refine ⟨a, haA, v, hvA, ?_, ?_⟩
  · rintro rfl; exact hac (mem_compOf_self hvA)
  · intro w hw hadj
    have hwc : w ∉ compOf H A v := by
      intro hwc
      exact hac (compOf_adj hwc haA (H.adj_symm hadj))
    have hne : a ≠ w := H.ne_of_adj hadj
    exact hwc (hv a w hne haA hw hac)
theorem compl_minimp {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsMinimumImperfect G) : IsMinimumImperfect Gᶜ := by
  obtain ⟨hB, hNP, hmin⟩ := hG
  refine ⟨⟨hB.2, by rw [compl_compl]; exact hB.1⟩, fun hP => hNP ?_, hmin⟩
  have := complement_perfect Gᶜ hP
  rwa [compl_compl] at this
theorem compl_skew {V : Type*} (G : SimpleGraph V) (A B : Set V) (h : IsSkewPartition G A B) :
    IsSkewPartition Gᶜ B A := by
  obtain ⟨hd, hU, hA, hB⟩ := h
  exact ⟨hd.symm, by rw [Set.union_comm]; exact hU, hB, by rw [compl_compl]; exact hA⟩
theorem ends_ne {V : Type*} {H : SimpleGraph V} {p : List V} {u v : V} (hp : IsInducedPath H p)
    (hodd : Odd (p.length - 1)) (hh : p.head? = some u) (hl : p.getLast? = some v) : u ≠ v := by
  obtain ⟨_, hnd, _⟩ := hp
  rintro rfl
  match p, hnd, hodd, hh, hl with
  | [], _, _, h, _ => simp at h
  | [a], _, hodd, _, _ => simp at hodd
  | a :: b :: l, hnd, _, hh, hl =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    have hlast : (a :: b :: l).getLast (by simp) = a := by
      have := List.getLast?_eq_some_iff.1 hl
      rw [List.getLast?_eq_getLast (by simp)] at hl
      simpa using hl
    have hmem : (b :: l).getLast (by simp) ∈ b :: l := List.getLast_mem _
    rw [List.getLast_cons (by simp)] at hlast
    rw [hlast] at hmem
    exact (List.nodup_cons.1 hnd).1 hmem
theorem compl_bal {V : Type*} (G : SimpleGraph V) (A B : Set V) (h : IsBalanced G A B) :
    IsBalanced Gᶜ B A := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · intro p u v hp hodd hh hl hu hv hnadj hint
    have hne := ends_ne hp hodd hh hl
    have hadj : G.Adj u v := by
      by_contra hc
      exact hnadj ((SimpleGraph.compl_adj G u v).2 ⟨hne, hc⟩)
    exact h2 p u v hp hodd hh hl hu hv hadj hint
  · intro p u v hp hodd hh hl hu hv hadj hint
    rw [compl_compl] at hp
    exact h1 p u v hp hodd hh hl hu hv ((SimpleGraph.compl_adj G u v).1 hadj).2 hint
theorem leaf {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsMinimumImperfect G) : ¬ AdmitsBalancedSkewPartition G := by
  rintro ⟨A, B, hsk, hbal⟩
  by_cases h1 : ∀ v ∈ A, ∃ a1 a2, a1 ≠ a2 ∧ a1 ∈ A ∧ a2 ∈ A ∧ a1 ∉ compOf G A v ∧
      a2 ∉ compOf G A v
  · exact core G hG A B hsk hbal h1
  obtain ⟨a, haA, a2, ha2A, ha2ne, hiso⟩ := isolated_of_not_size G A hsk.2.2.1 h1
  by_cases h2 : ∀ v ∈ B, ∃ a1 a2, a1 ≠ a2 ∧ a1 ∈ B ∧ a2 ∈ B ∧ a1 ∉ compOf Gᶜ B v ∧
      a2 ∉ compOf Gᶜ B v
  · exact core Gᶜ (compl_minimp G hG) B A (compl_skew G A B hsk) (compl_bal G A B hbal) h2
  obtain ⟨b, hbB, -, -, -, hisoB⟩ := isolated_of_not_size Gᶜ B hsk.2.2.2 h2
  obtain ⟨hdisj, hU, -, -⟩ := hsk
  have hinB : ∀ x, x ∉ A → x ∈ B := by
    intro x hx
    have : x ∈ A ∪ B := hU ▸ Set.mem_univ x
    rcases this with h | h
    · exact absurd h hx
    · exact h
  apply minimum_imperfect_no_star_cutset G hG
  refine ⟨insert b {x | G.Adj a x}, ⟨b, Set.mem_insert _ _, ?_⟩, ?_⟩
  · intro x hx hxb
    rcases hx with h | h
    · exact absurd h hxb
    · have hxB : x ∈ B := hinB x (fun hxA => hiso x hxA h)
      by_contra hc
      exact hisoB x hxB ((SimpleGraph.compl_adj G b x).2 ⟨Ne.symm hxb, hc⟩)
  · intro hcon
    have hab : a ≠ b := fun h => Set.disjoint_left.1 hdisj haA (h ▸ hbB)
    have ha2b : a2 ≠ b := fun h => Set.disjoint_left.1 hdisj ha2A (h ▸ hbB)
    have haC : a ∈ (insert b {x | G.Adj a x})ᶜ := by
      rintro (h | h)
      · exact hab h
      · exact G.irrefl h
    have ha2C : a2 ∈ (insert b {x | G.Adj a x})ᶜ := by
      rintro (h | h)
      · exact ha2b h
      · exact hiso a2 ha2A h
    obtain ⟨p⟩ := hcon a haC a2 ha2C
    obtain ⟨z, hz⟩ := walk_adj p (by
      intro h; exact ha2ne (congrArg Subtype.val h).symm)
    have hz' : G.Adj a z.1 := by simpa using hz
    exact z.2 (Or.inr hz')
end MinImp2BSP
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : StrongPerfectGraph.Main.IsMinimumImperfect G) :
    ¬ StrongPerfectGraph.Main.AdmitsBalancedSkewPartition G :=
  MinImp2BSP.leaf G hG
