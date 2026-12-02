-- Prove2me | solution 1 for MaxIsoVertexCuts.Shredders.lemma_3_9
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:01:49.133791+00:00
-- url     : https://prove2.me/submissions/8a5b544e-072e-46ec-8b21-70e2f8ee7dc3

import Definitions.hex_38.hex_38.Def_MaxIsoVertexCuts_Shredders_CollectionTargets
import Theorems.hex_45.hex_94.Thm_MaxIsoVertexCuts_Shredders_proposition_3_3

section
set_option autoImplicit false
open Classical
open scoped BigOperators
noncomputable section

namespace MaxIsoVertexCuts.Shredders.Dev.Shore

theorem mem_nbhd {n : ℕ} (G : SimpleGraph (Fin n)) (L : Finset (Fin n)) (v : Fin n) :
    v ∈ HypRecov.nbhd G L ↔ v ∉ L ∧ ∃ u ∈ L, G.Adj u v := by
  simp [HypRecov.nbhd]

theorem mem_cN {n : ℕ} (G : SimpleGraph (Fin n)) (L : Finset (Fin n)) (v : Fin n) :
    v ∈ closedNbhd G L ↔ v ∈ L ∨ ∃ u ∈ L, G.Adj u v := by
  unfold closedNbhd
  rw [Finset.mem_union, mem_nbhd]
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · by_cases hv : v ∈ L
      · exact Or.inl hv
      · exact Or.inr ⟨hv, h⟩

theorem cN_mono {n : ℕ} (G : SimpleGraph (Fin n)) {X Y : VSet n} (h : X ⊆ Y) :
    closedNbhd G X ⊆ closedNbhd G Y := by
  intro v hv
  rw [mem_cN] at hv ⊢
  rcases hv with hv | ⟨u, hu, hadj⟩
  · exact Or.inl (h hv)
  · exact Or.inr ⟨u, h hu, hadj⟩

theorem nbhd_sub_cN {n : ℕ} (G : SimpleGraph (Fin n)) (X : VSet n) :
    HypRecov.nbhd G X ⊆ closedNbhd G X := fun v hv => Finset.mem_union_right _ hv

theorem cN_union {n : ℕ} (G : SimpleGraph (Fin n)) (X Y : VSet n) :
    closedNbhd G (X ∪ Y) ⊆ closedNbhd G X ∪ closedNbhd G Y := by
  intro v hv
  rw [mem_cN] at hv
  rw [Finset.mem_union, mem_cN, mem_cN]
  rcases hv with hv | ⟨u, hu, hadj⟩
  · rcases Finset.mem_union.1 hv with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
  · rcases Finset.mem_union.1 hu with h | h
    · exact Or.inl (Or.inr ⟨u, h, hadj⟩)
    · exact Or.inr (Or.inr ⟨u, h, hadj⟩)

theorem weight_mono {n : ℕ} (w : Fin n → ℝ) (hw : Positive w) {S S' : VSet n} (h : S ⊆ S') :
    weight w S ≤ weight w S' :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun v _ _ => (hw v).le)

def Feas {n : ℕ} (G : SimpleGraph (Fin n)) (X Y L : VSet n) : Prop :=
  X ⊆ L ∧ Disjoint (closedNbhd G L) Y

def cutOf {n : ℕ} (G : SimpleGraph (Fin n)) (L : VSet n) : Cut n :=
  ⟨L, HypRecov.nbhd G L, Finset.univ \ closedNbhd G L⟩

theorem cutOf_isXY {n : ℕ} (G : SimpleGraph (Fin n)) {X Y L : VSet n} (hX : X.Nonempty)
    (hY : Y.Nonempty) (hXY : Disjoint X Y) (h : Feas G X Y L) : IsXYCut G X Y (cutOf G L) := by
  refine ⟨hX, hY, hXY, ⟨?_, ?_, ?_, ?_, ?_⟩, h.1, ?_⟩
  · simp only [cutOf, Finset.disjoint_left]
    intro v hv hv'
    exact ((mem_nbhd G L v).1 hv').1 hv
  · simp only [cutOf, Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hv'
    exact hv' (Finset.mem_union_left _ hv)
  · simp only [cutOf, Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hv'
    exact hv' (Finset.mem_union_right _ hv)
  · ext v
    simp only [cutOf, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    by_cases hv : v ∈ closedNbhd G L
    · rcases Finset.mem_union.1 hv with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
    · exact Or.inr hv
  · intro u hu v hv hadj
    simp only [cutOf, Finset.mem_sdiff, Finset.mem_univ, true_and] at hv
    apply hv
    rw [mem_cN]
    exact Or.inr ⟨u, hu, hadj⟩
  · intro y hy
    simp only [cutOf, Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hc
    exact Finset.disjoint_left.1 h.2 hc hy

theorem nbhd_sub_sep {n : ℕ} {G : SimpleGraph (Fin n)} {c : Cut n} (hc : IsCut G c) :
    HypRecov.nbhd G c.L ⊆ c.S := by
  intro v hv
  rw [mem_nbhd] at hv
  obtain ⟨hvL, u, hu, hadj⟩ := hv
  have hall : v ∈ c.L ∪ c.S ∪ c.R := by rw [hc.2.2.2.1]; exact Finset.mem_univ _
  rcases Finset.mem_union.1 hall with h | h
  · rcases Finset.mem_union.1 h with h | h
    · exact absurd h hvL
    · exact h
  · exact absurd hadj (hc.2.2.2.2 u hu v h)

theorem feas_of_cut {n : ℕ} {G : SimpleGraph (Fin n)} {X Y : VSet n} {c : Cut n}
    (h : IsXYCut G X Y c) : Feas G X Y c.L := by
  obtain ⟨_, _, _, hc, hXL, hYR⟩ := h
  refine ⟨hXL, ?_⟩
  rw [Finset.disjoint_left]
  intro v hv hvY
  have hR := hYR hvY
  rcases Finset.mem_union.1 hv with h | h
  · exact Finset.disjoint_left.1 hc.2.1 h hR
  · exact Finset.disjoint_left.1 hc.2.2.1 (nbhd_sub_sep hc h) hR

theorem minShore_iff {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → ℝ) (hw : Positive w)
    {X Y L : VSet n} (hX : X.Nonempty) (hY : Y.Nonempty) (hXY : Disjoint X Y) :
    IsMinShore G w X Y L ↔ Feas G X Y L ∧
      ∀ L', Feas G X Y L' → weight w (HypRecov.nbhd G L) ≤ weight w (HypRecov.nbhd G L') := by
  constructor
  · rintro ⟨c, ⟨hc, hmin⟩, rfl⟩
    refine ⟨feas_of_cut hc, fun L' hL' => ?_⟩
    have h1 := hmin _ (cutOf_isXY G hX hY hXY hL')
    exact (weight_mono w hw (nbhd_sub_sep hc.2.2.2.1)).trans h1
  · rintro ⟨hF, hmin⟩
    refine ⟨cutOf G L, ⟨cutOf_isXY G hX hY hXY hF, fun d hd => ?_⟩, rfl⟩
    exact (hmin _ (feas_of_cut hd)).trans (weight_mono w hw (nbhd_sub_sep hd.2.2.2.1))

end MaxIsoVertexCuts.Shredders.Dev.Shore
end
end

section
set_option autoImplicit false
open Classical
open scoped BigOperators
noncomputable section

namespace MaxIsoVertexCuts.Shredders.Dev.Out1

open Dev.Shore

variable {n : ℕ}

def swapCut (c : Cut n) : Cut n := ⟨c.R, c.S, c.L⟩

theorem swap_xy {G : SimpleGraph (Fin n)} {X Y : VSet n} {c : Cut n} (h : IsXYCut G X Y c) :
    IsXYCut G Y X (swapCut c) := by
  obtain ⟨hX, hY, hXY, ⟨h1, h2, h3, h4, h5⟩, hXL, hYR⟩ := h
  refine ⟨hY, hX, hXY.symm, ⟨?_, ?_, ?_, ?_, ?_⟩, hYR, hXL⟩
  · exact h3.symm
  · exact h2.symm
  · exact h1.symm
  · rw [← h4]; ext v; simp [swapCut]; tauto
  · intro u hu v hv hadj
    exact h5 v hv u hu hadj.symm

theorem swap_min {G : SimpleGraph (Fin n)} {w : Fin n → ℝ} {X Y : VSet n} {c : Cut n}
    (h : IsMinCut G w X Y c) : IsMinCut G w Y X (swapCut c) := by
  refine ⟨swap_xy h.1, fun d hd => ?_⟩
  have := h.2 (swapCut d) (swap_xy hd)
  exact this

theorem sym_sep {G : SimpleGraph (Fin n)} {w : Fin n → ℝ} {X Y S : VSet n}
    (h : IsMinSeparator G w X Y S) : IsMinSeparator G w Y X S := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨swapCut c, swap_min hc, rfl⟩

theorem AShredder_swap (G : SimpleGraph (Fin n)) (w : Fin n → ℝ) (T A S : VSet n) (hA : A ⊆ T) :
    AShredder G w T A S ↔ AShredder G w T (T \ A) S := by
  unfold AShredder
  have e : T \ (T \ A) = A := Finset.sdiff_sdiff_eq_self hA
  rw [e]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨sym_sep h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨sym_sep h1, h2⟩

theorem outsiders_swap (G : SimpleGraph (Fin n)) (w : Fin n → ℝ) (T A : VSet n) (hA : A ⊆ T) :
    outsiders G w T A = outsiders G w T (T \ A) := by
  unfold outsiders
  apply Finset.filter_congr
  intro x _
  constructor
  · rintro ⟨S, hS, h⟩; exact ⟨S, (AShredder_swap G w T A S hA).1 hS, h⟩
  · rintro ⟨S, hS, h⟩; exact ⟨S, (AShredder_swap G w T A S hA).2 hS, h⟩

theorem weight_erase_lt (w : Fin n → ℝ) (hw : Positive w) (S : VSet n) (x : Fin n) (hx : x ∈ S) :
    weight w (S.erase x) < weight w S := by
  unfold weight
  rw [← Finset.add_sum_erase S w hx]
  have := hw x
  linarith

theorem sep_eq_nbhd {G : SimpleGraph (Fin n)} {w : Fin n → ℝ} (hw : Positive w) {X Y : VSet n}
    {c : Cut n} (hc : IsMinCut G w X Y c) : c.S = HypRecov.nbhd G c.L := by
  apply Finset.Subset.antisymm _ (nbhd_sub_sep hc.1.2.2.2.1)
  intro x hx
  by_contra hxN
  have hF := feas_of_cut hc.1
  have hd := cutOf_isXY G hc.1.1 hc.1.2.1 hc.1.2.2.1 hF
  have h1 := hc.2 _ hd
  have h2 : HypRecov.nbhd G c.L ⊆ c.S.erase x := by
    intro v hv
    rw [Finset.mem_erase]
    exact ⟨fun e => hxN (e ▸ hv), nbhd_sub_sep hc.1.2.2.2.1 hv⟩
  have h3 := weight_mono w hw h2
  have h4 := weight_erase_lt w hw c.S x hx
  simp only [cutOf] at h1
  linarith

def cutR (G : SimpleGraph (Fin n)) (R : VSet n) : Cut n :=
  ⟨Finset.univ \ closedNbhd G R, HypRecov.nbhd G R, R⟩

theorem cutR_isXY (G : SimpleGraph (Fin n)) {X Y R : VSet n} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hXY : Disjoint X Y) (hYR : Y ⊆ R) (hXR : Disjoint (closedNbhd G R) X) :
    IsXYCut G X Y (cutR G R) := by
  refine ⟨hX, hY, hXY, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, hYR⟩
  · simp only [cutR, Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hv
    exact hv (nbhd_sub_cN G R hv')
  · simp only [cutR, Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hv
    exact hv (Finset.mem_union_left _ hv')
  · simp only [cutR, Finset.disjoint_left]
    intro v hv hv'
    exact ((mem_nbhd G R v).1 hv).1 hv'
  · ext v
    simp only [cutR, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    by_cases hv : v ∈ closedNbhd G R
    · rcases Finset.mem_union.1 hv with h | h
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl hv)
  · intro u hu v hv hadj
    simp only [cutR, Finset.mem_sdiff, Finset.mem_univ, true_and] at hu
    apply hu
    rw [mem_cN]
    exact Or.inr ⟨v, hv, hadj.symm⟩
  · intro x hx
    simp only [cutR, Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hc
    exact Finset.disjoint_left.1 hXR hc hx

end MaxIsoVertexCuts.Shredders.Dev.Out1
end
end

section
set_option autoImplicit false
open Classical
open scoped BigOperators
noncomputable section

namespace MaxIsoVertexCuts.Shredders.Dev.Out2

open Dev.Shore Dev.Out1

variable {n : ℕ}

def Lx (G : SimpleGraph (Fin n)) (Sx A : VSet n) : VSet n :=
  Finset.univ.filter fun v => ∃ a ∈ A, ReachIn G (Finset.univ \ Sx) v a

theorem mem_Lx (G : SimpleGraph (Fin n)) (Sx A : VSet n) (v : Fin n) :
    v ∈ Lx G Sx A ↔ ∃ a ∈ A, ReachIn G (Finset.univ \ Sx) v a := by simp [Lx]

theorem Lx_disj_S (G : SimpleGraph (Fin n)) (Sx A : VSet n) : Disjoint (Lx G Sx A) Sx := by
  rw [Finset.disjoint_left]
  intro v hv hvS
  obtain ⟨a, _, hu, _, _⟩ := (mem_Lx G Sx A v).1 hv
  simp at hu
  exact hu hvS

theorem Lx_closed (G : SimpleGraph (Fin n)) (Sx A : VSet n) {u v : Fin n}
    (hu : u ∈ Lx G Sx A) (hadj : G.Adj u v) (hv : v ∉ Sx) : v ∈ Lx G Sx A := by
  obtain ⟨a, haA, hu1, ha1, hr⟩ := (mem_Lx G Sx A u).1 hu
  rw [mem_Lx]
  have hv1 : v ∈ (Finset.univ \ Sx : VSet n) := by simp [hv]
  refine ⟨a, haA, hv1, ha1, ?_⟩
  have : (G.induce ((Finset.univ \ Sx : VSet n) : Set (Fin n))).Adj ⟨v, hv1⟩ ⟨u, hu1⟩ := hadj.symm
  exact this.reachable.trans hr

theorem N_Lx_sub (G : SimpleGraph (Fin n)) (Sx A : VSet n) :
    HypRecov.nbhd G (Lx G Sx A) ⊆ Sx := by
  intro v hv
  rw [mem_nbhd] at hv
  obtain ⟨hvL, u, hu, hadj⟩ := hv
  by_contra hvS
  exact hvL (Lx_closed G Sx A hu hadj hvS)

theorem A_sub_Lx (G : SimpleGraph (Fin n)) (Sx A : VSet n) (hA : Disjoint A Sx) :
    A ⊆ Lx G Sx A := by
  intro a ha
  rw [mem_Lx]
  have : a ∈ (Finset.univ \ Sx : VSet n) := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact fun h => Finset.disjoint_left.1 hA ha h
  exact ⟨a, ha, this, this, SimpleGraph.Reachable.refl _⟩

theorem Lx_disj_R (G : SimpleGraph (Fin n)) {X Y : VSet n} {cx : Cut n} (hcx : IsXYCut G X Y cx) :
    Disjoint (Lx G cx.S X) cx.R := by
  obtain ⟨_, _, _, ⟨h1, h2, h3, h4, h5⟩, hXL, hYR⟩ := hcx
  rw [Finset.disjoint_left]
  intro v hv hvR
  obtain ⟨a, haA, hu, ha, hr⟩ := (mem_Lx G cx.S X v).1 hv
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  have : ∀ z : ((Finset.univ \ cx.S : VSet n) : Set (Fin n)),
      Relation.ReflTransGen (G.induce ((Finset.univ \ cx.S : VSet n) : Set (Fin n))).Adj ⟨v, hu⟩ z →
      z.1 ∈ cx.R := by
    intro z hz
    induction hz with
    | refl => exact hvR
    | @tail b c _ hbc ih =>
      have hadj : G.Adj b.1 c.1 := hbc
      have hcS : c.1 ∉ cx.S := by simpa using c.2
      have hall : c.1 ∈ cx.L ∪ cx.S ∪ cx.R := by rw [h4]; exact Finset.mem_univ _
      rcases Finset.mem_union.1 hall with h | h
      · rcases Finset.mem_union.1 h with h | h
        · exact absurd (h5 c.1 h b.1 ih hadj.symm) (fun x => x)
        · exact absurd h hcS
      · exact h
  have := this ⟨a, ha⟩ hr
  exact Finset.disjoint_left.1 h2 (hXL haA) this

theorem S_sub_N_Lx (G : SimpleGraph (Fin n)) (w : Fin n → ℝ) (hw : Positive w) {X Y : VSet n}
    {cx : Cut n} (hcx : IsMinCut G w X Y cx) : cx.S ⊆ HypRecov.nbhd G (Lx G cx.S X) := by
  intro s hs
  by_contra hsN
  obtain ⟨hX, hY, hXY, ⟨h1, h2, h3, h4, h5⟩, hXL, hYR⟩ := hcx.1
  have hXsub : X ⊆ Lx G cx.S X := A_sub_Lx G cx.S X (by
    rw [Finset.disjoint_left]
    intro a ha has
    exact Finset.disjoint_left.1 h1 (hXL ha) has)
  have hLS := Lx_disj_S G cx.S X
  let d : Cut n := ⟨Lx G cx.S X, cx.S.erase s, Finset.univ \ (Lx G cx.S X ∪ cx.S.erase s)⟩
  have hd : IsXYCut G X Y d := by
    refine ⟨hX, hY, hXY, ⟨?_, ?_, ?_, ?_, ?_⟩, hXsub, ?_⟩
    · simp only [d, Finset.disjoint_left]
      intro v hv hv'
      exact Finset.disjoint_left.1 hLS hv (Finset.mem_of_mem_erase hv')
    · simp only [d, Finset.disjoint_left]
      intro v hv hv'
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and, not_or] at hv'
      exact hv'.1 hv
    · simp only [d, Finset.disjoint_left]
      intro v hv hv'
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and, not_or] at hv'
      exact hv'.2 hv
    · ext v; simp only [d]; simp
    · intro u hu v hv hadj
      simp only [d, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and, not_or] at hv
      by_cases hvS : v ∈ cx.S
      · have : v = s := by
          by_contra hne
          exact hv.2 (Finset.mem_erase.2 ⟨hne, hvS⟩)
        subst this
        exact hsN ((mem_nbhd G _ v).2 ⟨hv.1, u, hu, hadj⟩)
      · exact hv.1 (Lx_closed G cx.S X hu hadj hvS)
    · intro y hy
      simp only [d, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and, not_or]
      refine ⟨fun hyL => Finset.disjoint_left.1 (Lx_disj_R G hcx.1) hyL (hYR hy), fun hyS => ?_⟩
      exact Finset.disjoint_left.1 h3 (Finset.mem_of_mem_erase hyS) (hYR hy)
  have h6 := hcx.2 d hd
  have h7 := weight_erase_lt w hw cx.S s hs
  simp only [d] at h6
  linarith

theorem Lx_minShore (G : SimpleGraph (Fin n)) (w : Fin n → ℝ) (hw : Positive w) {X Y : VSet n}
    {cx : Cut n} (hcx : IsMinCut G w X Y cx) : IsMinShore G w X Y (Lx G cx.S X) := by
  obtain ⟨hX, hY, hXY, ⟨h1, h2, h3, h4, h5⟩, hXL, hYR⟩ := hcx.1
  rw [minShore_iff G w hw hX hY hXY]
  have hXsub : X ⊆ Lx G cx.S X := A_sub_Lx G cx.S X (by
    rw [Finset.disjoint_left]
    intro a ha has
    exact Finset.disjoint_left.1 h1 (hXL ha) has)
  refine ⟨⟨hXsub, ?_⟩, fun L' hL' => ?_⟩
  · rw [Finset.disjoint_left]
    intro v hv hvY
    rcases Finset.mem_union.1 hv with h | h
    · exact Finset.disjoint_left.1 (Lx_disj_R G hcx.1) h (hYR hvY)
    · have := N_Lx_sub G cx.S X h
      exact Finset.disjoint_left.1 h3 this (hYR hvY)
  · have := hcx.2 _ (cutOf_isXY G hX hY hXY hL')
    exact (weight_mono w hw (N_Lx_sub G cx.S X)).trans this

end MaxIsoVertexCuts.Shredders.Dev.Out2
end
end

section
set_option autoImplicit false
open Classical
open scoped BigOperators
noncomputable section

namespace MaxIsoVertexCuts.Shredders.Dev.Comp

variable {n : ℕ}

theorem exists_comp (G : SimpleGraph (Fin n)) (S : VSet n) (v : Fin n) (hv : v ∉ S) :
    ∃ D, HypRecov.IsCompOf G S D ∧ v ∈ D := by
  let D : VSet n := Finset.univ.filter fun y => ∃ hy : y ∉ S,
    (G.induce ((Finset.univ \ S : VSet n) : Set (Fin n))).Reachable
      ⟨v, by simpa using hv⟩ ⟨y, by simpa using hy⟩
  have hvD : v ∈ D := by
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hv, SimpleGraph.Reachable.refl _⟩
  refine ⟨D, ⟨?_, ?_, ?_⟩, hvD⟩
  · rw [Finset.disjoint_left]
    intro y hy hyS
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact hy.1 hyS
  · -- connected
    haveI : Nonempty (D : Set (Fin n)) := ⟨⟨v, hvD⟩⟩
    have key : ∀ y (hy : y ∈ D), (G.induce (D : Set (Fin n))).Reachable ⟨v, hvD⟩ ⟨y, hy⟩ := by
      intro y hy
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      obtain ⟨hyS, hr⟩ := hy
      rw [SimpleGraph.reachable_iff_reflTransGen] at hr
      have : ∀ z : ((Finset.univ \ S : VSet n) : Set (Fin n)),
          Relation.ReflTransGen (G.induce ((Finset.univ \ S : VSet n) : Set (Fin n))).Adj
            ⟨v, by simpa using hv⟩ z →
          ∃ hz : z.1 ∈ D, (G.induce (D : Set (Fin n))).Reachable ⟨v, hvD⟩ ⟨z.1, hz⟩ := by
        intro z hz
        induction hz with
        | refl => exact ⟨hvD, SimpleGraph.Reachable.refl _⟩
        | @tail b c hbs hbc ih =>
          obtain ⟨hb, hrb⟩ := ih
          have hc : c.1 ∈ D := by
            simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨by simpa using c.2, ?_⟩
            rw [SimpleGraph.reachable_iff_reflTransGen]
            exact Relation.ReflTransGen.tail hbs hbc
          refine ⟨hc, hrb.trans ?_⟩
          exact SimpleGraph.Adj.reachable (show (G.induce (D : Set (Fin n))).Adj ⟨b.1, hb⟩ ⟨c.1, hc⟩ from hbc)
      exact (this ⟨y, by simpa using hyS⟩ hr).2
    exact ⟨fun a b => (key a.1 a.2).symm.trans (key b.1 b.2)⟩
  · intro u hu x hadj
    by_cases hxS : x ∈ S
    · exact Or.inr hxS
    · left
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      obtain ⟨huS, hr⟩ := hu
      refine ⟨hxS, hr.trans (SimpleGraph.Adj.reachable ?_)⟩
      exact (show G.Adj u x from hadj)

end MaxIsoVertexCuts.Shredders.Dev.Comp
end
end

section
set_option autoImplicit false
open Classical
open scoped BigOperators
noncomputable section

namespace MaxIsoVertexCuts.Shredders.Dev.Out3

open Dev.Shore Dev.Out1 Dev.Out2

variable {n : ℕ}

theorem union_shore (G : SimpleGraph (Fin n)) (w : Fin n → ℝ)
    (hw : Positive w) (T A B LA LB : VSet n)
    (hA : A.Nonempty) (hAB : A ⊆ B) (hBT : B ⊂ T)
    (hLA : IsMinShore G w A (T \ A) LA) (hLB : IsMinShore G w B (T \ B) LB) :
    IsMinShore G w B (T \ B) (LA ∪ LB) := by
  have hBne : B.Nonempty := hA.mono hAB
  have hATne : (T \ A).Nonempty := Finset.sdiff_nonempty.2 (lt_of_le_of_lt hAB hBT).2
  have hBTne : (T \ B).Nonempty := Finset.sdiff_nonempty.2 hBT.2
  have hdA : Disjoint A (T \ A) := Finset.disjoint_sdiff
  have hdB : Disjoint B (T \ B) := Finset.disjoint_sdiff
  rw [minShore_iff G w hw hA hATne hdA] at hLA
  rw [minShore_iff G w hw hBne hBTne hdB] at hLB ⊢
  obtain ⟨⟨hA1, hA2⟩, hAmin⟩ := hLA
  obtain ⟨⟨hB1, hB2⟩, hBmin⟩ := hLB
  have hsub : T \ B ⊆ T \ A := Finset.sdiff_subset_sdiff (le_refl _) hAB
  have F1 : Feas G A (T \ A) (LA ∩ LB) :=
    ⟨Finset.subset_inter hA1 (hAB.trans hB1),
      Finset.disjoint_of_subset_left (cN_mono G Finset.inter_subset_left) hA2⟩
  have F2 : Feas G B (T \ B) (LA ∪ LB) :=
    ⟨hB1.trans Finset.subset_union_right,
      Finset.disjoint_of_subset_left (cN_union G LA LB) (Finset.disjoint_union_left.2
        ⟨Finset.disjoint_of_subset_right hsub hA2, hB2⟩)⟩
  have hP := (proposition_3_3 G w hw LA LB).1
  have h1 := hAmin _ F1
  have h2 := hBmin _ F2
  unfold boundaryWeight at hP
  refine ⟨F2, fun L' hL' => ?_⟩
  have := hBmin L' hL'
  linarith


theorem main39 (G : SimpleGraph (Fin n)) (w : Fin n → ℝ) (hw : Positive w) (T A A' S : VSet n)
    (hA : A.Nonempty) (hAT : A ⊂ T) (hA' : A'.Nonempty) (hsub : A' ⊆ A)
    (hS : IsMinSeparator G w A' (T \ A') S) : Disjoint S (outsiders G w T A) := by
  rw [Finset.disjoint_left]
  intro x hxS hxout
  simp only [outsiders, Finset.mem_filter, Finset.mem_univ, true_and] at hxout
  obtain ⟨Sx, ⟨hSx, _⟩, hxSx, hreach⟩ := hxout
  obtain ⟨cx, hcx, rfl⟩ := hSx
  obtain ⟨c', hc', rfl⟩ := hS
  have hATne : (T \ A).Nonempty := Finset.sdiff_nonempty.2 hAT.2
  have hdA : Disjoint A (T \ A) := Finset.disjoint_sdiff
  obtain ⟨hX0, hY0, hXY0, ⟨g1, g2, g3, g4, g5⟩, hXL, hYR⟩ := hcx.1
  have hTS : ∀ t ∈ T, t ∉ cx.S := by
    intro t ht hts
    by_cases htA : t ∈ A
    · exact Finset.disjoint_left.1 g1 (hXL htA) hts
    · exact Finset.disjoint_left.1 g3 hts (hYR (Finset.mem_sdiff.2 ⟨ht, htA⟩))
  -- the component of x
  obtain ⟨C, hC, hxC⟩ := Dev.Comp.exists_comp G cx.S x hxSx
  have hCT : ∀ t ∈ C, t ∉ T := by
    intro t htC htT
    apply hreach t htT
    have hx1 : x ∈ (Finset.univ \ cx.S : VSet n) := by simpa using hxSx
    have ht1 : t ∈ (Finset.univ \ cx.S : VSet n) := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact fun h => Finset.disjoint_left.1 hC.1 htC h
    refine ⟨hx1, ht1, ?_⟩
    have hr : (G.induce (C : Set (Fin n))).Reachable ⟨x, hxC⟩ ⟨t, htC⟩ :=
      hC.2.1.preconnected _ _
    let φ : G.induce (C : Set (Fin n)) →g G.induce ((Finset.univ \ cx.S : VSet n) : Set (Fin n)) :=
      ⟨fun v => ⟨v.1, by
        simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and]
        exact fun h => Finset.disjoint_left.1 hC.1 v.2 h⟩, fun hadj => hadj⟩
    exact hr.map φ
  have hNC : HypRecov.nbhd G C ⊆ cx.S := by
    intro v hv
    rw [mem_nbhd] at hv
    obtain ⟨hvC, u, hu, hadj⟩ := hv
    rcases hC.2.2 u hu v hadj with h | h
    · exact absurd h hvC
    · exact h
  -- the shore M
  have hL' : IsMinShore G w A' (T \ A') c'.L := ⟨c', hc', rfl⟩
  have hLx := Lx_minShore G w hw hcx
  have hM := union_shore G w hw T A' A c'.L (Lx G cx.S A) hA' hsub hAT hL' hLx
  obtain ⟨cM, hcM, hcML⟩ := hM
  obtain ⟨m0, m1, m2, ⟨m3, m4, m5, m6, m7⟩, mXL, mYR⟩ := hcM.1
  have hxN : x ∈ HypRecov.nbhd G c'.L := by
    rw [← sep_eq_nbhd hw hc']; exact hxS
  have hxcM : x ∈ cM.S := by
    apply nbhd_sub_sep hcM.1.2.2.2.1
    rw [mem_nbhd] at hxN ⊢
    obtain ⟨hxL, u, hu, hadj⟩ := hxN
    refine ⟨?_, u, ?_, hadj⟩
    · rw [hcML]
      intro hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hxL h
      · obtain ⟨a, haA, hr⟩ := (mem_Lx G cx.S A x).1 h
        exact hreach a (hAT.1 haA) hr
    · rw [hcML]; exact Finset.mem_union_left _ hu
  have hSxR : ∀ s ∈ cx.S, s ∉ cM.R := by
    intro s hs hsR
    have hsN := S_sub_N_Lx G w hw hcx hs
    rw [mem_nbhd] at hsN
    obtain ⟨_, u, hu, hadj⟩ := hsN
    have : u ∈ cM.L := by rw [hcML]; exact Finset.mem_union_right _ hu
    exact m7 u this s hsR hadj
  let R1 : VSet n := cM.R \ closedNbhd G C
  have hXR : Disjoint (closedNbhd G R1) A := by
    rw [Finset.disjoint_left]
    intro v hv haA
    rcases (mem_cN G R1 v).1 hv with h | ⟨u, hu, hadj⟩
    · exact Finset.disjoint_left.1 m4 (mXL haA) (Finset.mem_sdiff.1 h).1
    · exact m7 v (mXL haA) u (Finset.mem_sdiff.1 hu).1 hadj.symm
  have hYR' : T \ A ⊆ R1 := by
    intro t ht
    rw [Finset.mem_sdiff] at ht ⊢
    refine ⟨mYR (Finset.mem_sdiff.2 ht), fun hc => ?_⟩
    rcases (mem_cN G C t).1 hc with h | ⟨u, hu, hadj⟩
    · exact hCT t h ht.1
    · by_cases htC : t ∈ C
      · exact hCT t htC ht.1
      · exact hTS t ht.1 (hNC ((mem_nbhd G C t).2 ⟨htC, u, hu, hadj⟩))
  have hd := cutR_isXY G hA hATne hdA hYR' hXR
  have h1 := hcM.2 _ hd
  have h2 : HypRecov.nbhd G R1 ⊆ cM.S \ C := by
    intro v hv
    rw [mem_nbhd] at hv
    obtain ⟨hvR1, u, hu, hadj⟩ := hv
    have huR := (Finset.mem_sdiff.1 hu)
    have huC : u ∉ closedNbhd G C := huR.2
    have hvC : v ∉ C := by
      intro hvC
      apply huC
      rw [mem_cN]
      exact Or.inr ⟨v, hvC, hadj.symm⟩
    rw [Finset.mem_sdiff]
    refine ⟨?_, hvC⟩
    by_cases hvR : v ∈ cM.R
    · exfalso
      apply hvR1
      rw [Finset.mem_sdiff]
      refine ⟨hvR, fun hc => ?_⟩
      rcases (mem_cN G C v).1 hc with h | ⟨y, hy, hadj'⟩
      · exact hvC h
      · exact hSxR v (hNC ((mem_nbhd G C v).2 ⟨hvC, y, hy, hadj'⟩)) hvR
    · have hall : v ∈ cM.L ∪ cM.S ∪ cM.R := by rw [m6]; exact Finset.mem_univ _
      rcases Finset.mem_union.1 hall with h | h
      · rcases Finset.mem_union.1 h with h | h
        · exact absurd (m7 v h u huR.1 hadj.symm) (fun x => x)
        · exact h
      · exact absurd h hvR
  have h3 : weight w (cM.S \ C) ≤ weight w (cM.S.erase x) := by
    apply weight_mono w hw
    intro v hv
    rw [Finset.mem_sdiff] at hv
    rw [Finset.mem_erase]
    exact ⟨fun e => hv.2 (e ▸ hxC), hv.1⟩
  have h4 := weight_erase_lt w hw cM.S x hxcM
  have h5 := weight_mono w hw h2
  simp only [cutR] at h1
  linarith


end MaxIsoVertexCuts.Shredders.Dev.Out3

namespace MaxIsoVertexCuts.Shredders

theorem chk_lemma_3_9 {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → ℝ)
    (hw : Positive w) (T A A' S : VSet n) (hA : A.Nonempty) (hAT : A ⊂ T)
    (hA' : A'.Nonempty) (hsub : A' ⊆ A ∨ A' ⊆ T \ A)
    (hS : IsMinSeparator G w A' (T \ A') S) : Disjoint S (outsiders G w T A) := by
  rcases hsub with h | h
  · exact Dev.Out3.main39 G w hw T A A' S hA hAT hA' h hS
  · have hne : (T \ A).Nonempty := Finset.sdiff_nonempty.2 hAT.2
    have hlt : T \ A ⊂ T := by
      refine ⟨Finset.sdiff_subset, fun hT => ?_⟩
      obtain ⟨a, ha⟩ := hA
      exact (Finset.mem_sdiff.1 (hT (hAT.1 ha))).2 ha
    rw [Dev.Out1.outsiders_swap G w T A hAT.1]
    exact Dev.Out3.main39 G w hw T (T \ A) A' S hne hlt hA' h hS

end MaxIsoVertexCuts.Shredders
end
end

theorem solution : type_of% @MaxIsoVertexCuts.Shredders.chk_lemma_3_9 := @MaxIsoVertexCuts.Shredders.chk_lemma_3_9
