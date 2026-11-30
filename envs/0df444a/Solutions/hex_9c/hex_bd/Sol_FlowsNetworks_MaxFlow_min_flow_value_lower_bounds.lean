-- Prove2me | solution 1 for FlowsNetworks.MaxFlow.min_flow_value_lower_bounds
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-21T12:33:33.169323+00:00
-- url     : https://prove2.me/submissions/abeeb14b-a2dc-4420-b9c0-c9226374afc0

import Mathlib
import Definitions.hex_93.hex_0f.Def_FlowsNetworks_MaxFlow_Network
open FlowsNetworks.MaxFlow


def g69e_AugStep {N : Type} [Fintype N] [DecidableEq N] (G : Network N) (f : N → N → ℝ) (x y : N) : Prop :=
  ((x, y) ∈ G.arcs ∧ f x y < G.cap x y) ∨ ((y, x) ∈ G.arcs ∧ 0 < f y x)

noncomputable def g69e_sourceSet {N : Type} [Fintype N] [DecidableEq N] (G : Network N) (f : N → N → ℝ) (s : N) : Finset N := by
  classical
  exact Finset.univ.filter (fun x => ∀ Z : Finset N, s ∈ Z →
    (∀ u w, u ∈ Z → g69e_AugStep G f u w → w ∈ Z) → x ∈ Z)

section g69e
variable {N : Type} [Fintype N] [DecidableEq N]
set_option linter.unusedSectionVars false

def g69e_Res (G : Network N) (f : N → N → ℝ) (ε : ℝ) (u w : N) : Prop :=
  ((u, w) ∈ G.arcs ∧ f u w + ε ≤ G.cap u w) ∨ ((w, u) ∈ G.arcs ∧ ε ≤ f w u)

def g69e_Step (R : N → N → Prop) (a b : N × List N) : Prop :=
  R a.1 b.1 ∧ b.1 ∉ a.2 ∧ b.2 = b.1 :: a.2

def g69e_e (a b : N) : N → N → ℝ := fun u w => if u = a ∧ w = b then 1 else 0

theorem g69e_netFlowOut_add (G : Network N) (f g : N → N → ℝ) (z : N) :
    netFlowOut G (f + g) z = netFlowOut G f z + netFlowOut G g z := by
  unfold netFlowOut; simp only [Pi.add_apply, Finset.sum_add_distrib]; ring

theorem g69e_netFlowOut_smul (G : Network N) (f : N → N → ℝ) (c : ℝ) (z : N) :
    netFlowOut G (c • f) z = c * netFlowOut G f z := by
  unfold netFlowOut; simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

theorem g69e_netFlowOut_e (G : Network N) (a b : N) (hab : (a, b) ∈ G.arcs) (z : N) :
    netFlowOut G (g69e_e a b) z = (if z = a then 1 else 0) - (if z = b then 1 else 0) := by
  unfold netFlowOut g69e_e
  have key : ∀ (q : N × N → N), (∑ p ∈ G.arcs.filter (fun p => q p = z),
      (if p.1 = a ∧ p.2 = b then (1:ℝ) else 0)) = if z = q (a, b) then 1 else 0 := by
    intro q
    rw [Finset.sum_filter]
    have : ∀ p ∈ G.arcs, (if q p = z then (if p.1 = a ∧ p.2 = b then (1:ℝ) else 0) else 0)
        = if p = (a, b) then (if z = q (a, b) then 1 else 0) else 0 := by
      intro p _
      by_cases h : p = (a, b)
      · subst h; simp [eq_comm]
      · have : ¬ (p.1 = a ∧ p.2 = b) := fun ⟨h1, h2⟩ => h (Prod.ext h1 h2)
        simp [h, this]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' G.arcs (a, b), if_pos hab]
  rw [key (fun p => p.1), key (fun p => p.2)]

theorem g69e_step_mem {R : N → N → Prop} {s : N} {x : N} {l : List N}
    (h : Relation.ReflTransGen (g69e_Step R) (s, [s]) (x, l)) : x ∈ l ∧ s ∈ l := by
  generalize hb : (x, l) = b at h
  induction h generalizing x l with
  | refl => cases hb; simp
  | tail _ hst ih =>
    rename_i b c
    obtain ⟨b1, b2⟩ := b
    obtain ⟨_, _, h3⟩ := hst
    cases hb
    simp only at h3
    subst h3
    exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ (ih rfl).2⟩

theorem g69e_step_prefix {R : N → N → Prop} {s : N} {x : N} {l : List N}
    (h : Relation.ReflTransGen (g69e_Step R) (s, [s]) (x, l)) :
    ∀ z ∈ l, ∃ l', Relation.ReflTransGen (g69e_Step R) (s, [s]) (z, l') := by
  generalize hb : (x, l) = b at h
  induction h generalizing x l with
  | refl => cases hb; intro z hz; simp at hz; subst hz; exact ⟨_, Relation.ReflTransGen.refl⟩
  | tail h1 hst ih =>
    rename_i b c
    obtain ⟨b1, b2⟩ := b
    obtain ⟨_, _, h3⟩ := hst
    cases hb
    simp only at h3
    subst h3
    intro z hz
    rcases List.mem_cons.1 hz with hz | hz
    · subst hz; exact ⟨_, h1.tail ⟨by assumption, by assumption, rfl⟩⟩
    · exact ih rfl z hz

theorem g69e_simple {R : N → N → Prop} {s x : N} (h : Relation.ReflTransGen R s x) :
    ∃ l, Relation.ReflTransGen (g69e_Step R) (s, [s]) (x, l) := by
  induction h with
  | refl => exact ⟨_, Relation.ReflTransGen.refl⟩
  | @tail y x _ hyx ih =>
    obtain ⟨l, hl⟩ := ih
    by_cases hx : x ∈ l
    · exact g69e_step_prefix hl x hx
    · exact ⟨x :: l, hl.tail ⟨hyx, hx, rfl⟩⟩

/-- augmentation along a simple residual path -/
theorem g69e_augment (G : Network N) (f : N → N → ℝ) (s : N)
    (hnn : ∀ p ∈ G.arcs, 0 ≤ f p.1 p.2) (hcap : ∀ p ∈ G.arcs, f p.1 p.2 ≤ G.cap p.1 p.2)
    (ε : ℝ) (hε : 0 < ε) {x : N} {l : List N}
    (h : Relation.ReflTransGen (g69e_Step (g69e_Res G f ε)) (s, [s]) (x, l)) :
    ∃ g : N → N → ℝ, (∀ a b, g a b ≠ 0 → a ∈ l ∧ b ∈ l) ∧
      (∀ a b, (a, b) ∉ G.arcs → g a b = 0) ∧
      (∀ p ∈ G.arcs, 0 ≤ f p.1 p.2 + g p.1 p.2 ∧ f p.1 p.2 + g p.1 p.2 ≤ G.cap p.1 p.2) ∧
      (∀ z, netFlowOut G g z = (if z = s then ε else 0) - (if z = x then ε else 0)) ∧
      (∀ a b, ∃ k : ℤ, g a b = k * ε) := by
  generalize hb : (x, l) = b at h
  induction h generalizing x l with
  | refl =>
    cases hb
    refine ⟨0, by simp, by simp, fun p hp => by simpa using ⟨hnn p hp, hcap p hp⟩, ?_, ?_⟩
    · intro z; unfold netFlowOut; simp
    · intro a b; exact ⟨0, by simp⟩
  | tail h1 hst ih =>
    rename_i b c
    obtain ⟨y, l0⟩ := b
    obtain ⟨hR, hx, h3⟩ := hst
    cases hb
    simp only at h3 hR hx
    subst h3
    obtain ⟨g, hgl, hgs, hgf, hgn, hgk⟩ := ih rfl
    have hyl : y ∈ l0 := (g69e_step_mem h1).1
    have hxy : x ≠ y := fun e => hx (e ▸ hyl)
    rcases hR with ⟨harc, hres⟩ | ⟨harc, hres⟩
    · refine ⟨g + ε • g69e_e y x, ?_, ?_, ?_, ?_, ?_⟩
      · intro a b hab
        by_cases he : a = y ∧ b = x
        · obtain ⟨rfl, rfl⟩ := he; simp [hyl]
        · have : g a b ≠ 0 := by simpa [g69e_e, he] using hab
          have := hgl a b this
          exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩
      · intro a b hab
        have : ¬ (a = y ∧ b = x) := by rintro ⟨rfl, rfl⟩; exact hab harc
        simp [g69e_e, this, hgs a b hab]
      · intro p hp
        obtain ⟨p1, p2⟩ := p
        by_cases he : p1 = y ∧ p2 = x
        · obtain ⟨rfl, rfl⟩ := he
          have hg0 : g p1 p2 = 0 := by
            by_contra hne; exact hx (hgl _ _ hne).2
          have hfp := hnn _ hp
          simp only [Pi.add_apply, Pi.smul_apply, g69e_e, and_self, if_true, smul_eq_mul,
            mul_one, hg0] at hfp ⊢
          constructor <;> linarith
        · simpa [g69e_e, he] using hgf _ hp
      · intro z
        rw [g69e_netFlowOut_add, g69e_netFlowOut_smul, g69e_netFlowOut_e G y x harc, hgn]
        clear ih h1 hgf hgk hgl hgs hgn
        by_cases hzs : z = s <;> by_cases hzy : z = y <;> by_cases hzx : z = x <;>
          simp_all
      · intro a b
        obtain ⟨k, hk⟩ := hgk a b
        by_cases he : a = y ∧ b = x
        · refine ⟨k + 1, ?_⟩
          have hk' := hk
          rw [he.1, he.2] at hk' ⊢
          simp only [Pi.add_apply, Pi.smul_apply, g69e_e, and_self, if_true,
            smul_eq_mul, mul_one, hk']
          push_cast; ring
        · exact ⟨k, by simp [g69e_e, he, hk]⟩
    · refine ⟨g - ε • g69e_e x y, ?_, ?_, ?_, ?_, ?_⟩
      · intro a b hab
        by_cases he : a = x ∧ b = y
        · obtain ⟨rfl, rfl⟩ := he; simp [hyl]
        · have : g a b ≠ 0 := by simpa [g69e_e, he] using hab
          have := hgl a b this
          exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩
      · intro a b hab
        have : ¬ (a = x ∧ b = y) := by rintro ⟨rfl, rfl⟩; exact hab harc
        simp [g69e_e, this, hgs a b hab]
      · intro p hp
        obtain ⟨p1, p2⟩ := p
        by_cases he : p1 = x ∧ p2 = y
        · obtain ⟨rfl, rfl⟩ := he
          have hg0 : g p1 p2 = 0 := by
            by_contra hne; exact hx (hgl _ _ hne).1
          have hfp := hcap _ hp
          simp only [Pi.sub_apply, Pi.smul_apply, g69e_e, and_self, if_true, smul_eq_mul,
            mul_one, hg0] at hfp ⊢
          constructor <;> linarith
        · simpa [g69e_e, he] using hgf _ hp
      · intro z
        rw [sub_eq_add_neg, g69e_netFlowOut_add, ← neg_smul, g69e_netFlowOut_smul,
          g69e_netFlowOut_e G x y harc, hgn]
        clear ih h1 hgf hgk hgl hgs hgn
        by_cases hzs : z = s <;> by_cases hzy : z = y <;> by_cases hzx : z = x <;>
          simp_all
      · intro a b
        obtain ⟨k, hk⟩ := hgk a b
        by_cases he : a = x ∧ b = y
        · refine ⟨k - 1, ?_⟩
          have hk' := hk
          rw [he.1, he.2] at hk' ⊢
          simp only [Pi.sub_apply, Pi.smul_apply, g69e_e, and_self, if_true,
            smul_eq_mul, mul_one, hk']
          push_cast; ring
        · exact ⟨k, by simp [g69e_e, he, hk]⟩

theorem g69e_arcSum_eq {N : Type} [Fintype N] [DecidableEq N] (G : Network N) (g : N → N → ℝ)
    (X Y : Finset N) :
    arcSum G g X Y = ∑ p ∈ G.arcs, if p.1 ∈ X ∧ p.2 ∈ Y then g p.1 p.2 else 0 := by
  unfold arcSum arcsBetween; rw [Finset.sum_filter]

theorem g69e_cut_submod {N : Type} [Fintype N] [DecidableEq N] (G : Network N) (X Y : Finset N) :
    cutCapacity G (X ∪ Y) + cutCapacity G (X ∩ Y) ≤ cutCapacity G X + cutCapacity G Y := by
  unfold cutCapacity
  simp only [g69e_arcSum_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have h := G.cap_nonneg p hp
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
  by_cases a1 : p.1 ∈ X <;> by_cases a2 : p.1 ∈ Y <;> by_cases b1 : p.2 ∈ X <;> by_cases b2 : p.2 ∈ Y <;>
    simp [a1, a2, b1, b2, h]

theorem g69e_sum_netFlowOut {N : Type} [Fintype N] [DecidableEq N] (G : Network N) (f : N → N → ℝ)
    (X : Finset N) :
    ∑ x ∈ X, netFlowOut G f x = arcSum G f X Xᶜ - arcSum G f Xᶜ X := by
  have key : ∀ (q : N × N → N), ∑ x ∈ X, ∑ p ∈ G.arcs.filter (fun p => q p = x), f p.1 p.2
      = ∑ p ∈ G.arcs, if q p ∈ X then f p.1 p.2 else 0 := by
    intro q
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_ite_eq]
  unfold netFlowOut
  rw [Finset.sum_sub_distrib, key (fun p => p.1), key (fun p => p.2), g69e_arcSum_eq, g69e_arcSum_eq,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Finset.mem_compl]
  by_cases a : p.1 ∈ X <;> by_cases b : p.2 ∈ X <;> simp [a, b]


theorem g69e_flow41 {N : Type} [Fintype N] [DecidableEq N]
    (G : Network N) (s t : N) (f : N → N → ℝ) (v : ℝ) (hf : IsFlow G s t f v)
    (X : Finset N) (hs : s ∈ X) (ht : t ∉ X) :
    v = arcSum G f X Xᶜ - arcSum G f Xᶜ X ∧
      arcSum G f X Xᶜ - arcSum G f Xᶜ X ≤ cutCapacity G X := by
  obtain ⟨hsupp, hnn, hcap, h1, h2, h3⟩ := hf
  constructor
  · rw [← g69e_sum_netFlowOut, ← Finset.add_sum_erase X _ hs, h1, Finset.sum_eq_zero]
    · ring
    intro x hx
    exact h3 x (Finset.ne_of_mem_erase hx) (fun h => ht (h ▸ Finset.mem_of_mem_erase hx))
  · have e1 : arcSum G f X Xᶜ ≤ cutCapacity G X := Finset.sum_le_sum fun p hp =>
      hcap p (Finset.mem_filter.1 hp).1
    have e2 : 0 ≤ arcSum G f Xᶜ X := Finset.sum_nonneg fun p hp => hnn p (Finset.mem_filter.1 hp).1
    linarith

theorem g69e_sourceSet_s (G : Network N) (f : N → N → ℝ) (s : N) : s ∈ g69e_sourceSet G f s := by
  unfold g69e_sourceSet; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro Z hs _; exact hs

theorem g69e_sourceSet_closed (G : Network N) (f : N → N → ℝ) (s : N) {x y : N}
    (hx : x ∈ g69e_sourceSet G f s) (hxy : g69e_AugStep G f x y) : y ∈ g69e_sourceSet G f s := by
  unfold g69e_sourceSet at *; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
  intro Z hs hZ; exact hZ x y (hx Z hs hZ) hxy

theorem g69e_sourceSet_min (G : Network N) (f : N → N → ℝ) (s : N) (Z : Finset N) (hs : s ∈ Z)
    (hZ : ∀ u w, u ∈ Z → g69e_AugStep G f u w → w ∈ Z) : g69e_sourceSet G f s ⊆ Z := by
  intro x hx; unfold g69e_sourceSet at hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact hx Z hs hZ

theorem g69e_sourceSet_reach (G : Network N) (f : N → N → ℝ) (s : N) {x : N}
    (hx : x ∈ g69e_sourceSet G f s) : Relation.ReflTransGen (g69e_AugStep G f) s x := by
  classical
  have := g69e_sourceSet_min G f s (Finset.univ.filter (fun y => Relation.ReflTransGen (g69e_AugStep G f) s y))
    (by simpa using Relation.ReflTransGen.refl) (by
      intro u w hu huw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hu.tail huw)
  simpa using this hx

theorem g69e_res_mono (G : Network N) (f : N → N → ℝ) {ε ε' : ℝ} (h : ε' ≤ ε) {u w : N}
    (hr : g69e_Res G f ε u w) : g69e_Res G f ε' u w := by
  rcases hr with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨a, by linarith⟩
  · exact Or.inr ⟨a, by linarith⟩

theorem g69e_res_exists (G : Network N) (f : N → N → ℝ) (s : N) {x : N} {l : List N}
    (h : Relation.ReflTransGen (g69e_Step (g69e_AugStep G f)) (s, [s]) (x, l)) :
    ∃ ε > 0, Relation.ReflTransGen (g69e_Step (g69e_Res G f ε)) (s, [s]) (x, l) := by
  generalize hb : (x, l) = b at h
  induction h generalizing x l with
  | refl => cases hb; exact ⟨1, one_pos, Relation.ReflTransGen.refl⟩
  | tail h1 hst ih =>
    rename_i b c
    obtain ⟨y, l0⟩ := b
    obtain ⟨hR, hx, h3⟩ := hst
    cases hb
    simp only at h3 hR hx
    obtain ⟨ε, hε, hrt⟩ := ih rfl
    have : ∃ δ > 0, g69e_Res G f δ y x := by
      rcases hR with ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨G.cap y x - f y x, by linarith, Or.inl ⟨a, by linarith⟩⟩
      · exact ⟨f x y, b, Or.inr ⟨a, le_rfl⟩⟩
    obtain ⟨δ, hδ, hr⟩ := this
    refine ⟨min ε δ, lt_min hε hδ, ?_⟩
    refine Relation.ReflTransGen.tail (Relation.ReflTransGen.mono (fun a b (hab : g69e_Step (g69e_Res G f ε) a b) => (⟨g69e_res_mono G f (min_le_left _ _) hab.1, hab.2⟩ : g69e_Step (g69e_Res G f (min ε δ)) a b)) _ _ hrt) ?_
    refine ⟨g69e_res_mono G f (min_le_right _ _) hr, hx, ?_⟩
    simpa using h3

theorem g69e_res_one (G : Network N) (f : N → N → ℝ)
    (hfi : ∀ p ∈ G.arcs, ∃ n : ℤ, f p.1 p.2 = n) (hci : ∀ p ∈ G.arcs, ∃ n : ℤ, G.cap p.1 p.2 = n)
    {u w : N} (h : g69e_AugStep G f u w) : g69e_Res G f 1 u w := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · obtain ⟨m, hm⟩ := hfi _ a; obtain ⟨n, hn⟩ := hci _ a
    simp only at hm hn
    rw [hm, hn] at b
    have : m < n := by exact_mod_cast b
    have : (m : ℝ) + 1 ≤ n := by exact_mod_cast this
    exact Or.inl ⟨a, by rw [hm, hn]; exact this⟩
  · obtain ⟨m, hm⟩ := hfi _ a
    simp only at hm
    rw [hm] at b
    have : 0 < m := by exact_mod_cast b
    have : (1 : ℝ) ≤ m := by exact_mod_cast this
    exact Or.inr ⟨a, by rw [hm]; exact this⟩

theorem g69e_augment_flow (G : Network N) (s t : N) (hst : s ≠ t) (f : N → N → ℝ) (v : ℝ)
    (hf : IsFlow G s t f v) (ε : ℝ) (hε : 0 < ε) {l : List N}
    (h : Relation.ReflTransGen (g69e_Step (g69e_Res G f ε)) (s, [s]) (t, l)) :
    ∃ g : N → N → ℝ, IsFlow G s t (f + g) (v + ε) ∧ ∀ a b, ∃ k : ℤ, g a b = k * ε := by
  obtain ⟨hsupp, hnn, hcap, h1, h2, h3⟩ := hf
  obtain ⟨g, -, hgs, hgf, hgn, hgk⟩ := g69e_augment G f s hnn hcap ε hε h
  refine ⟨g, ⟨?_, fun p hp => (hgf p hp).1, fun p hp => (hgf p hp).2, ?_, ?_, ?_⟩, hgk⟩
  · intro a b hab; simp [hsupp a b hab, hgs a b hab]
  · rw [g69e_netFlowOut_add, h1, hgn]; simp [hst]
  · rw [g69e_netFlowOut_add, h2, hgn]; simp [Ne.symm hst]; ring
  · intro x hxs hxt; rw [g69e_netFlowOut_add, h3 x hxs hxt, hgn]; simp [hxs, hxt]

theorem g69e_max_not_mem (G : Network N) (s t : N) (hst : s ≠ t) (f : N → N → ℝ) (v : ℝ)
    (hf : IsFlow G s t f v) (hmax : ∀ g w, IsFlow G s t g w → w ≤ v) : t ∉ g69e_sourceSet G f s := by
  intro ht
  obtain ⟨l, hl⟩ := g69e_simple (g69e_sourceSet_reach G f s ht)
  obtain ⟨ε, hε, hl'⟩ := g69e_res_exists G f s hl
  obtain ⟨g, hg, -⟩ := g69e_augment_flow G s t hst f v hf ε hε hl'
  have := hmax _ _ hg
  linarith

theorem g69e_tight (G : Network N) (s t : N) (f : N → N → ℝ) (v : ℝ) (hf : IsFlow G s t f v)
    (Y : Finset N) (hs : s ∈ Y) (ht : t ∉ Y) (hv : cutCapacity G Y ≤ v) :
    (∀ p ∈ arcsBetween G Y Yᶜ, f p.1 p.2 = G.cap p.1 p.2) ∧
      (∀ p ∈ arcsBetween G Yᶜ Y, f p.1 p.2 = 0) := by
  have h41 := (g69e_flow41 G s t f v hf Y hs ht).1
  obtain ⟨hsupp, hnn, hcap, -⟩ := hf
  have e1 : arcSum G f Y Yᶜ ≤ cutCapacity G Y := Finset.sum_le_sum fun p hp =>
      hcap p (Finset.mem_filter.1 hp).1
  have e2 : 0 ≤ arcSum G f Yᶜ Y := Finset.sum_nonneg fun p hp => hnn p (Finset.mem_filter.1 hp).1
  have q1 : ∑ p ∈ arcsBetween G Y Yᶜ, (G.cap p.1 p.2 - f p.1 p.2) = 0 := by
    rw [Finset.sum_sub_distrib]; unfold cutCapacity arcSum at *; linarith
  have q2 : arcSum G f Yᶜ Y = 0 := by linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun p hp => by
    have := hcap p (Finset.mem_filter.1 hp).1; linarith)] at q1
  unfold arcSum at q2
  have q3 := (Finset.sum_eq_zero_iff_of_nonneg (fun p hp => hnn p (Finset.mem_filter.1 hp).1)).1 q2
  exact ⟨fun p hp => by linarith [q1 p hp], q3⟩

theorem g69e_cut_eq (G : Network N) (s t : N) (f : N → N → ℝ) (v : ℝ) (hf : IsFlow G s t f v)
    (X : Finset N) (hs : s ∈ X) (ht : t ∉ X) (hX : ∀ u w, u ∈ X → g69e_AugStep G f u w → w ∈ X) :
    v = cutCapacity G X := by
  rw [(g69e_flow41 G s t f v hf X hs ht).1]
  obtain ⟨hsupp, hnn, hcap, -⟩ := hf
  have a1 : arcSum G f X Xᶜ = cutCapacity G X := by
    unfold cutCapacity arcSum
    apply Finset.sum_congr rfl
    intro p hp
    simp only [arcsBetween, Finset.mem_filter, Finset.mem_compl] at hp
    by_contra hne
    have : f p.1 p.2 < G.cap p.1 p.2 := lt_of_le_of_ne (hcap p hp.1) hne
    exact hp.2.2 (hX p.1 p.2 hp.2.1 (Or.inl ⟨hp.1, this⟩))
  have a2 : arcSum G f Xᶜ X = 0 := by
    unfold arcSum
    apply Finset.sum_eq_zero
    intro p hp
    simp only [arcsBetween, Finset.mem_filter, Finset.mem_compl] at hp
    by_contra hne
    have : 0 < f p.1 p.2 := lt_of_le_of_ne (hnn p hp.1) (Ne.symm hne)
    exact hp.2.1 (hX p.2 p.1 hp.2.2 (Or.inr ⟨hp.1, this⟩))
  rw [a1, a2, sub_zero]

theorem g69e_max_cut (G : Network N) (s t : N) (hst : s ≠ t) (f : N → N → ℝ) (v : ℝ)
    (hf : IsFlow G s t f v) (hmax : ∀ g w, IsFlow G s t g w → w ≤ v) :
    t ∉ g69e_sourceSet G f s ∧ v = cutCapacity G (g69e_sourceSet G f s) := by
  have ht := g69e_max_not_mem G s t hst f v hf hmax
  exact ⟨ht, g69e_cut_eq G s t f v hf _ (g69e_sourceSet_s G f s) ht
    (fun u w hu huw => g69e_sourceSet_closed G f s hu huw)⟩

end g69e

theorem g69e_zero_flow {N : Type} [Fintype N] [DecidableEq N] (G : Network N) (s t : N) :
    IsFlow G s t 0 0 := by
  refine ⟨fun _ _ _ => rfl, fun p _ => le_rfl, fun p hp => G.cap_nonneg p hp, ?_, ?_, ?_⟩ <;>
    simp [netFlowOut]


theorem g69e_value_cut {N : Type} [Fintype N] [DecidableEq N] (G : Network N) (s t : N)
    (f : N → N → ℝ) (v : ℝ) (h : Conservation G s t f v)
    (X : Finset N) (hs : s ∈ X) (ht : t ∉ X) :
    v = arcSum G f X Xᶜ - arcSum G f Xᶜ X := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [← g69e_sum_netFlowOut, ← Finset.add_sum_erase X _ hs, h1, Finset.sum_eq_zero]
  · ring
  intro x hx
  exact h3 x (Finset.ne_of_mem_erase hx) (fun h => ht (h ▸ Finset.mem_of_mem_erase hx))

theorem g69e_exists_min {N : Type} [Fintype N] [DecidableEq N] (G : Network N) (ℓ : N → N → ℝ)
    (hℓ : ∀ p ∈ G.arcs, 0 ≤ ℓ p.1 p.2 ∧ ℓ p.1 p.2 ≤ G.cap p.1 p.2) (s t : N)
    (hfeas : ∃ (f : N → N → ℝ) (v : ℝ), IsBoundedFlow G ℓ s t f v) :
    ∃ f v, IsBoundedFlow G ℓ s t f v ∧ ∀ g w, IsBoundedFlow G ℓ s t g w → v ≤ w := by
  set F : Set (N → N → ℝ) := {f | (∀ x y, (x, y) ∉ G.arcs → f x y = 0) ∧
    (∀ p ∈ G.arcs, ℓ p.1 p.2 ≤ f p.1 p.2) ∧ (∀ p ∈ G.arcs, f p.1 p.2 ≤ G.cap p.1 p.2) ∧
    netFlowOut G f t = -netFlowOut G f s ∧ ∀ x, x ≠ s → x ≠ t → netFlowOut G f x = 0} with hF
  have hmem : ∀ f v, IsBoundedFlow G ℓ s t f v → f ∈ F ∧ v = netFlowOut G f s := by
    rintro f v ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨h1, h2, h3, by rw [h4, h5], h6⟩, h4.symm⟩
  have hmem' : ∀ f ∈ F, IsBoundedFlow G ℓ s t f (netFlowOut G f s) := by
    rintro f ⟨h1, h2, h3, h5, h6⟩
    exact ⟨h1, h2, h3, rfl, h5, h6⟩
  have hcont : ∀ x, Continuous (fun f : N → N → ℝ => netFlowOut G f x) := by
    intro x; unfold netFlowOut; fun_prop
  have hev : ∀ x y, Continuous (fun f : N → N → ℝ => f x y) := by
    intro x y; fun_prop
  have hclosed : IsClosed F := by
    simp only [hF, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_eq (hev x y) continuous_const) (IsClosed.inter (isClosed_iInter fun p =>
      isClosed_iInter fun _ => isClosed_le continuous_const (hev _ _)) (IsClosed.inter
      (isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_le (hev _ _) continuous_const)
      (IsClosed.inter (isClosed_eq (hcont t) (hcont s).neg) (isClosed_iInter fun x =>
        isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (hcont x) continuous_const))))
  set C := ∑ p ∈ G.arcs, G.cap p.1 p.2
  have hC : 0 ≤ C := Finset.sum_nonneg fun p hp => G.cap_nonneg p hp
  have hbdd : Bornology.IsBounded F := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨C, fun f hf => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hC]
    intro x
    rw [pi_norm_le_iff_of_nonneg hC]
    intro y
    rw [Real.norm_eq_abs]
    by_cases hxy : (x, y) ∈ G.arcs
    · have a := hf.2.1 _ hxy
      have b := hf.2.2.1 _ hxy
      have a' := (hℓ _ hxy).1
      have c : G.cap x y ≤ C := Finset.single_le_sum (f := fun p => G.cap p.1 p.2)
        (fun p hp => G.cap_nonneg p hp) hxy
      simp only at a b a'
      rw [abs_le]; constructor <;> linarith
    · rw [hf.1 x y hxy]; simpa using hC
  have hcpt : IsCompact F := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  obtain ⟨f1, v1, hf1⟩ := hfeas
  have hne : F.Nonempty := ⟨f1, (hmem f1 v1 hf1).1⟩
  obtain ⟨f0, hf0, hmin⟩ := hcpt.exists_isMinOn hne (hcont s).continuousOn
  refine ⟨f0, _, hmem' f0 hf0, fun g w hg => ?_⟩
  obtain ⟨hgF, rfl⟩ := hmem g w hg
  exact hmin hgF


/-- Ford–Fulkerson, *Flows in Networks*, Chapter I, Theorem 9.2 (p. 39): let `ℓ` satisfy
(9.3) `0 ≤ ℓ(x, y) ≤ c(x, y)` on every arc. If there is a function `f` satisfying (2.1) and
(9.2) `ℓ ≤ f ≤ c` for some number `v`, then the minimal value of `v` subject to these
constraints is equal to the maximum of `ℓ(X, X̄) − c(X̄, X)` taken over all `X ⊆ N` with
`s ∈ X`, `t ∈ X̄`. Both extrema are attained. -/
theorem solution {N : Type} [Fintype N] [DecidableEq N]
    (G : Network N) (s t : N) (hst : s ≠ t) (ℓ : N → N → ℝ)
    (hℓ : ∀ p ∈ G.arcs, 0 ≤ ℓ p.1 p.2 ∧ ℓ p.1 p.2 ≤ G.cap p.1 p.2)
    (hfeas : ∃ (f : N → N → ℝ) (v : ℝ), IsBoundedFlow G ℓ s t f v) :
    ∃ v₀ : ℝ,
      IsLeast {v : ℝ | ∃ f : N → N → ℝ, IsBoundedFlow G ℓ s t f v} v₀ ∧
      IsGreatest {κ : ℝ | ∃ X : Finset N, s ∈ X ∧ t ∉ X ∧
        κ = arcSum G ℓ X Xᶜ - arcSum G G.cap Xᶜ X} v₀ := by
  obtain ⟨f, v, hf, hmin⟩ := g69e_exists_min G ℓ hℓ s t hfeas
  -- lower bound for every cut
  have hlow : ∀ (g : N → N → ℝ) (w : ℝ), IsBoundedFlow G ℓ s t g w → ∀ X : Finset N, s ∈ X → t ∉ X →
      arcSum G ℓ X Xᶜ - arcSum G G.cap Xᶜ X ≤ w := by
    rintro g w ⟨hgs, hgl, hgc, hgcons⟩ X hs ht
    rw [g69e_value_cut G s t g w hgcons X hs ht]
    have e1 : arcSum G ℓ X Xᶜ ≤ arcSum G g X Xᶜ :=
      Finset.sum_le_sum fun p hp => hgl p (Finset.mem_filter.1 hp).1
    have e2 : arcSum G g Xᶜ X ≤ arcSum G G.cap Xᶜ X :=
      Finset.sum_le_sum fun p hp => hgc p (Finset.mem_filter.1 hp).1
    linarith
  -- residual network
  let G' : Network N := Network.mk G.arcs G.loopless (fun x y => G.cap x y - ℓ x y)
    (fun p hp => by have := hℓ p hp; show 0 ≤ G.cap p.1 p.2 - ℓ p.1 p.2; linarith)
  set f' : N → N → ℝ := fun x y => f x y - ℓ x y with hf'
  obtain ⟨hfs, hfl, hfc, hcons⟩ := hf
  have hnn' : ∀ p ∈ G'.arcs, 0 ≤ f' p.1 p.2 := fun p hp => by
    have := hfl p hp; simp only [hf']; linarith
  have hcap' : ∀ p ∈ G'.arcs, f' p.1 p.2 ≤ G'.cap p.1 p.2 := fun p hp => by
    have := hfc p hp; simp only [hf', G']; linarith
  have hsX : s ∉ g69e_sourceSet G' f' t := by
    intro hs
    obtain ⟨l, hl⟩ := g69e_simple (g69e_sourceSet_reach G' f' t hs)
    obtain ⟨ε, hε, hl'⟩ := g69e_res_exists G' f' t hl
    obtain ⟨g, -, hgs, hgf, hgn, -⟩ := g69e_augment G' f' t hnn' hcap' ε hε hl'
    have hgn' : ∀ z, netFlowOut G g z = (if z = t then ε else 0) - (if z = s then ε else 0) := hgn
    have hb : IsBoundedFlow G ℓ s t (f + g) (v - ε) := by
      refine ⟨fun x y hxy => by simp [hfs x y hxy, hgs x y hxy], fun p hp => ?_, fun p hp => ?_, ?_⟩
      · have := (hgf p hp).1; simp only [hf', Pi.add_apply] at this ⊢; linarith
      · have := (hgf p hp).2; simp only [hf', G', Pi.add_apply] at this ⊢; linarith
      · obtain ⟨h1, h2, h3⟩ := hcons
        refine ⟨?_, ?_, ?_⟩
        · rw [g69e_netFlowOut_add, h1, hgn']; simp [hst]; ring
        · rw [g69e_netFlowOut_add, h2, hgn']; simp [Ne.symm hst]; ring
        · intro x hxs hxt; rw [g69e_netFlowOut_add, h3 x hxs hxt, hgn']; simp [hxs, hxt]
    have := hmin _ _ hb
    linarith
  have htX : t ∈ g69e_sourceSet G' f' t := g69e_sourceSet_s G' f' t
  set X := (g69e_sourceSet G' f' t)ᶜ with hX
  have hsX' : s ∈ X := by simpa [hX] using hsX
  have htX' : t ∉ X := by simpa [hX] using htX
  have hval := g69e_value_cut G s t f v hcons X hsX' htX'
  have a1 : arcSum G f X Xᶜ = arcSum G ℓ X Xᶜ := by
    apply Finset.sum_congr rfl
    intro p hp
    simp only [arcsBetween, Finset.mem_filter, hX, compl_compl, Finset.mem_compl] at hp
    by_contra hne
    have : 0 < f' p.1 p.2 := by
      have := hfl p hp.1; simp only [hf']; exact sub_pos.2 (lt_of_le_of_ne this (Ne.symm hne))
    exact hp.2.1 (g69e_sourceSet_closed G' f' t hp.2.2 (Or.inr ⟨hp.1, this⟩))
  have a2 : arcSum G f Xᶜ X = arcSum G G.cap Xᶜ X := by
    apply Finset.sum_congr rfl
    intro p hp
    simp only [arcsBetween, Finset.mem_filter, hX, compl_compl, Finset.mem_compl] at hp
    by_contra hne
    have : f' p.1 p.2 < G'.cap p.1 p.2 := by
      have := hfc p hp.1; simp only [hf', G']
      have := lt_of_le_of_ne this hne; linarith
    exact hp.2.2 (g69e_sourceSet_closed G' f' t hp.2.1 (Or.inl ⟨hp.1, this⟩))
  refine ⟨v, ⟨⟨f, hfs, hfl, hfc, hcons⟩, fun w ⟨g, hg⟩ => hmin g w hg⟩,
    ⟨⟨X, hsX', htX', by rw [hval, a1, a2]⟩, ?_⟩⟩
  rintro κ ⟨Y, hsY, htY, rfl⟩
  exact hlow f v ⟨hfs, hfl, hfc, hcons⟩ Y hsY htY

