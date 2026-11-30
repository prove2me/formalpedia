-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Cert.demand_feasibility_integral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:13:20.836433+00:00
-- url     : https://prove2.me/submissions/89e65b71-a091-4ee2-abe0-295dd98a5bb3

import Theorems.hex_95.hex_b4.Thm_FlowsNetworks_MaxFlow_max_flow_min_cut
import Theorems.hex_31.hex_fd.Thm_FlowsNetworks_MaxFlow_integrity_theorem

set_option autoImplicit false

open Finset FlowsNetworks.MaxFlow

namespace CCTIntCert

variable {N : Type} [Fintype N] [DecidableEq N]

/-- capacities of the auxiliary network: original arcs, super source `inr true` → sources (capacity
`D`), remaining vertices → sink `inr false` (capacity `w v`). -/
def auxCap (G : Network N) (D : ℝ) (w : N → ℝ) : N ⊕ Bool → N ⊕ Bool → ℝ
  | .inl a, .inl b => G.cap a b
  | .inr true, .inl _ => D
  | .inl v, .inr false => w v
  | _, _ => 0

def auxArcs (G : Network N) (Src : Finset N) : Finset ((N ⊕ Bool) × (N ⊕ Bool)) :=
  G.arcs.image (fun p => ((Sum.inl p.1 : N ⊕ Bool), (Sum.inl p.2 : N ⊕ Bool))) ∪
    Src.image (fun p => ((Sum.inr true : N ⊕ Bool), (Sum.inl p : N ⊕ Bool))) ∪
    (univ.filter (fun v => v ∉ Src)).image (fun v => ((Sum.inl v : N ⊕ Bool), (Sum.inr false : N ⊕ Bool)))

lemma mem_auxArcs (G : Network N) (Src : Finset N) (x y : N ⊕ Bool) :
    (x, y) ∈ auxArcs G Src ↔
      (∃ a b, (a, b) ∈ G.arcs ∧ x = Sum.inl a ∧ y = Sum.inl b) ∨
      (x = Sum.inr true ∧ ∃ p ∈ Src, y = Sum.inl p) ∨
      (y = Sum.inr false ∧ ∃ v, v ∉ Src ∧ x = Sum.inl v) := by
  simp only [auxArcs, mem_union, mem_image, mem_filter, mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ((⟨⟨a, b⟩, hab, h1, h2⟩ | ⟨p, hp, h1, h2⟩) | ⟨v, hv, h1, h2⟩)
    · exact Or.inl ⟨a, b, hab, h1.symm, h2.symm⟩
    · exact Or.inr (Or.inl ⟨h1.symm, p, hp, h2.symm⟩)
    · exact Or.inr (Or.inr ⟨h2.symm, v, hv, h1.symm⟩)
  · rintro (⟨a, b, hab, rfl, rfl⟩ | ⟨rfl, p, hp, rfl⟩ | ⟨rfl, v, hv, rfl⟩)
    · exact Or.inl (Or.inl ⟨(a, b), hab, rfl, rfl⟩)
    · exact Or.inl (Or.inr ⟨p, hp, rfl, rfl⟩)
    · exact Or.inr ⟨v, hv, rfl, rfl⟩

def auxNet (G : Network N) (Src : Finset N) (D : ℝ) (w : N → ℝ) (hD : 0 ≤ D)
    (hw : ∀ v, 0 ≤ w v) : Network (N ⊕ Bool) where
  arcs := auxArcs G Src
  loopless := by
    rintro ⟨x, y⟩ hp
    rw [mem_auxArcs] at hp
    rcases hp with ⟨a, b, hab, rfl, rfl⟩ | ⟨rfl, p, _, rfl⟩ | ⟨rfl, v, _, rfl⟩
    · intro h
      exact G.loopless _ hab (Sum.inl_injective h)
    · simp
    · simp
  cap := auxCap G D w
  cap_nonneg := by
    rintro ⟨x, y⟩ hp
    rw [mem_auxArcs] at hp
    rcases hp with ⟨a, b, hab, rfl, rfl⟩ | ⟨rfl, p, _, rfl⟩ | ⟨rfl, v, _, rfl⟩
    · exact G.cap_nonneg _ hab
    · exact hD
    · exact hw v

/-- Gale-type feasibility: if every set avoiding the sources has entering capacity at least its
demand, the sources can jointly deliver `w v` to every other vertex. -/
theorem core (G : Network N) (Src : Finset N) (w : N → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hcut : ∀ X : Finset N, Disjoint X Src → X.sum w ≤ arcSum G G.cap Xᶜ X)
    (hcapZ : ∀ p ∈ G.arcs, ∃ n : ℤ, G.cap p.1 p.2 = n) (hwZ : ∀ v, ∃ n : ℤ, w v = n) :
    ∃ g : N → N → ℝ, SupportedOnArcs G g ∧
      (∀ p ∈ G.arcs, 0 ≤ g p.1 p.2 ∧ g p.1 p.2 ≤ G.cap p.1 p.2) ∧
      (∀ v, v ∉ Src → -netFlowOut G g v = w v) ∧
      ∀ p ∈ G.arcs, ∃ n : ℤ, g p.1 p.2 = n := by
  set nonSrc : Finset N := univ.filter (fun v => v ∉ Src) with hnonSrc
  set D : ℝ := nonSrc.sum w with hDdef
  have hD : 0 ≤ D := sum_nonneg fun v _ => hw v
  set G' := auxNet G Src D w hD hw with hG'
  have hsz : (Sum.inr true : N ⊕ Bool) ≠ Sum.inr false := by simp
  obtain ⟨v₀, ⟨⟨f, hf⟩, hfmax⟩, ⟨⟨X₀, hsX₀, hzX₀, hX₀⟩, hcutmin⟩⟩ :=
    max_flow_min_cut G' (Sum.inr true) (Sum.inr false) hsz
  -- every cut has capacity at least D
  have hcapnn : ∀ p ∈ G'.arcs, 0 ≤ G'.cap p.1 p.2 := G'.cap_nonneg
  have hcutD : ∀ X : Finset (N ⊕ Bool), Sum.inr true ∈ X → Sum.inr false ∉ X →
      D ≤ cutCapacity G' X := by
    intro X hsX hzX
    unfold cutCapacity arcSum arcsBetween
    have hnn : ∀ p ∈ G'.arcs.filter (fun p => p.1 ∈ X ∧ p.2 ∈ Xᶜ), 0 ≤ G'.cap p.1 p.2 :=
      fun p hp => hcapnn p (mem_filter.mp hp).1
    by_cases hcase : ∃ p ∈ Src, (Sum.inl p : N ⊕ Bool) ∉ X
    · obtain ⟨p, hp, hpX⟩ := hcase
      have hmem : ((Sum.inr true : N ⊕ Bool), (Sum.inl p : N ⊕ Bool)) ∈
          G'.arcs.filter (fun p => p.1 ∈ X ∧ p.2 ∈ Xᶜ) := by
        rw [mem_filter]
        refine ⟨?_, hsX, by simpa using hpX⟩
        show _ ∈ auxArcs G Src
        rw [mem_auxArcs]; exact Or.inr (Or.inl ⟨rfl, p, hp, rfl⟩)
      have := single_le_sum hnn hmem
      simpa [G', auxNet, auxCap] using this
    · push Not at hcase
      set Y : Finset N := univ.filter (fun v => (Sum.inl v : N ⊕ Bool) ∉ X) with hYdef
      have hYS : Disjoint Y Src := by
        rw [disjoint_left]; intro v hv hvS
        exact (mem_filter.mp hv).2 (hcase v hvS)
      set T1 := (G.arcs.filter (fun q => q.1 ∈ Yᶜ ∧ q.2 ∈ Y)).image
        (fun p => ((Sum.inl p.1 : N ⊕ Bool), (Sum.inl p.2 : N ⊕ Bool))) with hT1
      set T2 := (nonSrc.filter (fun v => v ∉ Y)).image
        (fun v => ((Sum.inl v : N ⊕ Bool), (Sum.inr false : N ⊕ Bool))) with hT2
      have hsub : T1 ∪ T2 ⊆ G'.arcs.filter (fun p => p.1 ∈ X ∧ p.2 ∈ Xᶜ) := by
        intro p hp
        rw [mem_union] at hp
        rw [mem_filter]
        rcases hp with hp | hp
        · rw [hT1, mem_image] at hp
          obtain ⟨⟨a, b⟩, hab, rfl⟩ := hp
          rw [mem_filter] at hab
          obtain ⟨hab, ha, hb⟩ := hab
          refine ⟨?_, ?_, ?_⟩
          · show _ ∈ auxArcs G Src
            rw [mem_auxArcs]; exact Or.inl ⟨a, b, hab, rfl, rfl⟩
          · simpa [hYdef] using ha
          · simpa [hYdef] using hb
        · rw [hT2, mem_image] at hp
          obtain ⟨v, hv, rfl⟩ := hp
          rw [mem_filter, hnonSrc, mem_filter] at hv
          refine ⟨?_, ?_, by simpa using hzX⟩
          · show _ ∈ auxArcs G Src
            rw [mem_auxArcs]; exact Or.inr (Or.inr ⟨rfl, v, hv.1.2, rfl⟩)
          · simpa [hYdef] using hv.2
      have hdisj : Disjoint T1 T2 := by
        rw [disjoint_left]; intro p hp1 hp2
        rw [hT1, mem_image] at hp1; rw [hT2, mem_image] at hp2
        obtain ⟨_, _, rfl⟩ := hp1
        obtain ⟨_, _, h⟩ := hp2
        simp at h
      have hle := sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hnn p hp)
      rw [sum_union hdisj] at hle
      have hT1sum : (T1.sum fun p => G'.cap p.1 p.2) = arcSum G G.cap Yᶜ Y := by
        rw [hT1, sum_image]
        · rfl
        · intro p _ q _ h
          simp only [Prod.mk.injEq, Sum.inl.injEq] at h
          exact Prod.ext h.1 h.2
      have hT2sum : (T2.sum fun p => G'.cap p.1 p.2) = (nonSrc.filter (fun v => v ∉ Y)).sum w := by
        rw [hT2, sum_image]
        · rfl
        · intro p _ q _ h
          simp only [Prod.mk.injEq, Sum.inl.injEq] at h
          exact h.1
      rw [hT1sum, hT2sum] at hle
      have hY := hcut Y hYS
      have hsplit := sum_filter_add_sum_filter_not nonSrc (fun v => v ∈ Y) w
      have hYeq : nonSrc.filter (fun v => v ∈ Y) = Y := by
        ext v
        simp only [mem_filter, hnonSrc, mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨fun hvS => disjoint_left.mp hYS h hvS, h⟩
      rw [hYeq] at hsplit
      rw [hDdef]
      linarith
  -- the maximum flow value is at least D
  have hv₀ : D ≤ v₀ := by rw [hX₀]; exact hcutD X₀ hsX₀ hzX₀
  -- an integral maximum flow
  have hcapZ' : ∀ p ∈ G'.arcs, ∃ n : ℤ, G'.cap p.1 p.2 = n := by
    rintro ⟨x, y⟩ hp
    have hp' : (x, y) ∈ auxArcs G Src := hp
    rw [mem_auxArcs] at hp'
    rcases hp' with ⟨a, b, hab, rfl, rfl⟩ | ⟨rfl, p, _, rfl⟩ | ⟨rfl, v, _, rfl⟩
    · exact hcapZ _ hab
    · choose W hW using hwZ
      refine ⟨nonSrc.sum W, ?_⟩
      show D = _
      rw [hDdef, Int.cast_sum]
      exact sum_congr rfl fun v _ => hW v
    · exact hwZ v
  obtain ⟨fI, ⟨vI, hfI, hmaxI⟩, hintI⟩ :=
    integrity_theorem G' (Sum.inr true) (Sum.inr false) hsz hcapZ'
  have hvI : D ≤ vI := le_trans hv₀ (hmaxI f v₀ hf)
  clear hv₀ hfmax hf
  obtain ⟨f, v₀, hf, hv₀, hint⟩ : ∃ (f : N ⊕ Bool → N ⊕ Bool → ℝ) (v₀ : ℝ),
      IsFlow G' (Sum.inr true) (Sum.inr false) f v₀ ∧ D ≤ v₀ ∧
        ∀ p ∈ G'.arcs, ∃ n : ℤ, f p.1 p.2 = n := ⟨fI, vI, hfI, hvI, hintI⟩
  obtain ⟨hsupp, hnn, hcap, hcons⟩ := hf
  -- net flow at the sink
  have hzout : G'.arcs.filter (fun p => p.1 = Sum.inr false) = ∅ := by
    ext ⟨x, y⟩
    simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hp hx
    have hp' : (x, y) ∈ auxArcs G Src := hp
    rw [mem_auxArcs] at hp'
    subst hx
    rcases hp' with ⟨a, b, _, h, _⟩ | ⟨h, _⟩ | ⟨_, v, _, h⟩ <;> simp at h
  have hzin : G'.arcs.filter (fun p => p.2 = Sum.inr false) =
      nonSrc.image (fun v => ((Sum.inl v : N ⊕ Bool), (Sum.inr false : N ⊕ Bool))) := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_image, hnonSrc, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨hp, hy⟩
      have hp' : (x, y) ∈ auxArcs G Src := hp
      rw [mem_auxArcs] at hp'
      subst hy
      rcases hp' with ⟨a, b, _, _, h⟩ | ⟨_, p, _, h⟩ | ⟨_, v, hv, rfl⟩
      · simp at h
      · simp at h
      · exact ⟨v, hv, rfl, rfl⟩
    · rintro ⟨v, hv, rfl, rfl⟩
      refine ⟨?_, rfl⟩
      show _ ∈ auxArcs G Src
      rw [mem_auxArcs]; exact Or.inr (Or.inr ⟨rfl, v, hv, rfl⟩)
  have hinj : Set.InjOn (fun v => ((Sum.inl v : N ⊕ Bool), (Sum.inr false : N ⊕ Bool))) nonSrc := by
    intro p _ q _ h
    simp only [Prod.mk.injEq, Sum.inl.injEq] at h
    exact h.1
  have hzval : nonSrc.sum (fun v => f (Sum.inl v) (Sum.inr false)) = v₀ := by
    have h := hcons.2.1
    unfold netFlowOut at h
    rw [hzout, hzin, sum_empty, sum_image hinj] at h
    linarith
  -- every sink arc is saturated
  have hsinkle : ∀ v ∈ nonSrc, f (Sum.inl v) (Sum.inr false) ≤ w v := by
    intro v hv
    have hmem : ((Sum.inl v : N ⊕ Bool), (Sum.inr false : N ⊕ Bool)) ∈ G'.arcs := by
      show _ ∈ auxArcs G Src
      rw [mem_auxArcs]
      exact Or.inr (Or.inr ⟨rfl, v, (mem_filter.mp hv).2, rfl⟩)
    exact hcap _ hmem
  have hsat : ∀ v ∈ nonSrc, f (Sum.inl v) (Sum.inr false) = w v := by
    have hsum_eq : nonSrc.sum (fun v => f (Sum.inl v) (Sum.inr false)) = nonSrc.sum w := by
      apply le_antisymm (sum_le_sum hsinkle)
      rw [hzval, ← hDdef]; exact hv₀
    exact (sum_eq_sum_iff_of_le hsinkle).mp hsum_eq
  -- the restricted flow
  refine ⟨fun a b => f (Sum.inl a) (Sum.inl b), ?_, ?_, ?_, ?_⟩
  · intro a b hab
    apply hsupp
    intro hmem
    have hp' : ((Sum.inl a : N ⊕ Bool), (Sum.inl b : N ⊕ Bool)) ∈ auxArcs G Src := hmem
    rw [mem_auxArcs] at hp'
    rcases hp' with ⟨a', b', hab', h1, h2⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · simp only [Sum.inl.injEq] at h1 h2
      subst h1; subst h2
      exact hab hab'
    · simp at h
    · simp at h
  · intro p hp
    have hmem : ((Sum.inl p.1 : N ⊕ Bool), (Sum.inl p.2 : N ⊕ Bool)) ∈ G'.arcs := by
      show _ ∈ auxArcs G Src
      rw [mem_auxArcs]; exact Or.inl ⟨p.1, p.2, hp, rfl, rfl⟩
    exact ⟨hnn _ hmem, hcap _ hmem⟩
  · intro v hv
    have hvs : (Sum.inl v : N ⊕ Bool) ≠ Sum.inr true := by simp
    have hvz : (Sum.inl v : N ⊕ Bool) ≠ Sum.inr false := by simp
    have h0 := hcons.2.2 _ hvs hvz
    unfold netFlowOut at h0 ⊢
    have hout : G'.arcs.filter (fun p => p.1 = Sum.inl v) =
        (G.arcs.filter (fun p => p.1 = v)).image
          (fun p => ((Sum.inl p.1 : N ⊕ Bool), (Sum.inl p.2 : N ⊕ Bool))) ∪
        {((Sum.inl v : N ⊕ Bool), (Sum.inr false : N ⊕ Bool))} := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_union, mem_image, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hp, hx⟩
        have hp' : (x, y) ∈ auxArcs G Src := hp
        rw [mem_auxArcs] at hp'
        subst hx
        rcases hp' with ⟨a, b, hab, h1, rfl⟩ | ⟨h, _⟩ | ⟨rfl, u, _, h⟩
        · simp only [Sum.inl.injEq] at h1
          subst h1
          exact Or.inl ⟨(v, b), ⟨hab, rfl⟩, rfl, rfl⟩
        · simp at h
        · exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨⟨a, b⟩, ⟨hab, ha⟩, rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · refine ⟨?_, by simp only at ha; rw [ha]⟩
          show _ ∈ auxArcs G Src
          rw [mem_auxArcs]; exact Or.inl ⟨a, b, hab, rfl, rfl⟩
        · refine ⟨?_, rfl⟩
          show _ ∈ auxArcs G Src
          rw [mem_auxArcs]; exact Or.inr (Or.inr ⟨rfl, v, hv, rfl⟩)
    have hin : G'.arcs.filter (fun p => p.2 = Sum.inl v) =
        (G.arcs.filter (fun p => p.2 = v)).image
          (fun p => ((Sum.inl p.1 : N ⊕ Bool), (Sum.inl p.2 : N ⊕ Bool))) := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨hp, hy⟩
        have hp' : (x, y) ∈ auxArcs G Src := hp
        rw [mem_auxArcs] at hp'
        subst hy
        rcases hp' with ⟨a, b, hab, rfl, h2⟩ | ⟨_, p, hp, h⟩ | ⟨h, _⟩
        · simp only [Sum.inl.injEq] at h2
          subst h2
          exact ⟨(a, v), ⟨hab, rfl⟩, rfl, rfl⟩
        · simp only [Sum.inl.injEq] at h
          subst h
          exact absurd hp hv
        · simp at h
      · rintro ⟨⟨a, b⟩, ⟨hab, hb⟩, rfl, rfl⟩
        refine ⟨?_, by simp only at hb; rw [hb]⟩
        show _ ∈ auxArcs G Src
        rw [mem_auxArcs]; exact Or.inl ⟨a, b, hab, rfl, rfl⟩
    have hinj2 : Set.InjOn (fun p : N × N => ((Sum.inl p.1 : N ⊕ Bool), (Sum.inl p.2 : N ⊕ Bool)))
        (G.arcs.filter (fun p => p.1 = v) : Set (N × N)) := by
      intro p _ q _ h
      simp only [Prod.mk.injEq, Sum.inl.injEq] at h
      exact Prod.ext h.1 h.2
    have hinj3 : Set.InjOn (fun p : N × N => ((Sum.inl p.1 : N ⊕ Bool), (Sum.inl p.2 : N ⊕ Bool)))
        (G.arcs.filter (fun p => p.2 = v) : Set (N × N)) := by
      intro p _ q _ h
      simp only [Prod.mk.injEq, Sum.inl.injEq] at h
      exact Prod.ext h.1 h.2
    have hdisj : Disjoint ((G.arcs.filter (fun p => p.1 = v)).image
          (fun p => ((Sum.inl p.1 : N ⊕ Bool), (Sum.inl p.2 : N ⊕ Bool))))
        {((Sum.inl v : N ⊕ Bool), (Sum.inr false : N ⊕ Bool))} := by
      rw [disjoint_singleton_right, mem_image]
      rintro ⟨p, _, h⟩
      simp at h
    rw [hout, hin, sum_union hdisj, sum_singleton, sum_image hinj2, sum_image hinj3] at h0
    have hs := hsat v (by rw [hnonSrc, mem_filter]; exact ⟨mem_univ _, hv⟩)
    linarith
  · intro p hp
    have hmem : ((Sum.inl p.1 : N ⊕ Bool), (Sum.inl p.2 : N ⊕ Bool)) ∈ G'.arcs := by
      show _ ∈ auxArcs G Src
      rw [mem_auxArcs]; exact Or.inl ⟨p.1, p.2, hp, rfl, rfl⟩
    exact hint _ hmem

end CCTIntCert

open CCTIntCert in
theorem solution {N : Type} [Fintype N] [DecidableEq N] (G : Network N) (Src : Finset N)
    (w : N → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hcut : ∀ X : Finset N, Disjoint X Src → X.sum w ≤ arcSum G G.cap Xᶜ X)
    (hcapZ : ∀ p ∈ G.arcs, ∃ n : ℤ, G.cap p.1 p.2 = n) (hwZ : ∀ v, ∃ n : ℤ, w v = n) :
    ∃ g : N → N → ℝ, SupportedOnArcs G g ∧
      (∀ p ∈ G.arcs, 0 ≤ g p.1 p.2 ∧ g p.1 p.2 ≤ G.cap p.1 p.2) ∧
      (∀ v, v ∉ Src → -netFlowOut G g v = w v) ∧
      ∀ p ∈ G.arcs, ∃ n : ℤ, g p.1 p.2 = n :=
  core G Src w hw hcut hcapZ hwZ
