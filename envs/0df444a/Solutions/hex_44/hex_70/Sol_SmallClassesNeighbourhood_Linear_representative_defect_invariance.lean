-- Prove2me | solution 1 for SmallClassesNeighbourhood.Linear.representative_defect_invariance
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:22:46.021296+00:00
-- url     : https://prove2.me/submissions/b0763a69-9039-4044-a17f-88fd8c88c6f1

import Definitions.hex_14.hex_c1.Def_SmallClassesNeighbourhood_Linear_canonical

set_option autoImplicit false

open SmallClassesNeighbourhood.Linear

private theorem a179_trace_eq_iff {V : Type} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (A : Finset V) (b c : V) :
    trace F A b = trace F A c ↔ ∀ a ∈ A, F.Adj b a ↔ F.Adj c a := by
  classical
  constructor
  · intro h a ha
    simpa only [trace, Finset.mem_filter, ha, true_and] using (Finset.ext_iff.mp h a)
  · intro h
    ext a
    simp only [trace, Finset.mem_filter]
    exact and_congr_right (h a)


private theorem a179_ambient_apply {V : Type} [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} {A B : Finset V} (σ : CoreAut F A B)
    {u : V} (hu : u ∈ A ∪ B) : ambientPerm σ u = (σ ⟨u, hu⟩).val := by
  classical
  unfold ambientPerm Equiv.subtypeCongr
  simp only [Equiv.trans_apply]
  rw [Equiv.sumCompl_symm_apply_of_pos (show u ∈ (↑(A ∪ B) : Set V) from hu)]
  rfl

private theorem a179_ambient_adj {V : Type} [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} {A B : Finset V} (σ : CoreAut F A B)
    {u v : V} (hu : u ∈ A ∪ B) (hv : v ∈ A ∪ B) :
    F.Adj (ambientPerm σ u) (ambientPerm σ v) ↔ F.Adj u v := by
  rw [a179_ambient_apply σ hu, a179_ambient_apply σ hv]
  exact σ.map_adj_iff

private theorem a179_rep_spec {V : Type} [Fintype V] [DecidableEq V]
    {C0 : ℕ} {F : SimpleGraph V} (s : CanonicalData C0 F) {u : V} (hu : u ∈ s.A) :
    s.representative u ∈ s.Q ∧ trace F s.R (s.representative u) = trace F s.R u := by
  classical
  have hex : ∃ q, q ∈ s.Q ∧ trace F s.R q = trace F s.R u := (s.good.1.2 u hu).exists
  simp only [CanonicalData.representative, rep, dif_pos hex]
  exact Classical.choose_spec hex

private theorem a179_rep_image {V : Type} [Fintype V] [DecidableEq V]
    {C0 : ℕ} {F : SimpleGraph V} (s : CanonicalData C0 F) {U : Finset V}
    {u : V} (hu : u ∈ U) : s.representative u ∈ s.representativesOf U := by
  classical
  exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
theorem solution :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ C0 : ℕ, L ≤ C0 →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (F : SimpleGraph V) (s : CanonicalData C0 F)
    (A0 B0 R0 : Finset V) (hA : A0 ⊆ s.A \ s.Q) (hB : B0 ⊆ s.Bgood)
    (hR : s.Witness A0 R0)
    (σ : CoreAut F (A0 ∪ s.representativesOf A0) (B0 ∪ R0))
    (hσA : Preserves (ambientPerm σ) A0) (hσB : Preserves (ambientPerm σ) B0)
    (hσQ : Preserves (ambientPerm σ) (s.representativesOf A0))
    (hσR : Preserves (ambientPerm σ) R0),
    (∀ u ∈ A0, ambientPerm σ (s.representative u) = s.representative (ambientPerm σ u)) ∧
    (∀ u ∈ A0, ∀ v ∈ B0, u ∈ s.D v ↔ ambientPerm σ u ∈ s.D (ambientPerm σ v)) := by
  classical
  refine ⟨1, le_rfl, ?_⟩
  intro C0 _ V _ _ F s A0 B0 R0 hA _ hR σ hσA _ hσQ hσR
  let p := ambientPerm σ
  have memA {u : V} (hu : u ∈ A0) : u ∈ (A0 ∪ s.representativesOf A0) ∪ (B0 ∪ R0) :=
    Finset.mem_union_left _ (Finset.mem_union_left _ hu)
  have memQ {q : V} (hq : q ∈ s.representativesOf A0) :
      q ∈ (A0 ∪ s.representativesOf A0) ∪ (B0 ∪ R0) :=
    Finset.mem_union_left _ (Finset.mem_union_right _ hq)
  have memR {r : V} (hr : r ∈ R0) : r ∈ (A0 ∪ s.representativesOf A0) ∪ (B0 ∪ R0) :=
    Finset.mem_union_right _ (Finset.mem_union_right _ hr)
  have memB {v : V} (hv : v ∈ B0) : v ∈ (A0 ∪ s.representativesOf A0) ∪ (B0 ∪ R0) :=
    Finset.mem_union_right _ (Finset.mem_union_left _ hv)
  have rep_rel {u r : V} (hu : u ∈ A0) (hr : r ∈ R0) :
      F.Adj (s.representative u) r ↔ F.Adj u r :=
    (a179_trace_eq_iff F s.R (s.representative u) u).mp
      (a179_rep_spec s (Finset.mem_sdiff.mp (hA hu)).1).2 r (hR.1 hr)
  have hcomm : ∀ u ∈ A0, p (s.representative u) = s.representative (p u) := by
    intro u hu
    have hpu : p u ∈ A0 := (hσA u).mpr hu
    have hrepU := a179_rep_image s hu
    have hrepPU := a179_rep_image s hpu
    apply hR.2 ((hσQ _).mpr hrepU) hrepPU
    apply (a179_trace_eq_iff F R0 _ _).mpr
    intro r hr
    let r0 := p.symm r
    have hr0 : r0 ∈ R0 := (hσR r0).mp (by simpa only [p, r0, Equiv.apply_symm_apply] using hr)
    have hpr : p r0 = r := p.apply_symm_apply r
    have h1 := a179_ambient_adj σ (memQ hrepU) (memR hr0)
    have h2 := a179_ambient_adj σ (memA hu) (memR hr0)
    change F.Adj (p (s.representative u)) (p r0) ↔ F.Adj (s.representative u) r0 at h1
    change F.Adj (p u) (p r0) ↔ F.Adj u r0 at h2
    rw [hpr] at h1 h2
    exact h1.trans ((rep_rel hu hr0).trans (h2.symm.trans (rep_rel hpu hr).symm))
  refine ⟨hcomm, ?_⟩
  intro u hu v hv
  have huA := (Finset.mem_sdiff.mp (hA hu)).1
  have hpuA : p u ∈ s.A := (Finset.mem_sdiff.mp (hA ((hσA u).mpr hu))).1
  have hAdj := a179_ambient_adj σ (memB hv) (memA hu)
  have hRepAdj : F.Adj (rep F s.R s.Q (p u)) (p v) ↔ F.Adj (rep F s.R s.Q u) v := by
    change F.Adj (s.representative (p u)) (p v) ↔ F.Adj (s.representative u) v
    rw [← hcomm u hu]
    exact a179_ambient_adj σ (memQ (a179_rep_image s hu)) (memB hv)
  change u ∈ s.D v ↔ p u ∈ s.D (p v)
  change F.Adj (p v) (p u) ↔ F.Adj v u at hAdj
  simp only [CanonicalData.D, defect, Finset.mem_symmDiff, trace, sigmaSet,
    Finset.mem_filter, huA, hpuA, true_and, hAdj, hRepAdj]

