-- Prove2me | solution 1 for Kyprianou.Ch05.piSystemWeakLimitOnSupportWithAtomV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:38:43.573125+00:00
-- url     : https://prove2.me/submissions/983a5353-2a74-4edb-9c12-c9e46a0e1feb

import Theorems.hex_f2.hex_c8.Thm_Kyprianou_Ch05_piSystemWeakLimitOnFullOpenSupportV1
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {X I : Type} [MeasurableSpace X] [TopologicalSpace X]
    [SecondCountableTopology X] [OpensMeasurableSpace X]
    (l : Filter I) [l.IsCountablyGenerated] (M : I → ProbabilityMeasure X)
    (R : ProbabilityMeasure X) (D : Set X) (o : X)
    (hfull : (R : Measure X) (D ∪ {o})ᶜ = 0) (S : Set (Set X))
    (hS : IsPiSystem S) (hmeas : ∀ s ∈ S, MeasurableSet s)
    (ho : {o} ∈ S)
    (hsmall : ∀ (G : Set X), IsOpen G → ∀ x ∈ G ∩ D,
      ∃ s ∈ S, s ∈ nhds x ∧ s ⊆ G ∩ D)
    (hlim : ∀ s ∈ S, Tendsto (fun i => M i s) l (nhds (R s))) :
    Tendsto M l (nhds R) := by
  classical
  rcases l.eq_or_neBot with rfl | hl
  · simp
  apply tendsto_of_forall_isOpen_le_liminf
  intro G hG
  refine (le_liminf_iff (isCoboundedUnder_ge_of_le (x := 1) l (by simp))
    (by isBoundedDefault)).2 (fun r hr => ?_)
  have hRG : R (G ∩ (D ∪ {o})) = R G := by
    change ((R : Measure X) (G ∩ (D ∪ {o}))).toNNReal = ((R : Measure X) G).toNNReal
    rw [measure_inter_conull hfull]
  have hrt : r < R (G ∩ (D ∪ {o})) := hRG ▸ hr
  have hh : ∀ (x : ↥(G ∩ D)), ∃ s ∈ S, s ∈ nhds (x : X) ∧ s ⊆ G ∩ D :=
    fun x => hsmall G hG x x.2
  choose! s hsS hs_nhds hsG using hh
  rcases TopologicalSpace.isOpen_iUnion_countable (fun i => interior (s i))
      (fun _ => isOpen_interior) with ⟨T₀,hcount,hT₀⟩
  let T₁ := s '' T₀
  have hT₁S : T₁ ⊆ S := by rintro _ ⟨i,_,rfl⟩; exact hsS i
  have hc₁ : T₁.Countable := hcount.image s
  have hT₁ : ⋃ t ∈ T₁, t = G ∩ D := by
    refine Subset.antisymm (by simp [T₁]; grind) ?_
    have hcover : G ∩ D ⊆ ⋃ i, interior (s i) := by
      intro y hy
      apply mem_iUnion.mpr
      exact ⟨(⟨y,hy⟩ : ↥(G ∩ D)),mem_interior_iff_mem_nhds.2 (hs_nhds ⟨y,hy⟩)⟩
    apply hcover.trans
    rw [← hT₀]
    unfold T₁
    rw [biUnion_image]
    exact iUnion₂_mono fun i j => interior_subset
  let T := T₁ ∪ (if o ∈ G then {{o}} else ∅)
  have hTS : T ⊆ S := by
    by_cases h : o ∈ G
    · rw [show T = T₁ ∪ {{o}} from by simp only [T,h,if_true],union_subset_iff]
      exact ⟨hT₁S,singleton_subset_iff.mpr ho⟩
    · simpa [T,h] using hT₁S
  have hc : T.Countable := hc₁.union (by split_ifs <;> simp)
  have hT : ⋃ t ∈ T, t = G ∩ (D ∪ {o}) := by
    by_cases h : o ∈ G
    · simp only [T,h,if_true,biUnion_union,biUnion_singleton,hT₁]
      ext z
      simp only [mem_union,mem_inter_iff,mem_singleton_iff]
      constructor
      · rintro (⟨hg,hd⟩ | he)
        · exact ⟨hg,Or.inl hd⟩
        · exact ⟨he.symm ▸ h,Or.inr he⟩
      · rintro ⟨hg,hd | he⟩
        · exact Or.inl ⟨hg,hd⟩
        · exact Or.inr he
    · simp only [T,h,if_false,union_empty,hT₁]
      ext z
      simp only [mem_inter_iff,mem_union,mem_singleton_iff]
      constructor
      · rintro ⟨hg,hd⟩
        exact ⟨hg,Or.inl hd⟩
      · rintro ⟨hg,hd | he⟩
        · exact ⟨hg,hd⟩
        · exact False.elim (h (he ▸ hg))
  have hne : T.Nonempty := by
    by_contra hn
    have he : T = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    rw [← hT,he] at hrt
    simpa using hrt
  obtain ⟨f,hf⟩ := hc.exists_eq_range hne
  have hGeq : G ∩ (D ∪ {o}) = ⋃ n, f n := by
    rw [← hT,hf]
    simp
  have hconv : Tendsto (fun i => R (accumulate f i)) atTop
      (nhds (R (⋃ i, f i))) :=
    ProbabilityMeasure.tendsto_measure_iUnion_accumulate
  rw [← hGeq] at hconv
  obtain ⟨n,hn⟩ := ((tendsto_order.1 hconv).1 r hrt).exists
  let K := (Finset.range (n+1)).image f
  have hKS : ∀ t ∈ K, t ∈ S := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact hTS (hf ▸ mem_range_self i)
  have hmass : r < R (⋃ t ∈ K,t) := by
    convert hn using 2
    simp [K,accumulate_def]
  have hsub : (⋃ t ∈ K,t) ⊆ G := by
    intro z hz
    obtain ⟨t,ht,hzt⟩ := mem_iUnion₂.mp hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    have hmem : z ∈ G ∩ (D ∪ {o}) := by
      rw [hGeq]
      exact mem_iUnion.mpr ⟨i,hzt⟩
    exact hmem.1
  have hK := hS.tendsto_probabilityMeasure_biUnion hKS hmeas hlim
  filter_upwards [(tendsto_order.1 hK).1 r hmass] with i hi
  exact hi.trans_le (ProbabilityMeasure.apply_mono _ hsub)
