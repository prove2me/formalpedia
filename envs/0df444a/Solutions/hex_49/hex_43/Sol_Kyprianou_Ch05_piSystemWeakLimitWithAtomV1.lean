-- Prove2me | solution 1 for Kyprianou.Ch05.piSystemWeakLimitWithAtomV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:35:04.656924+00:00
-- url     : https://prove2.me/submissions/d2ba55f6-cb1b-4bed-9d26-f548a124b370

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Bases
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- Extend the local pi-system convergence criterion by including the singleton atom. -/
theorem solution
    {X I : Type} [MeasurableSpace X] [TopologicalSpace X]
    [SecondCountableTopology X] [OpensMeasurableSpace X]
    (l : Filter I) [l.IsCountablyGenerated] (M : I → ProbabilityMeasure X)
    (R : ProbabilityMeasure X) (D : Set X) (o : X)
    (hfull : (R : Measure X) (D ∪ {o})ᶜ = 0)
    (S : Set (Set X)) (hS : IsPiSystem S)
    (hmeas : ∀ s ∈ S, MeasurableSet s) (ho : {o} ∈ S) (he : ∅ ∈ S)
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
  let T := s '' T₀
  let A : Set X := if o ∈ G then {o} else ∅
  let K₀ := T ∪ {A}
  have hAS : A ∈ S := by dsimp [A]; split <;> assumption
  have hKS : K₀ ⊆ S := by
    rintro t (⟨i,_,rfl⟩ | ht)
    · exact hsS i
    · rw [mem_singleton_iff.mp ht]; exact hAS
  have hc : K₀.Countable := (hcount.image s).union (countable_singleton A)
  have hT : ⋃ t ∈ T, t = G ∩ D := by
    refine Subset.antisymm (by simp [T]; grind) ?_
    have hcover : G ∩ D ⊆ ⋃ i, interior (s i) := by
      intro y hy
      exact mem_iUnion.mpr ⟨⟨y,hy⟩,mem_interior_iff_mem_nhds.2 (hs_nhds ⟨y,hy⟩)⟩
    apply hcover.trans
    rw [← hT₀]
    unfold T
    rw [biUnion_image]
    exact iUnion₂_mono fun i j => interior_subset
  have hA : A = G ∩ {o} := by
    ext z
    by_cases hz : o ∈ G <;> simp [A,hz] <;> aesop
  have hK : ⋃ t ∈ K₀, t = G ∩ (D ∪ {o}) := by
    rw [show K₀ = T ∪ {A} from rfl, biUnion_union, biUnion_singleton, hT,hA,inter_union_distrib_left]
  obtain ⟨f,hf⟩ := hc.exists_eq_range (show K₀.Nonempty from ⟨A,Or.inr rfl⟩)
  have hGeq : G ∩ (D ∪ {o}) = ⋃ n, f n := by rw [← hK,hf]; simp
  have hconv : Tendsto (fun i => R (accumulate f i)) atTop
    (nhds (R (⋃ i, f i))) := ProbabilityMeasure.tendsto_measure_iUnion_accumulate
  rw [← hGeq] at hconv
  obtain ⟨n,hn⟩ := ((tendsto_order.1 hconv).1 r hrt).exists
  let K := (Finset.range (n+1)).image f
  have hKsub : ∀ t ∈ K, t ∈ S := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact hKS (hf ▸ mem_range_self i)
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
  have hlimK := hS.tendsto_probabilityMeasure_biUnion hKsub hmeas hlim
  filter_upwards [(tendsto_order.1 hlimK).1 r hmass] with i hi
  exact hi.trans_le (ProbabilityMeasure.apply_mono _ hsub)
