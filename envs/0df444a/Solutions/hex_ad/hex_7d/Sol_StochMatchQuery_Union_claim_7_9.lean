-- Prove2me | solution 1 for StochMatchQuery.Union.claim_7_9
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:35:37.418689+00:00
-- url     : https://prove2.me/submissions/def3b209-0337-4d8e-b719-ed102fb09f1f

import Definitions.hex_89.hex_75.Def_StochMatchQuery_Union_Round
import Definitions.hex_0a.hex_4b.Def_StochMatchQuery_Union_Thresholds

section
open MeasureTheory ProbabilityTheory ProphetMatchingEFGT

namespace StochMatchQuery.Union
noncomputable section
open Classical

namespace Dev.C79

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem isMatching_mono {X Y : Realization G} (h : IsMatching G Y) (hs : X ⊆ Y) : IsMatching G X :=
  fun e he f hf hne v hv => h e (hs he) f (hs hf) hne v hv

theorem mem_vertices {S : Realization G} {e : Edge G} (he : e ∈ S) {v : V} (hv : v ∈ (e : Sym2 V)) :
    v ∈ vertices G S := by
  unfold vertices incident
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨e, by simp [he, hv]⟩

theorem exists_mem (e : Edge G) : ∃ v : V, v ∈ (e : Sym2 V) := by
  obtain ⟨⟨a, b⟩, hab⟩ := e
  exact ⟨a, by simp⟩

theorem union_matching {X Y : Realization G} (hX : IsMatching G X) (hY : IsMatching G Y)
    (hd : ∀ e ∈ X, ∀ f ∈ Y, ∀ v : V, v ∈ (f : Sym2 V) → v ∉ (e : Sym2 V)) :
    IsMatching G (X ∪ Y) := by
  intro e he f hf hne v hv
  rw [Finset.mem_union] at he hf
  rcases he with he | he <;> rcases hf with hf | hf
  · exact hX e he f hf hne v hv
  · intro hvf; exact hd e he f hf v hvf hv
  · intro hvf; exact hd f hf e he v hv hvf
  · exact hY e he f hf hne v hv

theorem weight_union {X Y : Realization G} (w : Edge G → ℝ)
    (hd : ∀ e ∈ X, ∀ f ∈ Y, ∀ v : V, v ∈ (f : Sym2 V) → v ∉ (e : Sym2 V)) :
    weightOf w (X ∪ Y) = weightOf w X + weightOf w Y := by
  unfold weightOf
  rw [Finset.sum_union]
  rw [Finset.disjoint_left]
  intro e heX heY
  obtain ⟨v, hv⟩ := exists_mem e
  exact hd e heX e heY v hv hv

theorem le_subsetOpt (w : Edge G → ℝ) (S M : Realization G) (hM : IsMatching G M) (hs : M ⊆ S) :
    weightOf w M ≤ subsetOpt G w S := by
  unfold subsetOpt
  apply Finset.le_sup' (weightOf w)
  simp [subsetMatchings, ProphetMatchingEFGT.matchings, hM, hs]

end Dev.C79

open Dev.C79 in
theorem chk_claim_7_9 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (p w : Edge G → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hp : ∀ e, 0 < p e ∧ p e ≤ 1) (s : Selector G w)
    (eps : ℝ) (heps : 0 < eps ∧ eps < 1) (i : ℕ) (hi : i < bandCount eps)
    (hband : W G p s (band G p s eps i) ≤ accuracy eps * W G p s Finset.univ)
    (ν : VertexLaw V) (alg : Realization G → ((v : V) → ν.carrier v) → Realization G)
    (r : ℕ) (H : CrucialGuarantee G p s ν alg eps i)
    (MN : AssemblySpace G r ν → Realization G)
    (hMN : ∀ z, IsMatching G (MN z) ∧ MN z ⊆ nonCrucial G p s eps i ∩ queriedRealization G s z.1.1 z.1.2 ∧
      ∀ e ∈ MN z, ∀ v, v ∈ (e : Sym2 V) → v ∈ assemblyAvailable G p s ν alg eps i z) :
    ∀ z : AssemblySpace G r ν,
      IsMatching G ((crucialMarked G p s ν alg eps i z ∩ querySet G s z.1.2) ∪ MN z) ∧
      (crucialMarked G p s ν alg eps i z ∩ querySet G s z.1.2) ∪ MN z ⊆ queriedRealization G s z.1.1 z.1.2 ∧
      subsetOpt G w (queriedRealization G s z.1.1 z.1.2) ≥
        weightOf w (crucialMarked G p s ν alg eps i z ∩ querySet G s z.1.2) + weightOf w (MN z) := by
  intro z
  have H1 := H.1 z.1.1 z.2.1
  obtain ⟨hsub, hmat⟩ := H1
  have hsubF : crucialRaw G p s ν alg eps i z ⊆ z.1.1 := fun e he => (Finset.mem_inter.1 (hsub he)).1
  obtain ⟨hMm, hMs, hMa⟩ := hMN z
  have hCm : crucialMarked G p s ν alg eps i z ⊆ crucialRaw G p s ν alg eps i z := by
    unfold crucialMarked markedMatching; exact Finset.filter_subset _ _
  have hX : IsMatching G (crucialMarked G p s ν alg eps i z ∩ querySet G s z.1.2) :=
    isMatching_mono hmat (fun e he => by
      have := hCm (Finset.mem_inter.1 he).1; exact this)
  have hd : ∀ e ∈ crucialMarked G p s ν alg eps i z ∩ querySet G s z.1.2, ∀ f ∈ MN z,
      ∀ v : V, v ∈ (f : Sym2 V) → v ∉ (e : Sym2 V) := by
    intro e he f hf v hvf hve
    have he1 := (Finset.mem_inter.1 he).1
    have hav := hMa f hf v hvf
    unfold crucialMarked markedMatching at he1
    rw [Finset.mem_filter] at he1
    have hm : z.2.2 v = false := he1.2 v hve
    have hv : v ∈ vertices G (crucialRaw G p s ν alg eps i z) := mem_vertices he1.1 hve
    unfold assemblyAvailable availableVertices at hav
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hav
    rcases hav with h | h
    · exact h hv
    · rw [hm] at h; exact Bool.false_ne_true h
  refine ⟨union_matching hX hMm hd, ?_, ?_⟩
  · intro e he
    rw [Finset.mem_union] at he
    rcases he with he | he
    · rw [Finset.mem_inter] at he
      unfold queriedRealization
      exact Finset.mem_inter.2 ⟨he.2, hsubF (hCm he.1)⟩
    · exact (Finset.mem_inter.1 (hMs he)).2
  · rw [ge_iff_le, ← weight_union w hd]
    apply le_subsetOpt w _ _ (union_matching hX hMm hd)
    intro e he
    rw [Finset.mem_union] at he
    rcases he with he | he
    · rw [Finset.mem_inter] at he
      unfold queriedRealization
      exact Finset.mem_inter.2 ⟨he.2, hsubF (hCm he.1)⟩
    · exact (Finset.mem_inter.1 (hMs he)).2

end
end StochMatchQuery.Union
end

theorem solution : type_of% @StochMatchQuery.Union.chk_claim_7_9 := @StochMatchQuery.Union.chk_claim_7_9
