-- Prove2me | solution 1 for LeblSCV.Dolbeault.smooth_cousin_I
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:26:17.57916+00:00
-- url     : https://prove2.me/submissions/0ed2a585-be17-40e5-8b7a-9983aa4b14f8

import Mathlib
import Definitions.hex_5c.hex_ec.Def_LeblSCV_Dolbeault_IsCousinISolvable

open scoped ContDiff
open LeblSCV.Dolbeault Set Function Topology TopologicalSpace
open scoped Manifold

theorem solution {n : ℕ} {I : Type} (U : Set (Fin n → ℂ)) (hU : IsOpen U)
    (V : I → Set (Fin n → ℂ)) (hV : IsOpenCovering U V)
    (h : I → I → (Fin n → ℂ) → ℂ) (hsmooth : ∀ i j, ContDiffOn ℝ ∞ (h i j) (V i ∩ V j))
    (hcoc : IsCousinICocycle V h) :
    ∃ f : I → (Fin n → ℂ) → ℂ, (∀ i, ContDiffOn ℝ ∞ (f i) (V i)) ∧
      ∀ i j, ∀ z ∈ V i ∩ V j, h i j z = f i z - f j z := by
  classical
  change (∀ i, IsOpen (V i)) ∧ (⋃ i, V i) = U at hV
  unfold IsCousinICocycle at hcoc
  let O : Opens (Fin n → ℂ) := ⟨U,hU⟩
  let _ : LocallyCompactSpace O := hU.locallyCompactSpace
  let W := fun i => (Subtype.val : O → Fin n → ℂ) ⁻¹' V i
  have hsub (i : I) : V i ⊆ U := hV.2 ▸ subset_iUnion V i
  have hcover : univ ⊆ ⋃ i, W i := by
    intro x _
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hV.2.symm ▸ x.property : x.val ∈ ⋃ i, V i)
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, Fin n → ℂ)) isClosed_univ W (fun i => (hV.1 i).preimage continuous_subtype_val) hcover
  let g (i : I) (x : O) : ℂ := ∑ᶠ k, ρ k x • h i k x
  let f (i : I) (z : Fin n → ℂ) : ℂ := if hz : z ∈ U then g i ⟨z,hz⟩ else 0
  refine ⟨f, ?_, ?_⟩
  · intro i z hz
    let x : O := ⟨z,hsub i hz⟩
    have hg : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℂ) ∞ (g i) x := by
      apply ρ.contMDiffAt_finsum
      intro k hk
      apply contMDiffAt_subtype_iff.mpr
      apply contMDiffAt_iff_contDiffAt.mpr
      exact (hsmooth i k).contDiffAt (((hV.1 i).inter (hV.1 k)).mem_nhds ⟨hz,hρ k hk⟩)
    have heq : (fun y : O => f i y.val) = g i := funext fun y => dif_pos y.property
    rw [← heq] at hg
    exact (contMDiffAt_iff_contDiffAt.mp (contMDiffAt_subtype_iff.mp hg)).contDiffWithinAt
  · intro i j z hz
    let x : O := ⟨z,hsub i hz.1⟩
    change h i j z = (if _ : z ∈ U then _ else _) - (if _ : z ∈ U then _ else _)
    simp only [dif_pos (hsub i hz.1)]
    change h i j z = (∑ᶠ k, ρ k x • h i k x.val) - (∑ᶠ k, ρ k x • h j k x.val)
    rw [← ρ.sum_finsupport_smul_eq_finsum x (fun k y => h i k y.val), ← ρ.sum_finsupport_smul_eq_finsum x (fun k y => h j k y.val), ← Finset.sum_sub_distrib]
    calc
      h i j z = (∑ k ∈ ρ.finsupport x, ρ k x) • h i j z := by rw [ρ.sum_finsupport x (mem_univ x),one_smul]
      _ = _ := by
        rw [Finset.sum_smul]
        apply Finset.sum_congr rfl
        intro k hk
        rw [← smul_sub]
        congr 1
        have hxk : z ∈ V k := hρ k (subset_tsupport _ ((ρ.mem_finsupport x).mp hk))
        linear_combination (hcoc.2 i j k z ⟨hz,hxk⟩) - (hcoc.1 k i z ⟨hxk,hz.1⟩)
