-- Prove2me | solution 1 for CombOpt.MatchingPolytope.theorem_6_10
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:23:07.518471+00:00
-- url     : https://prove2.me/submissions/1437dcc7-0a29-46a0-bafb-1e45ab6ca8b7

import Mathlib
import Definitions.hex_61.hex_d4.Def_CombOpt_MatchingPolytope_IsPolyhedron
import Definitions.hex_2c.hex_f8.Def_CombOpt_MatchingPolytope_IsPolytope
import Definitions.hex_f0.hex_47.Def_CombOpt_MatchingPolytope_IsValid
import Definitions.hex_a8.hex_18.Def_CombOpt_MatchingPolytope_IsSupportingHyperplane
import Definitions.hex_5f.hex_4a.Def_CombOpt_MatchingPolytope_IsFace
import Definitions.hex_b6.hex_be.Def_CombOpt_MatchingPolytope_IsVertex

open Set Filter Topology CombOpt.MatchingPolytope
open scoped Matrix

theorem solution {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) (hP : IsPolytope P) :
    {v | IsVertex P v}.Finite ∧ P = convexHull ℝ {v | IsVertex P v} := by
  classical
  obtain ⟨⟨m,A,b,hP⟩,l,u,hbounds⟩ := hP
  have mem {x} : x ∈ P ↔ ∀ i, A i ⬝ᵥ x ≤ b i := by rw [hP]; rfl
  let active (x : ι → ℝ) := Finset.univ.filter (fun i => A i ⬝ᵥ x = b i)
  have unique {x} (hx : x ∈ P.extremePoints ℝ) {y} (hy : y ∈ P)
      (he : ∀ i ∈ active x, A i ⬝ᵥ y = b i) : y = x := by
    have hxP := mem.mp hx.1
    have hrow (i : Fin m) (t : ℝ) : A i ⬝ᵥ (x + t • (x-y)) = A i ⬝ᵥ x + t * (A i ⬝ᵥ x - A i ⬝ᵥ y) := by rw [dotProduct_add,dotProduct_smul,dotProduct_sub,smul_eq_mul]
    have eventual : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, A i ⬝ᵥ (x + t • (x-y)) ≤ b i := by
      apply eventually_all.mpr; intro i
      by_cases eq : A i ⬝ᵥ x = b i
      · have eq' := he i (by simp [active,eq]); exact Eventually.of_forall fun t => by simp [hrow,eq,eq']
      · have hs := lt_of_le_of_ne (hxP i) eq
        have hc : Continuous (fun t : ℝ => A i ⬝ᵥ x + t * (A i ⬝ᵥ x - A i ⬝ᵥ y)) := continuous_const.add (continuous_id.mul continuous_const)
        have ht : Tendsto (fun t : ℝ => A i ⬝ᵥ x + t * (A i ⬝ᵥ x - A i ⬝ᵥ y)) (𝓝[>] 0) (𝓝 (A i ⬝ᵥ x)) := by simpa only [zero_mul,add_zero] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        exact (ht.eventually_lt_const hs).mono fun t h => (hrow i t).symm ▸ h.le
    obtain ⟨t,ht,ht0⟩ := (eventual.and (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)).exists
    apply hx.2 hy (mem.mpr ht)
    refine ⟨t/(1+t),1/(1+t), by positivity, by positivity, ?_, ?_⟩
    · field_simp; ring
    · ext j; simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; field_simp; ring
  have finite : (P.extremePoints ℝ).Finite := by
    apply Set.Finite.of_finite_image (f := active) (Set.toFinite _)
    intro x hx y hy hxy
    exact unique hy hx.1 (fun i hi => (Finset.mem_filter.mp (hxy.symm ▸ hi : i ∈ active x)).2)
  have vertices : {x | IsVertex P x} = P.extremePoints ℝ := by
    ext x; constructor
    · rintro ⟨hx,hface⟩
      refine mem_extremePoints_iff_left.mpr ⟨hx,?_⟩
      intro y hy z hz hseg
      rcases hface with h | h | ⟨w,t,⟨_,hv,_⟩,h⟩
      · exact ((Set.singleton_nonempty x).ne_empty h).elim
      · exact (h.symm ▸ hy : y ∈ ({x} : Set (ι → ℝ)))
      · obtain ⟨c,d,hc,hd,hcd,heq⟩ := hseg
        have hxt : w ⬝ᵥ x = t := (h ▸ (mem_singleton x) : x ∈ P ∩ {z | w ⬝ᵥ z = t}).2
        have hlin := congrArg (fun z => w ⬝ᵥ z) heq
        simp only [dotProduct_add,dotProduct_smul,smul_eq_mul] at hlin
        rw [hxt] at hlin
        have hyt : w ⬝ᵥ y = t := by
          apply le_antisymm (hv hy); by_contra! bad
          nlinarith [mul_pos hc (sub_pos.mpr bad),mul_nonneg hd.le (sub_nonneg.mpr (hv hz)),congrArg (fun r : ℝ => r*t) hcd]
        exact (h.symm ▸ (show y ∈ P ∩ {z | w ⬝ᵥ z = t} from ⟨hy,hyt⟩) : y ∈ ({x} : Set (ι → ℝ)))
    · intro hx
      refine ⟨hx.1,?_⟩
      let w := ∑ i ∈ active x, A i
      let t := ∑ i ∈ active x, b i
      have valid : IsValid P w t := fun z hz => by change (∑ i ∈ active x, A i) ⬝ᵥ z ≤ _; rw [sum_dotProduct]; exact Finset.sum_le_sum fun i _ => mem.mp hz i
      have tight : w ⬝ᵥ x = t := by change (∑ i ∈ active x, A i) ⬝ᵥ x = _; rw [sum_dotProduct]; exact Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
      have face : ({x} : Set (ι → ℝ)) = P ∩ {z | w ⬝ᵥ z = t} := by
        ext z; constructor
        · rintro rfl; exact ⟨hx.1,tight⟩
        · rintro ⟨hz,hz'⟩
          apply unique hx hz
          apply (Finset.sum_eq_sum_iff_of_le fun i (_ : i ∈ active x) => mem.mp hz i).mp
          simpa only [w,t,sum_dotProduct,mem_setOf_eq] using hz'
      by_cases hw : w = 0
      · right; left; rw [face]; apply Set.inter_eq_left.mpr; intro z hz; change w ⬝ᵥ z = t; simpa [hw] using tight
      · exact Or.inr (Or.inr ⟨w,t,⟨hw,valid,⟨x,hx.1,tight⟩⟩,face⟩)
  have closed : IsClosed P := by
    have hi : P = ⋂ i, {x | A i ⬝ᵥ x ≤ b i} := by ext x; simp [mem,Set.mem_iInter]
    rw [hi]; exact isClosed_iInter fun i => isClosed_le (continuous_const.dotProduct continuous_id) continuous_const
  have comp : IsCompact P := isCompact_Icc.of_isClosed_subset closed (fun x hx => hbounds x hx)
  have conv : Convex ℝ P := by
    intro x hx y hy c d hc hd hcd; apply mem.mpr; intro i; rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    nlinarith [mul_nonneg hc (sub_nonneg.mpr (mem.mp hx i)),mul_nonneg hd (sub_nonneg.mpr (mem.mp hy i)),congrArg (fun r : ℝ => r * b i) hcd]
  rw [vertices]
  exact ⟨finite, ((finite.isClosed_convexHull ℝ).closure_eq.symm.trans (closure_convexHull_extremePoints comp conv)).symm⟩
