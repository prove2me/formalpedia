-- Prove2me | solution 1 for CombOpt.MatchingPolytope.corollary_6_19
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:18:13.333946+00:00
-- url     : https://prove2.me/submissions/4da3798c-3fad-470c-b757-209d3e79cdfc

import Mathlib
import Definitions.hex_f0.hex_47.Def_CombOpt_MatchingPolytope_IsValid
import Definitions.hex_a8.hex_18.Def_CombOpt_MatchingPolytope_IsSupportingHyperplane
import Definitions.hex_5f.hex_4a.Def_CombOpt_MatchingPolytope_IsFace
import Definitions.hex_d5.hex_2e.Def_CombOpt_MatchingPolytope_IsProperFace
import Definitions.hex_9a.hex_6f.Def_CombOpt_MatchingPolytope_IsFacet
import Definitions.hex_4a.hex_a7.Def_CombOpt_MatchingPolytope_inducedFace
import Definitions.hex_98.hex_72.Def_CombOpt_MatchingPolytope_systemSol

open Set Filter Topology CombOpt.MatchingPolytope
open scoped Matrix

theorem solution {ι : Type*} [Fintype ι] {p q : ℕ} (A' : Fin p → ι → ℝ) (b' : Fin p → ℝ)
    (A : Fin q → ι → ℝ) (b : Fin q → ℝ) :
    ∃ g : {F : Set (ι → ℝ) // IsFacet (systemSol A' b' A b) F} → Fin q,
      Function.Injective g ∧ ∀ F, F.1 = inducedFace (systemSol A' b' A b) (A (g F)) (b (g F)) := by
  classical
  let P := systemSol A' b' A b
  have row (F : Set (ι → ℝ)) (hF : IsFacet P F) : ∃ j, F = inducedFace P (A j) (b j) := by
    obtain ⟨⟨hface,hne,hproper⟩,hmax⟩ := hF
    rcases hface with h | h | ⟨w,t,⟨_,hvalid,_⟩,hF⟩
    · exact (hne.ne_empty h).elim
    · exact (hproper h).elim
    have sub : F ⊆ P := hF ▸ inter_subset_left
    have hv {x} (hx : x ∈ F) : w ⬝ᵥ x = t := (hF ▸ hx : x ∈ P ∩ {x | w ⬝ᵥ x = t}).2
    have mid (x y : ι → ℝ) (c : ι → ℝ) :
        c ⬝ᵥ ((1/2 : ℝ) • (x+y)) = (c ⬝ᵥ x + c ⬝ᵥ y)/2 := by
      rw [dotProduct_smul,dotProduct_add,smul_eq_mul]; ring
    have gather (s : Finset (Fin q)) : ∃ x ∈ F, ∀ j ∈ s,
        (∃ z ∈ F, A j ⬝ᵥ z < b j) → A j ⬝ᵥ x < b j := by
      induction s using Finset.induction_on with
      | empty => exact ⟨hne.choose,hne.choose_spec,by simp⟩
      | @insert k s hk ih =>
        obtain ⟨x,hx,hxs⟩ := ih
        by_cases hh : ∃ z ∈ F, A k ⬝ᵥ z < b k
        · obtain ⟨y,hy,hylt⟩ := hh
          refine ⟨(1/2 : ℝ) • (x+y),hF.symm ▸ ⟨⟨?_,?_⟩,?_⟩,?_⟩
          · intro j; rw [mid,(sub hx).1 j,(sub hy).1 j]; ring
          · intro j; rw [mid]; linarith [(sub hx).2 j,(sub hy).2 j]
          · change w ⬝ᵥ _ = t; rw [mid,hv hx,hv hy]; ring
          · intro j hj he; rw [mid]; rcases Finset.mem_insert.mp hj with rfl | hj
            · linarith [(sub hx).2 j]
            · linarith [hxs j hj he,(sub hy).2 j]
        · refine ⟨x,hx,?_⟩; intro j hj he
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact (hh he).elim
          · exact hxs j hj he
    obtain ⟨x,hx,hslack⟩ := gather Finset.univ
    obtain ⟨y,hy,hyF⟩ := Set.not_subset.mp (fun h : P ⊆ F => hproper (sub.antisymm h))
    have hwy : w ⬝ᵥ y < t := lt_of_le_of_ne (hvalid hy) (fun e => hyF (hF.symm ▸ ⟨hy,e⟩))
    have witness : ∃ j, A j ⬝ᵥ x = b j ∧ A j ⬝ᵥ y < b j := by
      by_contra! no
      have along (c : ι → ℝ) (u : ℝ) : c ⬝ᵥ (x + u • (x-y)) = c ⬝ᵥ x + u * (c ⬝ᵥ x - c ⬝ᵥ y) := by rw [dotProduct_add,dotProduct_smul,dotProduct_sub,smul_eq_mul]
      have eventual : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ j, A j ⬝ᵥ (x + u • (x-y)) ≤ b j := by
        apply eventually_all.mpr; intro j
        by_cases he : A j ⬝ᵥ x = b j
        · have hey := le_antisymm (hy.2 j) (no j he)
          exact Eventually.of_forall fun u => by simp [along,he,hey]
        · have hs := lt_of_le_of_ne ((sub hx).2 j) he
          have tend : Tendsto (fun u : ℝ => A j ⬝ᵥ x + u * (A j ⬝ᵥ x - A j ⬝ᵥ y)) (𝓝[>] 0) (𝓝 (A j ⬝ᵥ x)) := by
            have hc : Continuous (fun u : ℝ => A j ⬝ᵥ x + u * (A j ⬝ᵥ x - A j ⬝ᵥ y)) := continuous_const.add (continuous_id.mul continuous_const)
            simpa only [zero_mul, add_zero] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
          exact (tend.eventually_lt_const hs).mono fun u hu => (along (A j) u).symm ▸ hu.le
      obtain ⟨u,hu,hu0⟩ := (eventual.and (self_mem_nhdsWithin : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u)).exists
      have hP : x + u • (x-y) ∈ P := ⟨fun j => by simp [along,(sub hx).1 j,hy.1 j],hu⟩
      have bad : w ⬝ᵥ (x + u • (x-y)) ≤ t := hvalid hP
      rw [along,hv hx] at bad
      nlinarith [mul_pos hu0 (sub_pos.mpr hwy)]
    obtain ⟨j,hj,hjy⟩ := witness
    have incl : F ⊆ inducedFace P (A j) (b j) := by
      intro z hz; refine ⟨sub hz,?_⟩; by_contra h
      exact (hslack j (Finset.mem_univ _) ⟨z,hz,lt_of_le_of_ne ((sub hz).2 j) h⟩).ne hj
    have hAj : A j ≠ 0 := by intro h; simp [h] at hj hjy; linarith
    have proper : IsProperFace P (inducedFace P (A j) (b j)) := by
      refine ⟨Or.inr (Or.inr ⟨A j,b j,⟨hAj,fun z hz => hz.2 j,⟨x,sub hx,hj⟩⟩,rfl⟩),⟨x,sub hx,hj⟩,?_⟩
      intro eq; exact hjy.ne ((show y ∈ inducedFace P (A j) (b j) from eq.symm ▸ hy).2)
    exact ⟨j,(hmax _ proper incl).symm⟩
  let g (F : {F : Set (ι → ℝ) // IsFacet P F}) := (row F.1 F.2).choose
  have hg (F : {F : Set (ι → ℝ) // IsFacet P F}) : F.1 = inducedFace P (A (g F)) (b (g F)) := (row F.1 F.2).choose_spec
  exact ⟨g,fun F G h => Subtype.ext ((hg F).trans ((congrArg (fun j => inducedFace P (A j) (b j)) h).trans (hg G).symm)),hg⟩
