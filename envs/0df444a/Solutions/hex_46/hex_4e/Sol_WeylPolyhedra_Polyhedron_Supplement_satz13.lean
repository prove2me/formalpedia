-- Prove2me | solution 1 for WeylPolyhedra.Polyhedron.Supplement.satz13
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:27:33.164418+00:00
-- url     : https://prove2.me/submissions/f4a6280e-3d45-4bb8-a182-4c2ff3dbb4c0

import Mathlib
import Definitions.hex_63.hex_d8.Def_WeylPolyhedra_Shared_Representable

open WeylPolyhedra

/-- Weyl (1935), §3 V, p. 301, Satz 13: the intersection of two convex pyramids is again a
convex pyramid. A convex pyramid is read as the set of points representable (nonnegative linear
combinations) by a finite point system — by p. 300 equivalently the region of finitely many
homogeneous inequalities. For any finite `S₁, S₂ ⊆ ℝⁿ` there is a finite `T ⊆ ℝⁿ` whose
pyramid is the intersection of the pyramids of `S₁` and `S₂`. No non-degeneracy is required of
`S₁, S₂` or `T` (with it the statement would be false: see the natural-language statement). -/
theorem solution {n : ℕ} (S₁ S₂ : Finset (Fin n → ℝ)) :
    ∃ T : Finset (Fin n → ℝ),
      {x | Shared.Representable S₁ x} ∩ {x | Shared.Representable S₂ x} =
        {x | Shared.Representable T x} := by
          classical
          have bridge : ∀ (S : Finset (Fin n → ℝ)) (x : Fin n → ℝ),
              Shared.Representable S x ↔ x ∈ Submodule.span NNReal (S : Set (Fin n → ℝ)) := by
            intro S x
            rw [Submodule.mem_span_finset]
            constructor
            · rintro ⟨c, hc, rfl⟩
              refine ⟨fun s => if s ∈ S then Real.toNNReal (c s) else 0, ?_, ?_⟩
              · intro s hs
                by_contra h
                rw [Finset.mem_coe] at h
                exact hs (by simp [h])
              · refine Finset.sum_congr rfl (fun s hs => ?_)
                simp [hs, NNReal.smul_def, Real.coe_toNNReal _ (hc s hs)]
            · rintro ⟨f, -, hf⟩
              refine ⟨fun s => (f s : ℝ), fun s _ => (f s).2, ?_⟩
              rw [← hf]
              refine Finset.sum_congr rfl (fun s _ => ?_)
              simp [NNReal.smul_def]
          set U := S₁.disjSum S₂ with hU
          let Feas : ((Fin n → ℝ) ⊕ (Fin n → ℝ) → ℝ) → Prop := fun c =>
            (∀ u ∈ U, 0 ≤ c u) ∧ ∑ s ∈ S₁, c (Sum.inl s) • s = ∑ s ∈ S₂, c (Sum.inr s) • s
          let F : ((Fin n → ℝ) ⊕ (Fin n → ℝ) → ℝ) → (Fin n → ℝ) := fun c =>
            ∑ s ∈ S₁, c (Sum.inl s) • s
          let supp : ((Fin n → ℝ) ⊕ (Fin n → ℝ) → ℝ) → Finset ((Fin n → ℝ) ⊕ (Fin n → ℝ)) :=
            fun c => U.filter (fun u => c u ≠ 0)
          let g : Finset ((Fin n → ℝ) ⊕ (Fin n → ℝ)) → (Fin n → ℝ) := fun I =>
            if h : ∃ c, Feas c ∧ supp c = I then F h.choose else 0
          let T := U.powerset.image g
          have gmem : ∀ I, g I ∈ Submodule.span NNReal (S₁ : Set (Fin n → ℝ)) ∧
              g I ∈ Submodule.span NNReal (S₂ : Set (Fin n → ℝ)) := by
            intro I
            simp only [g]
            split_ifs with h
            · obtain ⟨⟨hpos, heq⟩, -⟩ := h.choose_spec
              constructor
              · rw [← bridge]
                exact ⟨fun s => h.choose (Sum.inl s), fun s hs => hpos _ (by simp [U, hs]), rfl⟩
              · rw [← bridge]
                exact ⟨fun s => h.choose (Sum.inr s), fun s hs => hpos _ (by simp [U, hs]), heq⟩
            · exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
          have zero_case : ∀ c, supp c = ∅ → F c = 0 := by
            intro c h0
            apply Finset.sum_eq_zero
            intro s hs
            have : c (Sum.inl s) = 0 := by
              by_contra hne
              have : Sum.inl s ∈ supp c := by simp [supp, U, hs, hne]
              rw [h0] at this; simp at this
            simp [this]
          have key : ∀ k : ℕ, ∀ c, Feas c → (supp c).card ≤ k →
              F c ∈ Submodule.span NNReal (T : Set (Fin n → ℝ)) := by
            intro k
            induction k with
            | zero =>
              intro c hc hk
              rw [zero_case c (Finset.card_eq_zero.mp (Nat.le_zero.mp hk))]
              exact Submodule.zero_mem _
            | succ k ih =>
              intro c hc hk
              by_cases hI : supp c = ∅
              · rw [zero_case c hI]; exact Submodule.zero_mem _
              have hex : ∃ e, Feas e ∧ supp e = supp c := ⟨c, hc, rfl⟩
              obtain ⟨he, hse⟩ := hex.choose_spec
              set e := hex.choose with he_def
              have hgI : g (supp c) = F e := by simp only [g, dif_pos hex]; rfl
              have hgT : F e ∈ T := by
                rw [← hgI]
                exact Finset.mem_image_of_mem g (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
              have hne : (supp c).Nonempty := Finset.nonempty_iff_ne_empty.mpr hI
              obtain ⟨u₀, hu₀, hu₀t⟩ := Finset.exists_mem_eq_inf' hne (fun u => c u / e u)
              set t := (supp c).inf' hne (fun u => c u / e u) with ht
              have hcpos : ∀ u ∈ supp c, 0 < c u := by
                intro u hu
                simp only [supp, Finset.mem_filter] at hu
                exact lt_of_le_of_ne (hc.1 u hu.1) (Ne.symm hu.2)
              have hepos : ∀ u ∈ supp c, 0 < e u := by
                intro u hu
                rw [← hse] at hu
                simp only [supp, Finset.mem_filter] at hu
                exact lt_of_le_of_ne (he.1 u hu.1) (Ne.symm hu.2)
              have htpos : 0 < t := by rw [hu₀t]; exact div_pos (hcpos _ hu₀) (hepos _ hu₀)
              have htle : ∀ u ∈ supp c, t * e u ≤ c u := fun u hu => by
                have : t ≤ c u / e u := Finset.inf'_le _ hu
                rwa [le_div_iff₀ (hepos u hu)] at this
              have hezero : ∀ u ∈ U, u ∉ supp c → e u = 0 ∧ c u = 0 := by
                intro u hU hu
                constructor
                · rw [← hse] at hu
                  simp only [supp, Finset.mem_filter, not_and, not_not] at hu
                  exact hu hU
                · simp only [supp, Finset.mem_filter, not_and, not_not] at hu
                  exact hu hU
              let c' : (Fin n → ℝ) ⊕ (Fin n → ℝ) → ℝ := fun u => c u - t * e u
              have hc'feas : Feas c' := by
                refine ⟨?_, ?_⟩
                · intro u hu
                  by_cases hus : u ∈ supp c
                  · have := htle u hus
                    simp only [c']; linarith
                  · obtain ⟨h1, h2⟩ := hezero u hu hus
                    simp [c', h1, h2]
                · simp only [c', sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum]
                  rw [hc.2, he.2]
              have hsupp' : supp c' ⊆ (supp c).erase u₀ := by
                intro u hu
                simp only [supp, Finset.mem_filter, c'] at hu
                rw [Finset.mem_erase]
                by_cases hus : u ∈ supp c
                · refine ⟨?_, hus⟩
                  rintro rfl
                  apply hu.2
                  rw [hu₀t]
                  have := (hepos _ hus).ne'
                  field_simp
                  ring
                · exfalso
                  obtain ⟨h1, h2⟩ := hezero u hu.1 hus
                  apply hu.2
                  simp [h1, h2]
              have hcard : (supp c').card ≤ k := by
                have := Finset.card_le_card hsupp'
                rw [Finset.card_erase_of_mem hu₀] at this
                omega
              have hF : F c = F c' + t • F e := by
                simp only [F, c', sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum]
                abel
              rw [hF]
              refine Submodule.add_mem _ (ih c' hc'feas hcard) ?_
              have : t • F e = (⟨t, htpos.le⟩ : NNReal) • F e := rfl
              rw [this]
              exact Submodule.smul_mem _ _ (Submodule.subset_span hgT)
          refine ⟨T, ?_⟩
          ext x
          simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
          constructor
          · rintro ⟨h1, h2⟩
            obtain ⟨c₁, hc₁, rfl⟩ := h1
            obtain ⟨c₂, hc₂, h12⟩ := h2
            let c : (Fin n → ℝ) ⊕ (Fin n → ℝ) → ℝ := Sum.elim c₁ c₂
            have hc : Feas c := by
              refine ⟨?_, h12⟩
              intro u hu
              rcases u with s | s
              · simp only [U, Finset.inl_mem_disjSum] at hu
                exact hc₁ s hu
              · simp only [U, Finset.inr_mem_disjSum] at hu
                exact hc₂ s hu
            rw [bridge]
            exact key _ c hc le_rfl
          · intro hx
            rw [bridge] at hx
            have hT : ∀ (S : Finset (Fin n → ℝ)), (∀ I, g I ∈ Submodule.span NNReal (S : Set _)) →
                x ∈ Submodule.span NNReal (S : Set (Fin n → ℝ)) := by
              intro S hS
              refine Submodule.span_le.mpr ?_ hx
              intro y hy
              simp only [T, Finset.coe_image, Set.mem_image] at hy
              obtain ⟨I, -, rfl⟩ := hy
              exact hS I
            rw [bridge, bridge]
            exact ⟨hT S₁ (fun I => (gmem I).1), hT S₂ (fun I => (gmem I).2)⟩
