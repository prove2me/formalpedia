-- Prove2me | solution 1 for WeylPolyhedra.Polyhedron.Supplement.finite_extreme_solutions
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:26:41.781977+00:00
-- url     : https://prove2.me/submissions/44e90075-af15-4ff3-b3e6-56f1e47094bb

import Mathlib
import Definitions.hex_c6.hex_fe.Def_WeylPolyhedra_Polyhedron_Duality

open WeylPolyhedra
open WeylPolyhedra.Polyhedron

/-- Weyl (1935), §3 I, p. 297: a finite system `S ⊆ ℝⁿ` of inequalities `a ⬝ᵥ ξ ≥ 0` has only
finitely many extreme solutions when positive multiples `ρ ξ` (`ρ > 0`) are regarded as the same
solution: there is a finite set `F` of extreme solutions such that every extreme solution is a
positive multiple of a member of `F`. -/
theorem solution {n : ℕ} (S : Finset (Fin n → ℝ)) :
    ∃ F : Finset (Fin n → ℝ), (∀ f ∈ F, IsExtremeSolution S f) ∧
      ∀ ξ : Fin n → ℝ, IsExtremeSolution S ξ → ∃ f ∈ F, ∃ ρ : ℝ, 0 < ρ ∧ ξ = ρ • f := by
        classical
        have hscale : ∀ (ξ : Fin n → ℝ) (c : ℝ), 0 < c → IsExtremeSolution S ξ →
            IsExtremeSolution S (c • ξ) := by
          rintro ξ c hc ⟨h1, h2, T, hT, hcard, hli, h0⟩
          refine ⟨?_, smul_ne_zero hc.ne' h2, T, hT, hcard, hli, ?_⟩
          · intro a ha
            rw [dotProduct_smul, smul_eq_mul]
            exact mul_nonneg hc.le (h1 a ha)
          · intro a ha
            rw [dotProduct_smul, h0 a ha, smul_zero]
        have hline : ∀ (T : Finset (Fin n → ℝ)), T.card = n - 1 →
            LinearIndependent ℝ (fun t : T => (t : Fin n → ℝ)) →
            ∀ g ξ : Fin n → ℝ, g ≠ 0 → (∀ a ∈ T, a ⬝ᵥ g = 0) → (∀ a ∈ T, a ⬝ᵥ ξ = 0) →
            ∃ c : ℝ, c • g = ξ := by
          intro T hcard hli g ξ hg hTg hTξ
          have hn : 0 < n := by
            rcases Nat.eq_zero_or_pos n with h | h
            · subst h
              exact absurd (Subsingleton.elim g 0) hg
            · exact h
          let A : Matrix T (Fin n) ℝ := Matrix.of (fun t : T => (t : Fin n → ℝ))
          have hrank : A.rank = n - 1 := by
            have h := LinearIndependent.rank_matrix (M := A) hli
            rw [h, Fintype.card_coe, hcard]
          have hsum := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
          have hker : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 1 := by
            have h' : Module.finrank ℝ (LinearMap.range A.mulVecLin) = n - 1 := hrank
            rw [h', Module.finrank_fin_fun] at hsum
            omega
          have hmem : ∀ v : Fin n → ℝ, (∀ a ∈ T, a ⬝ᵥ v = 0) → v ∈ LinearMap.ker A.mulVecLin := by
            intro v hv
            rw [LinearMap.mem_ker]
            funext t
            exact hv t t.2
          have hg' : (⟨g, hmem g hTg⟩ : LinearMap.ker A.mulVecLin) ≠ 0 := by
            intro h
            exact hg (congrArg Subtype.val h)
          obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hg').1 hker ⟨ξ, hmem ξ hTξ⟩
          exact ⟨c, congrArg Subtype.val hc⟩
        let P : Finset (Fin n → ℝ) → (Fin n → ℝ) → Prop := fun T f =>
          IsExtremeSolution S f ∧ ∀ a ∈ T, a ⬝ᵥ f = 0
        let g : Finset (Fin n → ℝ) → (Fin n → ℝ) := fun T =>
          if h : ∃ f, P T f then h.choose else 0
        refine ⟨(S.powerset.biUnion (fun T => {g T, -g T})).filter (fun f => IsExtremeSolution S f),
          ?_, ?_⟩
        · intro f hf
          exact (Finset.mem_filter.1 hf).2
        · intro ξ hξ
          obtain ⟨h1, h2, T, hT, hcard, hli, h0⟩ := id hξ
          have hex : ∃ f, P T f := ⟨ξ, hξ, h0⟩
          have hgT : P T (g T) := by
            have : g T = hex.choose := dif_pos hex
            rw [this]
            exact hex.choose_spec
          obtain ⟨c, hc⟩ := hline T hcard hli (g T) ξ hgT.1.2.1 hgT.2 h0
          rcases lt_trichotomy c 0 with hneg | hz | hpos
          · have hcinv : 0 < (-c)⁻¹ := inv_pos.2 (neg_pos.2 hneg)
            have heq : ξ = (-c) • (-g T) := by rw [← hc, neg_smul_neg]
            have heq2 : (-c)⁻¹ • ξ = -g T := by
              rw [heq, smul_smul, inv_mul_cancel₀ (neg_pos.2 hneg).ne', one_smul]
            refine ⟨-g T, ?_, -c, neg_pos.2 hneg, heq⟩
            rw [Finset.mem_filter, Finset.mem_biUnion]
            refine ⟨⟨T, Finset.mem_powerset.2 hT, by simp⟩, ?_⟩
            rw [← heq2]
            exact hscale ξ _ hcinv hξ
          · exfalso
            apply h2
            rw [← hc, hz, zero_smul]
          · refine ⟨g T, ?_, c, hpos, hc.symm⟩
            rw [Finset.mem_filter, Finset.mem_biUnion]
            exact ⟨⟨T, Finset.mem_powerset.2 hT, by simp⟩, hgT.1⟩
