-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_5_4_structure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:49:24.986641+00:00
-- url     : https://prove2.me/submissions/ee9184ea-68b7-4fd3-9844-6ab02816f51c

import Mathlib
import Definitions.hex_6b.hex_16.Def_CarbonPricingTraffic_EdgeStatePoly
import Theorems.hex_cc.hex_48.Thm_CarbonPricingTraffic_lemma_5_3
import Theorems.hex_5f.hex_00.Thm_LinearOptimization_polyhedron_projection


namespace CarbonPricingTraffic.L54

open PANetwork Matrix

variable {N : PANetwork}

abbrev Sp (N : PANetwork) : Type := N.PFlow × (Fin N.nI → Fin N.nV → ℝ) × ℝ

/-- The projection of a polyhedron of `Sp N` to the price coordinate is closed. -/
theorem proj_closed {ι : Type} [Fintype ι] (A : ι → Sp N →ₗ[ℝ] ℝ) (b : ι → ℝ) :
    IsClosed {t : ℝ | ∃ x π, ∀ r, A r ((x, π, t) : Sp N) ≤ b r} := by
  classical
  let κ := (Σ i : Fin N.nI, N.SPath i) ⊕ (Fin N.nI × Fin N.nV)
  let k := Fintype.card κ
  let eκ : κ ≃ Fin k := Fintype.equivFin κ
  let m := Fintype.card ι
  let eι : ι ≃ Fin m := Fintype.equivFin ι
  let L : (Fin (1 + k) → ℝ) →ₗ[ℝ] Sp N :=
    { toFun := fun w => (fun ip => w (Fin.natAdd 1 (eκ (Sum.inl ip))),
        fun i v => w (Fin.natAdd 1 (eκ (Sum.inr (i, v)))), w (Fin.castAdd k 0))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let A' : Matrix (Fin m) (Fin (1 + k)) ℝ := fun r c => -(A (eι.symm r) (L (Pi.single c 1)))
  let b' : Fin m → ℝ := fun r => -(b (eι.symm r))
  have hmul : ∀ w r, (A' *ᵥ w) r = -(A (eι.symm r) (L w)) := by
    intro w r
    conv_rhs => rw [pi_eq_sum_univ w, map_sum, map_sum]
    simp only [Matrix.mulVec, dotProduct, A', map_smul, smul_eq_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [show (fun j => if c = j then (1 : ℝ) else 0) = Pi.single c 1 from by
      ext j; simp [Pi.single_apply, eq_comm]]
    ring
  have hpoly : ∀ w, w ∈ LinearOptimization.polyhedron A' b' ↔ ∀ r, A r (L w) ≤ b r := by
    intro w
    simp only [LinearOptimization.polyhedron, Set.mem_setOf_eq, Pi.le_def, hmul, b', neg_le_neg_iff]
    constructor
    · intro h r; simpa using h (eι r)
    · intro h r; exact h _
  have hset : {t : ℝ | ∃ x π, ∀ r, A r ((x, π, t) : Sp N) ≤ b r} =
      (fun t : ℝ => (![t] : Fin 1 → ℝ)) ⁻¹'
        {x : Fin 1 → ℝ | ∃ y : Fin k → ℝ, Fin.append x y ∈ LinearOptimization.polyhedron A' b'} := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_preimage, hpoly]
    constructor
    · rintro ⟨x, π, h⟩
      refine ⟨fun j => Sum.elim x (fun iv => π iv.1 iv.2) (eκ.symm j), fun r => ?_⟩
      have hL : L (Fin.append ![t] fun j => Sum.elim x (fun iv => π iv.1 iv.2) (eκ.symm j)) =
          (x, π, t) := by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · funext ip; simp [L, Fin.append_right]
        · funext i v; simp [L, Fin.append_right]
        · simp [L, Fin.append_left]
      rw [hL]; exact h r
    · rintro ⟨y, h⟩
      refine ⟨(L (Fin.append ![t] y)).1, (L (Fin.append ![t] y)).2.1, fun r => ?_⟩
      convert h r using 3
      simp [L, Fin.append_left]
  obtain ⟨m'', A'', b'', hproj⟩ := LinearOptimization.polyhedron_projection (n := 1) A' b'
  rw [hset, hproj]
  refine IsClosed.preimage (continuous_pi fun i => ?_) ?_
  · fin_cases i; simp; exact continuous_id'
  · exact isClosed_le continuous_const ((Matrix.mulVecLin A'').continuous_of_finiteDimensional)

end CarbonPricingTraffic.L54

open CarbonPricingTraffic CarbonPricingTraffic.L54 PANetwork in
theorem solution (N : PANetwork) (hN : N.WellFormed) (S : Finset (Fin N.nI × Fin N.nE))
    (ℓ : Fin N.nE → Fin (N.K + 1)) :
    (∀ t ∈ N.stateInterval hN S ℓ, ∃ x π, (x, π, t) ∈ N.statePoly hN S ℓ ∧ x ∈ N.WEq hN t) ∧
    ((N.stateInterval hN S ℓ).Nonempty →
      ∃ lo ∈ N.stateInterval hN S ℓ,
        N.stateInterval hN S ℓ = Set.Ici lo ∨
          ∃ hi ∈ N.stateInterval hN S ℓ, N.stateInterval hN S ℓ = Set.Icc lo hi) ∧
    (∀ (x₁ x₂ : N.PFlow) (π₁ π₂ : Fin N.nI → Fin N.nV → ℝ) (t₁ t₂ : ℝ),
      (x₁, π₁, t₁) ∈ N.statePoly hN S ℓ → (x₂, π₂, t₂) ∈ N.statePoly hN S ℓ →
        ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
          θ • x₁ + (1 - θ) • x₂ ∈ N.WEq hN (θ * t₁ + (1 - θ) * t₂)) := by
  obtain ⟨⟨ι, hι, A, b, hP⟩, h2, -⟩ := CarbonPricingTraffic.lemma_5_3 N hN S ℓ
  have hPconv : Convex ℝ (N.statePoly hN S ℓ) := by
    rw [hP, show {z | ∀ k, A k z ≤ b k} = ⋂ k, {z | A k z ≤ b k} by ext; simp]
    exact convex_iInter fun k => convex_halfSpace_le (A k).isLinear (b k)
  have hcomb : ∀ (x₁ x₂ : N.PFlow) (π₁ π₂ : Fin N.nI → Fin N.nV → ℝ) (t₁ t₂ : ℝ),
      (x₁, π₁, t₁) ∈ N.statePoly hN S ℓ → (x₂, π₂, t₂) ∈ N.statePoly hN S ℓ →
        ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
          (θ • x₁ + (1 - θ) • x₂, θ • π₁ + (1 - θ) • π₂, θ * t₁ + (1 - θ) * t₂) ∈
            N.statePoly hN S ℓ := by
    intro x₁ x₂ π₁ π₂ t₁ t₂ h₁ h₂ θ h0 h1
    have := @hPconv _ h₁ _ h₂ θ (1 - θ) h0 (by linarith) (by ring)
    simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using this
  refine ⟨fun t ⟨x, π, h⟩ => ⟨x, π, h, (h2 x π t h).1⟩, fun hne => ?_,
    fun x₁ x₂ π₁ π₂ t₁ t₂ h₁ h₂ θ h0 h1 =>
      (h2 _ _ _ (hcomb x₁ x₂ π₁ π₂ t₁ t₂ h₁ h₂ θ h0 h1)).1⟩
  set Λ := N.stateInterval hN S ℓ with hΛ
  have hcl : IsClosed Λ := by
    have : Λ = {t : ℝ | ∃ x π, ∀ r, A r ((x, π, t) : Sp N) ≤ b r} := by
      ext t; simp only [hΛ, PANetwork.stateInterval, hP, Set.mem_setOf_eq]
    rw [this]; exact proj_closed A b
  have hconv : Λ.OrdConnected := by
    rw [← convex_iff_ordConnected]
    rintro t₁ ⟨x₁, π₁, h₁⟩ t₂ ⟨x₂, π₂, h₂⟩ a c ha hc hac
    refine ⟨a • x₁ + c • x₂, a • π₁ + c • π₂, ?_⟩
    have := hcomb x₁ x₂ π₁ π₂ t₁ t₂ h₁ h₂ a ha (by linarith)
    rw [show 1 - a = c by linarith] at this
    simpa only [smul_eq_mul] using this
  have hbdd : BddBelow Λ := ⟨0, fun t ⟨_, _, h⟩ => h.2.1⟩
  have hlo : sInf Λ ∈ Λ := hcl.csInf_mem hne hbdd
  refine ⟨sInf Λ, hlo, ?_⟩
  by_cases hab : BddAbove Λ
  · have hhi : sSup Λ ∈ Λ := hcl.csSup_mem hne hab
    refine Or.inr ⟨sSup Λ, hhi, Set.Subset.antisymm (fun t ht => ⟨csInf_le hbdd ht,
      le_csSup hab ht⟩) (hconv.out hlo hhi)⟩
  · refine Or.inl (Set.Subset.antisymm (fun t ht => csInf_le hbdd ht) fun t ht => ?_)
    obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.1 hab t
    exact hconv.out hlo hs ⟨ht, hts.le⟩
